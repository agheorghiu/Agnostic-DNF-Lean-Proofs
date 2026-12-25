import DNF.RunSearch
import DNF.RandomInput

/-! A line evaluator using explicit coins, rational values and a finite
cache of the current prediction. The cache needs entries only at future
query sites and the prediction point. -/
namespace DNF.Run
open Restriction Update Update.Search
variable {S P I : Type} {n κ N T : ℕ}

def bits (I : Type) [Numbered I] := Nat.clog 2 (Numbered.size I)

def sampleBits (I : Type) [Numbered I] [Nonempty I] (z : Word (bits I)) : I :=
  if h : 2 ^ bits I = Numbered.size I then
    Numbered.code.symm (Fin.cast h (Numbered.code z))
  else firstIndex I

theorem sampleBits_eq (I : Type) [Numbered I] [Nonempty I] [Fintype I]
    (h : Dyadic (Fintype.card I)) : (uniform _).map (sampleBits I) = uniform I := by
  have e : 2^bits I = Numbered.size I := by
    obtain ⟨a,ha⟩ := h
    rw [bits,Numbered.count,ha,Nat.clog_pow _ _ (by decide)]
  let f : Word (bits I) ≃ I := Numbered.code.trans ((finCongr e).trans Numbered.code.symm)
  have g : sampleBits I = f := by funext z; rw [sampleBits,dif_pos e]; rfl
  rw [g]
  exact Law.same (uniform_equiv f)

structure Procedure (n κ : ℕ) where
  coins : ℕ
  site : Word coins → Fin κ → Word n
  eval : Word coins → (Fin κ → ℚ) → Word n → ℚ

def Procedure.Correct (p : Procedure n κ) (μ : Law (Line (Word n) κ)) :=
  ∃ f : Word p.coins → Line (Word n) κ, (uniform _).map f = μ ∧
    (∀ z, p.site z = (f z).site) ∧
    ∀ z d x, (p.eval z d x : ℝ) = (f z).eval (rational d) x

structure Finder (n : ℕ) (S P I : Type) where
  addr : S → P → Word n
  value : S → (P → ℚ) → I → Word n → ℚ → ℚ

namespace Finder
variable (a : Finder n S P I) {A : Search (Word n) S P I}

structure Correct (A : Search (Word n) S P I) : Prop where
  addr : a.addr = A.site
  value : ∀ s y i x (w : ℚ) (v : Score (Word n)), (w : ℝ) = v.val x →
    (a.value s y i x w : ℝ) = (A.list s v (rational y) i).val x

abbrev Roll (S : Type) (n N T : ℕ) := Fin T → Stage S (Word n) N
abbrev Slot (P : Type) (N T : ℕ) := Fin T × Pos P N

def point (s : Stage S (Word n) N) : Pos P N → Word n := Sum.elim (a.addr s.1) s.2

def site (t : Roll S n N T) (j : Slot P N T) := a.point (t j.1) j.2

def atSite (t : Roll S n N T) (x : Word n) : Option (Slot P N T) → Word n :=
  fun j => j.elim x (a.site t)

def rest (j : Slot P N T) : Slot P N (T+1) := (j.1.succ,j.2)

variable [Numbered I] [Nonempty I] [Numbered P]

def loop (γ : ℚ) (x : Word n) : ∀ {T}, Roll S n N T → (Slot P N T → ℚ) →
    (Option (Slot P N T) → ℚ) → ℚ
  | 0,_,_,w => w none
  | T+1,t,d,w =>
    let y := cache fun j => (d (0,j) - w (some (0,j)))/2
    let c := a.value (t 0).1 (y ∘ Sum.inl)
    let e := cache fun i =>
      (∑ j, y (.inr j) * c i ((t 0).2 j) (w (some (0,.inr j)))) / (N:ℚ)
    let i := minimum (fun i => -|e i|)
    if |e i| < 3*γ/4 then w none else
      let u := cache fun j : Option (Slot P N T) =>
        let p := w (j.map rest)
        bound (p + γ * sign (e i) * c i (a.atSite (Fin.tail t) x j) p)
      loop γ x (Fin.tail t) (d ∘ rest) u

variable [Fintype I]

theorem loop_eq (h : a.Correct A) (γ : ℚ) (x : Word n) (t : Roll S n N T)
    (d : Slot P N T → ℚ) (w : Option (Slot P N T) → ℚ) (v : Score (Word n))
    (hw : ∀ j, (w j : ℝ) = v.val (a.atSite t x j)) :
    (a.loop γ x t d w : ℝ) = (A.exec γ t (rational d) v).val x := by
  induction T generalizing v with
  | zero => exact hw none
  | succ T ih =>
    let y (j : Pos P N) := (d (0,j) - w (some (0,j)))/2
    let c := a.value (t 0).1 (y ∘ Sum.inl)
    let e (i : I) := (∑ j, y (.inr j) * c i ((t 0).2 j) (w (some (0,.inr j)))) / (N:ℚ)
    let cs := A.list (t 0).1 v (rational (y ∘ Sum.inl))
    have val (j : Pos P N) : (w (some (0,j)) : ℝ) = v.val (A.point (t 0) j) := by
      simpa only [atSite,Option.elim_some,site,point,h.addr,Search.point] using hw (some (0,j))
    have data : (fun j => (rational d (0,j)-v.val (A.point (t 0) j))/2) = rational y := by
      funext j; simp [rational,y,val]
    have scores : estimate cs (t 0).2 (rational y ∘ Sum.inr) = rational e := by
      funext i
      simp only [estimate,rational,e,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,
        Function.comp_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z => (y (.inr j) : ℝ) * z)
        (h.value _ _ _ _ _ v (val (.inr j))).symm
    let i := minimum (fun i => -|e i|)
    have idx : chooseIndex (rational e) = i := by
      rw [chooseIndex,show i = best (rational (fun i => -|e i|)) from minimum_eq _]
      apply congrArg best
      funext j; simp [rational]
    have cmp : (|(e i:ℝ)| < 3*(γ:ℝ)/4) = (|e i| < 3*γ/4) := by norm_cast
    rw [Search.exec,Search.update,data]
    rw [show A.list (t 0).1 v (rational y ∘ Sum.inl) = cs from rfl,scores,step,idx,loop]
    simp only [cache_eq]
    by_cases low : |e i| < 3*γ/4
    · rw [if_pos low,if_pos (show |rational e i| < 3*(γ:ℝ)/4 from cmp.symm ▸ low)]
      exact hw none
    rw [if_neg low,if_neg (show ¬|rational e i| < 3*(γ:ℝ)/4 from mt (Eq.mp cmp) low)]
    apply ih
    intro j
    have prev : (w (j.map rest) : ℝ) = v.val (a.atSite (Fin.tail t) x j) := by
      rw [hw]
      cases j <;> rfl
    have q := h.value (t 0).1 (y ∘ Sum.inl) i _ _ v prev
    rw [bound_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,sign_eq,prev,q]
    rfl

variable [Fintype P] [Numbered S] [Nonempty S]

def program (γ : ℚ) (N T : ℕ) : Procedure n (width P N T) :=
  let f := sampleBits (Roll S n N T)
  let e := Numbered.fin (Slot P N T)
  ⟨_,fun z => a.site (f z) ∘ e.symm, fun z d x => a.loop γ x (f z) (d ∘ e) (fun _ => 0)⟩

theorem program_eq [Fintype S] (h : a.Correct A) (dist : A.draw = uniform S)
    (dy : Dyadic (Fintype.card S)) (γ : ℚ) (N T : ℕ) :
    (a.program γ N T).Correct (A.program γ N T) := by
  let U := Roll S n N T
  have power : Dyadic (Fintype.card U) := by
    simp only [U,Roll,Stage,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_prod]
    exact (dy.mul ((show Dyadic 2 from ⟨1,rfl⟩).pow n |>.pow N)).pow T
  have law : (A.sample N).iid T = uniform U := by
    have v : A.sample N = uniform (Stage S (Word n) N) := by
      rw [Search.sample,dist,Dynamic.iid_uniform]
      exact Law.same fun g => (uniform_prod g).symm
    rw [v,Dynamic.iid_uniform]
  refine ⟨A.compile γ ∘ sampleBits U,?_,?_,?_⟩
  · rw [Search.program,law,← sampleBits_eq U power]; rfl
  · intro z
    funext i
    simp only [program,Function.comp_apply,Search.compile,site,point,h.addr,Search.sites,Search.point]
    rfl
  · intro z d x
    exact a.loop_eq h _ _ _ _ _ Quadratic.zero (by simp [Quadratic.zero])

end Finder
end DNF.Run

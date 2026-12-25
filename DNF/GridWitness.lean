import DNF.GridSize
import DNF.Coordinates

/-! State the grid obstruction on `Word n`. Transport the whole random
line, including the unused input coordinates, to the grouped witness.
The representation can depend on all colors and all outside bits. -/
noncomputable section
open Finset Real Filter Topology
namespace DNF.Obstruction
open Restriction Circuit Tribes Color
variable {n b t m w r k : ℕ} {η ε : ℝ}

def LineTest (k : ℕ) (g : Word n → ℝ) :=
  ∃ (I : Finset (Fin n)) (q : Word n → ℝ) (s : Word n), I.card ≤ k ∧
    Bounded q ∧ Local.Depends q I ∧ ∀ x, g x = (Walsh.cube n).χ s x * q x

def GridBudget [NeZero b] (j : Fin b) (f : Pred n) (k : ℕ) (η ε : ℝ) :=
  ∃ (A E : ℝ) (R : ∀ v : Paint n b × Word n,
      Law (Rep (LineTest k) (signed f ∘ complete (mask j v.1 v.2)))),
    (uniform _).avg (fun v => (R v).avg Rep.weight) ≤ A ∧
    (uniform _).avg (fun v => (R v).avg (fun p => l1 p.err)) ≤ E ∧ b*(η*A+2*E+2*η) ≤ ε

variable (e : Coord t m w r ≃ Fin n)

theorem flat_test {g : Word n → ℝ} (h : LineTest k g) : Test k (g ∘ flat e) := by
  obtain ⟨I,q,s,hk,hq,dep,v⟩ := h
  obtain ⟨s,rfl⟩ := (flat e).surjective s
  refine ⟨I.image e.symm,q ∘ flat e,s,card_image_le.trans hk,fun _ => hq _,?_,?_⟩
  · intro x y a
    exact dep _ _ fun i hi => a _ (mem_image_of_mem _ hi)
  · intro x
    simp only [Function.comp_apply,v,flat_character]

abbrev Extra (b r : ℕ) := Fin r → Fin b × Bool

def toss : Paint n b × Word n ≃ Toss b t m w × Extra b r where
  toFun v := (fun i a l => (v.1 (e (.inl ((i,a),l))),v.2 (e (.inl ((i,a),l)))),
    fun a => (v.1 (e (.inr a)),v.2 (e (.inr a))))
  invFun v :=
    let f := (Sum.elim (fun i : (Fin t × Fin m) × Fin w => v.1 i.1.1 i.1.2 i.2) v.2) ∘ e.symm
    (Prod.fst ∘ f,Prod.snd ∘ f)
  left_inv v := by
    apply Prod.ext <;> funext i <;> obtain ⟨j,rfl⟩ := e.surjective i <;>
      cases j <;> simp
  right_inv v := by simp [Function.comp_def]

theorem flat_line (j : Fin b) (v : Paint n b × Word n) (x : Input t m w r) :
    signed (formula e (fun _ => true)) (complete (mask j v.1 v.2) (flat e x)) =
      restrict j ((toss e) v).1 x := by
  let u := (flat e).symm (complete (mask j v.1 v.2) (flat e x))
  have a : u.1 = fun i l => fill j (((toss e) v).1 i l) (x.1 i l) := by
    funext i l h
    simp [u,flat,complete,mask,toss,fill,read,value]
    split <;> rfl
  have h := congrFun (sign_flat e) u
  rw [Function.comp_apply,show _ = _ from (flat e).apply_symm_apply _] at h
  rw [h]
  simp only [restrict,comparator,a]

variable [NeZero b]

def transfer (j : Fin b) (z : Toss b t m w × Extra b r)
    (p : Rep (LineTest k) (signed (formula e (fun _ => true)) ∘
      complete (mask j ((toss e).symm z).1 ((toss e).symm z).2))) :
    Rep (Test k) (restrict (r := r) j z.1) where
  n := p.n
  c := p.c
  test i := p.test i ∘ flat e
  allowed i := flat_test e (p.allowed i)
  err := p.err ∘ flat e
  decomp x := by
    have h := p.decomp (flat e x)
    simp only [Function.comp_apply,flat_line,Equiv.apply_symm_apply] at h
    exact h

theorem group_budget (j : Fin b) (h : GridBudget j (formula e (fun _ => true)) k η ε) :
    represents j t m w r k η ε := by
  obtain ⟨A,E,R,hw,he,budget⟩ := h
  let u := (toss (b := b) e).symm
  let S : ∀ z : Toss b t m w, Law (Rep (Test k) (restrict (r := r) j z)) :=
    fun z => (uniform (Extra b r)).bind fun a =>
      (R (u (z,a))).map (transfer (k := k) e j (z,a))
  rw [← uniform_equiv u,uniform_prod] at hw he
  refine ⟨A,E,S,?_,?_,budget⟩
  · simpa only [S,Law.avg_bind,Law.avg_map,Rep.weight,transfer] using hw
  · refine le_trans ?_ he
    simp only [S,Law.avg_bind,Law.avg_map]
    exact Law.mono _ fun z => Law.mono _ fun a => Law.mono _ fun p =>
      (uniform_equiv (flat e) (fun x => |p.err x|)).le

theorem large_grid {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (failure a) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∃ f : Pred n, Agnostic.Size n f ∧ Monotone f ∧ ReadOnce f ∧
      ∀ (b k κ : ℕ) [NeZero b] (j : Fin b) (η : ℝ),
      0 < η → (k:ℝ) ≤ (logb 2 n)^c → GridBudget j f k η ((n:ℝ)^(-a)) →
      ∀ μ : ∀ p : Paint n b, Law (Lists p κ), (∀ p, MatchesLines p η (μ p)) →
      (uniform _).avg (fun p => (μ p).prob fun l =>
        ((full l).card:ℝ) < (n:ℝ)^(C*logb 2 n/logb 2 (logb 2 n))) ≤ failure a n := by
  obtain ⟨lim,C,pos,N,h⟩ := grid_size ha hc
  refine ⟨lim,C,pos,N,fun n hn => ?_⟩
  obtain ⟨t,m,w,r,d,sz,_,bound⟩ := h n hn
  let p := coordinates d
  refine ⟨formula p (fun _ => true),Tribes.size p _ sz,monotone p,
    ⟨_,inferInstance,block p,by simpa using sz,read_once p,fun _ => Iff.rfl⟩,?_⟩
  intro b k κ inst j η lo hi g
  exact bound b k κ j η lo hi (group_budget p j g)

end DNF.Obstruction

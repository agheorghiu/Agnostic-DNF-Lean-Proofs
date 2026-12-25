import DNF.Candidates

/-! Unroll a capped update loop. At each stage keep the prediction on
the remaining sites and at the output point. This avoids expanding a
threshold of an earlier score into a fresh copy of the earlier circuit. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Restriction Update Update.Search
variable {X U P I : Type} {S : Set (X → ℝ)} {n N T R κ : ℕ}
  {A : Search (Word n) U P I} {γ : ℝ} {B : ℕ}

def Kernel (R : ℕ) (l : Line (Word n) κ) :=
  (∀ data z, Compact R (l.eval data z)) ∧
  ∀ {X : Type} {S : Set (X → ℝ)} (data : X → Fin κ → ℝ) (z : X → Word n),
    (∀ j, Small S R 0 (fun x => data x j)) → Bits S R 0 z →
    Small S R 70 (fun x => l.eval (data x) (z x))

theorem Build.branch {p : X → Prop} [DecidablePred p] {f g : X → ℝ} {a b c : ℕ}
    (e : Build R S (fun x => event (p x)) a) (h : Build R S f b) (k : Build R S g c) :
    Build R S (fun x => if p x then f x else g x) (a+b+1+(1+a+1+c+1)+1) := by
  have d := Build.binary .add (.binary .mul e h)
    (.binary .mul (.binary .sub (.const 1 Fits.one) e) k)
  convert d using 1
  funext x; by_cases hx : p x <;> simp [hx]

variable [hr : Fact (4 ≤ R)] [Fintype I] [Nonempty I] [Numbered I]

theorem update (ok : Lists R A) (hi : Fintype.card I ≤ R) (hn : N ≤ R)
    (t : Stage U (Word n) N) (data : X → Pos P N → ℝ) (v : X → Score (Word n))
    (hd : ∀ j, Small S R 0 (fun x => data x j))
    (hs : ∀ j, Small S R 0 (fun x => (v x).val (A.point t j))) (γ : ℝ)
    (hg : Compact R γ ∧ Compact R (3*γ/4)) :
    let result := fun x => A.update γ t (data x) (v x)
    Small S R 65 (fun x => event ((result x).isSome = true)) ∧
    ∀ z : X → Word n, Bits S R 0 z → Small S R 0 (fun x => (v x).val (z x)) →
      Small S R 65 (fun x => ((result x).getD (v x)).val (z x)) := by
  let f (x : X) (j) := (data x j - (v x).val (A.point t j))/2
  have hf (j) : Small S R 2 (fun x => f x j) :=
    ((hd j).two .sub (hs j)).two .div (.lit 2 two)
  let cs (x : X) := A.list t.1 (v x) (f x ∘ Sum.inl)
  let e (x : X) := estimate (cs x) t.2 (f x ∘ Sum.inr)
  let idx (x : X) := chooseIndex (e x)
  have he (i) : Small S R 44 (fun x => e x i) := by
    have l (j : Fin N) := ok t.1 v (fun x => f x ∘ Sum.inl) _ (fixed (t.2 j))
      (hs (.inr j)) (fun j => hf (.inl j)) i
    exact (Small.sum (by simpa using hn) (fun j => (hf (.inr j)).two .mul (l j))).two .div
      (.lit N (natural hn))
  have ch (i) : Small S R 53 (fun x => event (idx x = i)) :=
    Small.choose hi (v := fun x j => -|e x j|) (fun j => ((he j).one .abs).one .neg) _
  have value : Small S R 56 (fun x => e x (idx x)) :=
    Small.select hi (u := e) ch he
  have stop := (value.one .abs).two .lt (.lit (3*γ/4) hg.2)
  constructor
  · apply (stop.compl.up (by decide)).rewire
    intro x
    change _ = event ((if |e x (idx x)| < 3*γ/4 then none else
      some (move (v x) (cs x (idx x)) γ (sgn (e x (idx x))))).isSome = true)
    split <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      not_true_eq_false,not_false_eq_true]
  · intro z hz hv
    have q := Small.select hi (u := fun x j => (cs x j).val (z x)) ch
      (ok t.1 v (fun x => f x ∘ Sum.inl) z hz hv (fun j => hf (.inl j)))
    have m := (hv.two .add (((Small.lit γ hg.1).two .mul (value.one .sign)).two .mul q)).one .clip
    apply ((stop.mux hv m).up (by decide)).rewire
    intro x
    change _ = ((if |e x (idx x)| < 3*γ/4 then none else
      some (move (v x) (cs x (idx x)) γ (sgn (e x (idx x))))).getD (v x)).val (z x)
    split <;> rfl

variable [Fintype P] [NeZero B]

theorem execute (ok : Lists R A) (hi : Fintype.card I ≤ R) (hn : N ≤ R)
    (integer : Local.Integral A) (hb : B ≤ R) (stepSize : γ = 1/B)
    (t : Fin T → Stage U (Word n) N) (data : X → Fin T × Pos P N → ℝ)
    (v : X → Score (Word n)) (z : X → Word n)
    (hd : ∀ j, Small S R 0 (fun x => data x j)) (hz : Bits S R 0 z)
    (hs : ∀ j, Small S R 0 (fun x => (v x).val (A.sites t j)))
    (hv : Small S R 0 (fun x => (v x).val (z x))) (ht : width P N T ≤ R)
    (prec : ∀ x, Local.Grid B (v x).val) :
    Build R S (fun x => (A.exec γ t (data x) (v x)).val (z x)) (T*R^68+1) := by
  induction T generalizing S v with
  | zero => simpa only [exec,zero_mul,zero_add] using (show Build _ _ _ 1 from hv)
  | succ T ih =>
    let d (x : X) := fun j => data x (0,j)
    let u (x : X) := A.update γ (t 0) (d x) (v x)
    let w (x : X) := (u x).getD (v x)
    let p (j : Fin T × Pos P N) := (j.1.succ,j.2)
    let tail (j : Fin T) := t j.succ
    obtain ⟨go,step⟩ := update ok hi hn (t 0) d v (fun j => hd (0,j)) (fun j => hs (0,j)) γ
      (fraction_step hb γ stepSize)
    let pointAt (j : Option (Fin T × Pos P N)) : X → Word n :=
      j.elim z (fun j _ => A.sites tail j)
    let store := fun j x => (w x).val (pointAt j x)
    have cost (j) : Small S R 65 (store j) := by
      cases j with
      | none => exact step z hz hv
      | some j => exact step _ (fixed _) (hs (p j))
    let S' := S ∪ Set.range store
    have sub : S ⊆ S' := Set.subset_union_left
    have use (j) : Small S' R 0 (store j) := Small.source (.inr ⟨j,rfl⟩)
    have lim : width P N T ≤ R :=
      le_trans (by rw [width_eq,width_eq]; gcongr; omega) ht
    have grid (x) : Local.Grid B (w x).val := by
      simp only [w,u,Search.update,Update.step,stepSize]
      split
      · exact prec x
      · exact Local.move_grid (prec x) (integer _ _ _ _) _
    have next := ih tail (fun x j => data x (p j)) w (fun j => (hd _).weaken sub)
      (fun i => (hz i).weaken sub) (fun j => use (some j)) (use none) lim grid
    have res := Build.store store cost (fun j x =>
      (Fits.grid (grid x (pointAt j x)) ((w x).property _) (power_limit hb)).up (by omega)) next
    have eq : (fun x => (A.exec γ t (data x) (v x)).val (z x)) = fun x =>
        if (u x).isSome = true then (A.exec γ tail (fun j => data x (p j)) (w x)).val (z x)
        else (v x).val (z x) := by
      funext x
      rw [exec]
      unfold w u d
      cases A.update γ (t 0) (fun j => data x (0,j)) (v x) <;> rfl
    rw [eq]
    refine (Build.branch go res hv).pad ?_
    rw [Fintype.card_option,show Fintype.card (Fin T × Pos P N) = width P N T from rfl,
      Nat.succ_mul,Nat.succ_mul,pow_zero]
    have a := hr.out
    have b : 1 ≤ R^65 := one_le_pow₀ (by omega)
    have c := Nat.mul_le_mul_right (R^65) lim
    have e : (R+10)*R^65 ≤ R^68 := by
      rw [show 68 = 3+65 by decide,pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_right R (show 4^2 ≤ R^2 by gcongr)])
    rw [add_mul] at e
    omega

theorem line_kernel [Numbered P] (ok : Lists R A) (hi : Fintype.card I ≤ R) (hn : 1 ≤ N)
    (integer : Local.Integral A) (hb : B ≤ R) (stepSize : γ = 1/B)
    (t : Fin T → Stage U (Word n) N) (ht : width P N T ≤ R) (hT : 1 ≤ T) :
    Kernel R (A.compile γ t) := by
  constructor
  · intro data z
    subst γ
    exact (Fits.grid (Local.line_grid A integer t data z)
      ((A.exec _ t _ Quadratic.zero).property z) (power_limit hb)).up (by omega)
  intro X S data z hd hz
  have bounds : T ≤ R ∧ N ≤ R := by rw [width_eq] at ht; constructor <;> nlinarith
  let e := Numbered.fin (Fin T × Pos P N)
  have zero (u : X → Word n) : Small S R 0 (fun x => Quadratic.zero.val (u x)) := .lit 0 Fits.zero
  have a := execute ok hi bounds.2 integer hb stepSize t (fun x => data x ∘ e) (fun _ => Quadratic.zero)
    z (fun _ => hd _) hz (fun _ => zero _) (zero _) ht (fun _ _ => ⟨0,by simp [Quadratic.zero]⟩)
  refine a.pad ?_
  have h := Nat.mul_le_mul_right (R^68) bounds.1
  rw [← pow_succ'] at h
  change T*R^68 ≤ R^69 at h
  exact (by omega : T*R^68+1 ≤ 2*R^69+1).trans (Small.cap R 69)

end DNF.Arithmetic

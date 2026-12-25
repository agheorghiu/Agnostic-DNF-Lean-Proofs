import DNF.RandomSearch

/-! Execute the line search with random tape, values and prediction
point all variable. Store the score at each remaining position once. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Update Update.Search
variable {X U P I : Type} {S V : Set (X → ℝ)} {n N T R κ B : ℕ}
  {A : Search (Word n) U P I} {γ η : ℝ}

structure StageCost (R : ℕ) (A : Search (Word n) U P I) (S : Set (X → ℝ))
    (t : X → Stage U (Word n) N) : Prop where
  search : SearchCost R A S (fun x => (t x).1)
  samples : ∀ i, Bits S R 0 (fun x => (t x).2 i)

theorem StageCost.point {t : X → Stage U (Word n) N} (h : StageCost R A S t)
    [Fact (4 ≤ R)] (j : Pos P N) : Bits S R 16 (fun x => A.point (t x) j) := by
  cases j with
  | inl j => exact h.search.points j
  | inr j => exact grow (h.samples j) (by decide)

variable [hr : Fact (4 ≤ R)] [Fintype I] [Nonempty I] [Numbered I]

theorem moveCost (hi : Fintype.card I ≤ R) (hn : N ≤ R)
    {t : X → Stage U (Word n) N} (ok : StageCost R A S t) (sub : S ⊆ V)
    (data : X → Pos P N → ℝ) (v : X → Score (Word n))
    (hd : ∀ j, Small V R 0 (fun x => data x j))
    (hs : ∀ j, Small V R 0 (fun x => (v x).val (A.point (t x) j))) (γ : ℝ)
    (hg : Compact R γ ∧ Compact R (3*γ/4)) :
    let result := fun x => A.update γ (t x) (data x) (v x)
    Small V R 70 (fun x => event ((result x).isSome = true)) ∧
    ∀ z : X → Word n, Bits V R 32 z → Small V R 0 (fun x => (v x).val (z x)) →
      Small V R 70 (fun x => ((result x).getD (v x)).val (z x)) := by
  let f (x : X) (j) := (data x j - (v x).val (A.point (t x) j))/2
  have hf (j) : Small V R 2 (fun x => f x j) :=
    ((hd j).two .sub (hs j)).two .div (.lit 2 two)
  let cs (x : X) := A.list (t x).1 (v x) (f x ∘ Sum.inl)
  let e (x : X) := estimate (cs x) (t x).2 (f x ∘ Sum.inr)
  let idx (x : X) := chooseIndex (e x)
  have he (i) : Small V R 49 (fun x => e x i) := by
    have l (j : Fin N) := ok.search.list sub v (fun x => f x ∘ Sum.inl) _
      (grow (extend (ok.samples j) sub) (by decide)) (hs (.inr j)) (fun j => hf (.inl j)) i
    exact (Small.sum (by simpa using hn) (fun j => (hf (.inr j)).two .mul (l j))).two .div
      (.lit N (natural hn))
  have ch (i) : Small V R 58 (fun x => event (idx x = i)) :=
    Small.choose hi (v := fun x j => -|e x j|) (fun j => ((he j).one .abs).one .neg) _
  have value : Small V R 61 (fun x => e x (idx x)) := Small.select hi (u := e) ch he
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
      (ok.search.list sub v (fun x => f x ∘ Sum.inl) z hz hv (fun j => hf (.inl j)))
    have m := (hv.two .add (((Small.lit γ hg.1).two .mul (value.one .sign)).two .mul q)).one .clip
    apply ((stop.mux hv m).up (by decide)).rewire
    intro x
    change _ = ((if |e x (idx x)| < 3*γ/4 then none else
      some (move (v x) (cs x (idx x)) γ (sgn (e x (idx x))))).getD (v x)).val (z x)
    split <;> rfl

variable [Fintype P] [NeZero B]

theorem loop (hi : Fintype.card I ≤ R) (hn : N ≤ R)
    (integer : Local.Integral A) (hb : B ≤ R) (stepSize : γ = 1/B)
    {t : X → Fin T → Stage U (Word n) N} (ok : ∀ i, StageCost R A S (fun x => t x i))
    (sub : S ⊆ V) (data : X → Fin T × Pos P N → ℝ) (v : X → Score (Word n)) (z : X → Word n)
    (hd : ∀ j, Small V R 0 (fun x => data x j)) (hz : Bits V R 32 z)
    (hs : ∀ j, Small V R 0 (fun x => (v x).val (A.sites (t x) j)))
    (hv : Small V R 0 (fun x => (v x).val (z x))) (ht : Search.width P N T ≤ R)
    (prec : ∀ x, Local.Grid B (v x).val) :
    Build R V (fun x => (A.exec γ (t x) (data x) (v x)).val (z x)) (T*R^73+1) := by
  induction T generalizing V v with
  | zero => simpa only [exec,zero_mul,zero_add] using (show Build _ _ _ 1 from hv)
  | succ T ih =>
    let d (x : X) := fun j => data x (0,j)
    let u (x : X) := A.update γ (t x 0) (d x) (v x)
    let w (x : X) := (u x).getD (v x)
    let p (j : Fin T × Pos P N) := (j.1.succ,j.2)
    let tail (x : X) (j : Fin T) := t x j.succ
    obtain ⟨go,step⟩ := moveCost hi hn (ok 0) sub d v (fun j => hd (0,j)) (fun j => hs (0,j))
      γ (fraction_step hb γ stepSize)
    let atPoint (j : Option (Fin T × Pos P N)) : X → Word n :=
      j.elim z (fun j x => A.sites (tail x) j)
    let store := fun j x => (w x).val (atPoint j x)
    have cost (j) : Small V R 70 (store j) := by
      cases j with
      | none => exact step z hz hv
      | some j => exact step _ (grow (extend ((ok j.1.succ).point j.2) sub) (by decide)) (hs (p j))
    let W := V ∪ Set.range store
    have le : V ⊆ W := Set.subset_union_left
    have use (j) : Small W R 0 (store j) := Small.source (.inr ⟨j,rfl⟩)
    have lim : Search.width P N T ≤ R :=
      le_trans (by rw [width_eq,width_eq]; gcongr; omega) ht
    have grid (x) : Local.Grid B (w x).val := by
      simp only [w,u,Search.update,Update.step,stepSize]
      split
      · exact prec x
      · exact Local.move_grid (prec x) (integer _ _ _ _) _
    have next := ih (t := tail) (fun i => ok i.succ) (sub.trans le) (fun x j => data x (p j))
      w (fun j => (hd _).weaken le) (extend hz le) (fun j => use (some j)) (use none) lim grid
    have res := Build.store store cost (fun j x =>
      (Fits.grid (grid x (atPoint j x)) ((w x).property _) (power_limit hb)).up (by omega)) next
    have eq : (fun x => (A.exec γ (t x) (data x) (v x)).val (z x)) = fun x =>
        if (u x).isSome = true then (A.exec γ (tail x) (fun j => data x (p j)) (w x)).val (z x)
        else (v x).val (z x) := by
      funext x
      rw [exec]
      unfold w u d
      cases A.update γ (t x 0) (fun j => data x (0,j)) (v x) <;> rfl
    rw [eq]
    refine (Build.branch go res hv).pad ?_
    rw [Fintype.card_option,show Fintype.card (Fin T × Pos P N) = Search.width P N T from rfl,
      Nat.succ_mul,Nat.succ_mul,pow_zero]
    have a := hr.out
    have b : 1 ≤ R^70 := one_le_pow₀ (by omega)
    have c := Nat.mul_le_mul_right (R^70) lim
    have e : (R+10)*R^70 ≤ R^73 := by
      rw [show 73 = 3+70 by decide,pow_add]
      exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_right R (show 4^2 ≤ R^2 by gcongr)])
    rw [add_mul] at e
    omega

structure LineCost (R : ℕ) (S : Set (X → ℝ)) (l : X → Line (Word n) κ) : Prop where
  compact : ∀ x data z, Compact R ((l x).eval data z)
  sites : ∀ j, Bits S R 16 (fun x => (l x).site j)
  eval : ∀ {V}, S ⊆ V → ∀ (d : X → Fin κ → ℝ) (z : X → Word n),
    (∀ j, Small V R 0 (fun x => d x j)) → Bits V R 32 z →
    Small V R 75 (fun x => (l x).eval (d x) (z x))

theorem line [Numbered P] (ok : Draw R (R^7) A.draw (SearchCost R A)) (hi : Fintype.card I ≤ R)
    (integer : Local.Integral A) (hb : B ≤ R) (stepSize : γ = 1/B)
    (ht : Search.length P I γ η ≤ R) (hdim : n ≤ R) :
    Draw R (R^9) (A.solve γ η) (LineCost R) := by
  let N := checks γ (allowance γ η) (Fintype.card I)
  let T := rounds γ
  have hn : 1 ≤ N := Nat.succ_pos _
  have lim : T ≤ R ∧ N ≤ R := by
    change Search.width P N T ≤ R at ht
    rw [width_eq] at ht
    have : 1 ≤ T := Nat.succ_pos _
    constructor <;> nlinarith
  have single : Draw R (R^8) (A.sample N) (StageCost R A) := by
    apply Draw.up _ (pair_le (le_refl (R^7)) (times_le lim.2 (raise hdim (by decide))))
    exact ok.pair ((word R n).iid N) Prod.mk fun p q => ⟨p,q⟩
  apply ((single.iid T).up (times_le lim.1 le_rfl)).map (A.compile γ)
  intro X S t cost
  let e := Numbered.fin (Fin T × Pos P N)
  refine ⟨?_,fun j => (cost (e.symm j).1).point (e.symm j).2,?_⟩
  · intro x data z
    subst γ
    exact (Fits.grid (Local.line_grid A integer (t x) data z)
      ((A.exec _ (t x) _ Quadratic.zero).property z) (power_limit hb)).up (by omega)
  intro V sub data z h hz
  have zero (z : X → Word n) : Small V R 0 (fun x => Quadratic.zero.val (z x)) := .lit 0 Fits.zero
  have a := loop hi lim.2 integer hb stepSize cost sub (fun x => data x ∘ e)
    (fun _ => Quadratic.zero) z (fun _ => h _) hz (fun _ => zero _) (zero _) ht
    (fun _ _ => ⟨0,by simp [Quadratic.zero]⟩)
  exact a.pad (pair_le (times_le lim.1 le_rfl) (by exact Nat.one_le_pow _ _ (by have := hr.out; omega)))

end DNF.Dynamic

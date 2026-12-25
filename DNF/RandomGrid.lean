import DNF.RandomLine

/-! Random partitions and independent auxiliary sections as circuit
inputs. Inserting a row changes the source of a bit, at no gate cost. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Cartesian Color
variable {X : Type} {S V : Set (X → ℝ)} {n b m κ R : ℕ}
  (μ : Law (Line (Word n) κ))

structure RowCost (R : ℕ) (s : List (Fin b)) (S : Set (X → ℝ))
    (t : X → Tapes (rows μ) s) : Prop where
  compact : s ≠ [] → ∀ x d z, Compact R (eval (rows μ) s (t x) d z)
  sites : ∀ (j : Cartesian.Index κ s) (v : X → Rows n b),
    (∀ i, Bits S R 16 (fun x => v x i)) → ∀ i,
    Bits S R 16 (fun x => address (rows μ) s (t x) j (v x) i)
  compute : ∀ {V}, S ⊆ V → ∀ (d : X → Cartesian.Index κ s → ℝ) (z : X → Rows n b),
    (∀ j, Small V R 0 (fun x => d x j)) → (∀ i, Bits V R 32 (fun x => z x i)) →
    Build R V (fun x => eval (rows μ) s (t x) (d x) (z x)) (calls κ s * R^75 + κ^s.length)

theorem insert {a : ℕ} {v : X → Rows n b} {i : Fin b} {u : X → Word n}
    (h : ∀ i, Bits S R a (fun x => v x i)) (p : Bits S R a u) (j : Fin b) :
    Bits S R a (fun x => put (rows μ) i (u x) (v x) j) := by
  change Bits _ _ _ (fun x => (Equiv.funSplitAt i (Word n)).symm (u x,fun k => v x k.val) j)
  by_cases he : j = i
  · subst j; simpa only [Equiv.funSplitAt_symm_apply,dif_pos rfl] using p
  · simpa only [Equiv.funSplitAt_symm_apply,dif_neg he] using h j

variable [hr : Fact (4 ≤ R)]

theorem rowsDraw (h : Draw R (R^9) μ (LineCost R)) (s : List (Fin b)) :
    Draw R (s.length*R^9) (draw (rows μ) s) (RowCost μ R s) := by
  induction s with
  | nil =>
    refine ⟨fun _ => (),Law.same fun f => Law.const (uniform (Word (0*R^9))) (f ()),?_⟩
    intro X S z hz
    refine ⟨by simp,fun _ _ c => c,?_⟩
    intro V _ data _ hd _
    simpa only [eval,calls,List.length_nil,zero_mul,zero_add,pow_zero] using
      (show Build _ _ _ 1 from hd Fin.elim0)
  | cons i s ih =>
    rw [List.length_cons,Nat.succ_mul,draw]
    apply ih.pair h (fun t l => (l,t))
    intro X S t l ht hl
    refine ⟨fun _ x _ _ => hl.compact x _ _,?_,?_⟩
    · intro j v hv
      exact ht.sites (Fin.tail j) _ (insert μ hv (hl.sites (j (0 : Fin (s.length+1)))))
    intro V sub d z hd hz
    by_cases hs : s = []
    · subst s
      have q := hl.eval sub (fun x j => d x (Fin.cons j Fin.elim0)) (fun x => z x i)
        (fun _ => hd _) (hz i)
      exact Build.pad q (by simp [calls])
    let u (j : Fin κ) (x : X) := eval (rows μ) s (t x)
      (fun a => d x (Fin.cons j a)) (put (rows μ) i ((l x).site j) (z x))
    have hu (j) : Build R V (u j) (calls κ s * R^75 + κ^s.length) :=
      ht.compute sub _ _ (fun _ => hd _) (insert μ hz (grow (extend (hl.sites j) sub) (by decide)))
    have le : V ⊆ V ∪ Set.range u := Set.subset_union_left
    have hv := hl.eval (sub.trans le) (fun x j => u j x) (fun x => z x i)
      (fun j => Small.source (.inr ⟨j,rfl⟩)) (extend (hz i) le)
    refine (Build.store u hu (fun j x => ht.compact hs x _ _) hv).pad ?_
    rw [Fintype.card_fin,calls,List.length_cons,pow_succ]
    exact le_of_eq (by ring)

variable [NeZero b] [NeZero m]

structure Grid (R : ℕ) (S : Set (X → ℝ)) (t : X → Random μ b m) : Prop where
  sites : ∀ j, Bits S R 19 (fun x => site μ (t x) j)
  compute : ∀ {V}, S ⊆ V → ∀ (d : X → Addresses b κ → ℝ) (z : X → Word n),
    (∀ j, Small V R 0 (fun x => d x j)) → Bits V R 19 z →
    Small V R 81 (fun x => calcGrid μ (t x) (d x) (z x))

theorem grid (h : Draw R (R^9) μ (LineCost R)) (power : Dyadic b)
    (hn : n ≤ R) (hk : 1 ≤ κ) (hb : b ≤ R) (hq : κ^b ≤ R) (hm : m^2 ≤ R) :
    Draw R (R^12) (tapes μ b m) (Grid μ R) := by
  let I := {j : Fin b // j ≠ 0}
  have card : Fintype.card I ≤ R := (Fintype.card_le_of_injective
    (@Subtype.val (Fin b) (fun j => j ≠ 0)) Subtype.val_injective).trans
      ((Fintype.card_fin _).le.trans hb)
  have p := (wires R I n).iid (m^2)
  let s := List.finRange b
  have len : s.length = b := List.length_finRange
  have w := rowsDraw μ h s
  have a := (fin power hb).array n
  have x : s.length * R^9 ≤ R^10 := times_le (len.le.trans hb) le_rfl
  have y : m^2 * (Fintype.card I * n) ≤ R^10 :=
    times_le hm (times_le card (raise hn (by decide)))
  have e := w.pair p Prod.mk (T := fun S v => RowCost μ R s S (fun x => (v x).1) ∧
    ∀ j i, Bits S R 0 (fun x => (v x).2 j i)) fun c d => ⟨c,d⟩
  apply Draw.up _ (pair_le (times_le hn (raise le_rfl (by decide))) (pair_le x y))
  apply a.pair e Prod.mk
  intro X S c v hc hv
  obtain ⟨t,r⟩ := hv
  constructor
  · intro j k
    let f (x : X) := address (rows μ) s (v x).1 j (fun _ _ => false)
    have u (i) : Bits S R 16 (fun x => f x i) :=
      t.sites j (fun _ _ _ => false) (fun _ => grow (fixed _) (by decide)) _
    exact Small.select (by simpa using hb) (idx := fun x => c x k)
      (u := fun x i => event (f x i k = true)) (hc k) (fun i => u i k)
  intro V sub d z hd hz
  have cost : calls κ s * R^75 + κ^s.length ≤ R^78 := by
    rw [len]
    have le := calculation_count s hk
    rw [len] at le
    have w : calls κ s ≤ R^2 := by rw [sq]; exact le.trans (Nat.mul_le_mul hb hq)
    exact pair_le ((Nat.mul_le_mul_right _ w).trans_eq (pow_add _ _ _).symm) (raise hq (by decide))
  let u (j : Fin (m^2)) (x : X) := pack (c x) 0 (z x,(v x).2 j)
  have bits (j) (i : Fin b) : Bits V R 32 (fun x => u j x i) := by
    intro k
    let g (x : X) (a : Fin b) :=
      (Equiv.funSplitAt (0 : Fin b) (Word n)).symm (z x,(v x).2 j) (Equiv.swap 0 a i)
    have e (a) : Bits V R 19 (fun x => g x a) := by
      by_cases eq : Equiv.swap 0 a i = 0
      · simpa only [g,Equiv.funSplitAt_symm_apply,dif_pos eq] using hz
      · simpa only [g,Equiv.funSplitAt_symm_apply,dif_neg eq] using
          (grow (extend (r j ⟨_,eq⟩) sub) (show 0 ≤ 19 by decide))
    exact (Small.select (by simpa using hb) (idx := fun x => c x k)
      (u := fun x a => event (g x a k = true)) (fun a => (hc k a).weaken sub) (fun a => e a k)).up
        (by decide)
  have part (j) : Small V R 78 (fun x => eval (rows μ) s (v x).1 (d x) (u j x)) :=
    (t.compute sub d (u j) hd (bits j)).pad cost
  exact (Small.sum (by simpa using hm) part).two .div
    (.lit (Fintype.card (Fin (m^2))) (natural (by simpa using hm)))

end DNF.Dynamic

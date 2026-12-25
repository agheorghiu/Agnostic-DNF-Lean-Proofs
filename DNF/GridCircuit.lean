import DNF.Execution
import DNF.Batch

/-! The stored grid can be evaluated by a circuit. The recurrence pays
for one line at each internal node, including across padding sections. -/
noncomputable section
namespace DNF.Arithmetic
open Restriction Cartesian Color
variable {X : Type} {n b m R κ : ℕ} {S : Set (X → ℝ)} (μ : Law (Line (Word n) κ))

def RowsCost (R : ℕ) (s : List (Fin b)) (t : Tapes (rows μ) s) :=
  (s ≠ [] → ∀ data z, Compact R (eval (rows μ) s t data z)) ∧
  ∀ {X : Type} {S : Set (X → ℝ)} (data : X → Index κ s → ℝ) (z : X → Rows n b),
    (∀ j, Small S R 0 (fun x => data x j)) → (∀ i, Bits S R 0 fun x => z x i) →
    Build R S (fun x => eval (rows μ) s t (data x) (z x)) (calls κ s * R^70 + κ^s.length)

theorem rows_cost (h : μ.Supports (Kernel R)) (s : List (Fin b)) :
    (draw (rows μ) s).Supports (RowsCost μ R s) := by
  induction s with
  | nil =>
    intro f g eq
    apply eq
    refine ⟨by simp,?_⟩
    intro X S data z hd _
    simpa only [calls,zero_mul,zero_add,List.length_nil,pow_zero,eval] using
      (show Build _ _ _ 1 from hd Fin.elim0)
  | cons i s ih =>
    intro f g eq
    simp only [draw,Law.avg_bind,Law.avg_map]
    apply ih; intro t ht
    apply h; intro l hl
    apply eq
    refine ⟨fun _ data z => hl.1 _ _,?_⟩
    intro X S data z hd hz
    by_cases hs : s = []
    · subst s
      have q := hl.2 (fun x j => data x (Fin.cons j Fin.elim0)) (fun x => z x i)
        (fun _ => hd _) (hz i)
      exact Build.pad q (by simp [calls])
    let u (j : Fin κ) (x : X) := eval (rows μ) s t
      (fun a => data x (Fin.cons j a)) (put (rows μ) i (l.site j) (z x))
    have hu (j) : Build R S (u j) (calls κ s * R^70 + κ^s.length) := by
      apply ht.2 _ _ (fun _ => hd _)
      intro r
      by_cases hr : r = i
      · subst r
        change Bits S R 0 (fun x => (Equiv.funSplitAt i (Word n)).symm
          (l.site j,fun k => z x k.val) i)
        simp only [Equiv.funSplitAt_symm_apply,dif_pos rfl]
        exact fixed _
      · change Bits S R 0 (fun x => (Equiv.funSplitAt i (Word n)).symm
          (l.site j,fun k => z x k.val) r)
        simp only [Equiv.funSplitAt_symm_apply,dif_neg hr]
        exact hz r
    have hv := hl.2 (S := S ∪ Set.range u) (fun x j => u j x) (fun x => z x i)
      (fun j => Small.source (.inr ⟨j,rfl⟩)) (fun j => (hz i j).weaken Set.subset_union_left)
    refine (Build.store u hu (fun j x => ht.1 hs _ _) hv).pad ?_
    rw [Fintype.card_fin,calls,List.length_cons,pow_succ]
    exact le_of_eq (by ring)

variable [NeZero b] [NeZero m]

def GridCost (b m R : ℕ) [NeZero b] [NeZero m] (t : Random μ b m) :=
  ∀ {X : Type} {S : Set (X → ℝ)} (data : X → Addresses b κ → ℝ) (z : X → Word n),
    (∀ j, Small S R 0 (fun x => data x j)) → Bits S R 0 z →
    Small S R 76 (fun x => calcGrid μ t (data x) (z x))

theorem grid_cost [hr : Fact (4 ≤ R)] (h : μ.Supports (Kernel R))
    (hk : 1 ≤ κ) (hb : b ≤ R) (hq : κ^b ≤ R) (hm : m^2 ≤ R) :
    (tapes μ b m).Supports (GridCost μ b m R) := by
  intro f g eq
  simp only [tapes,Law.avg_bind,Law.avg_map]
  apply Law.congr; intro c
  apply rows_cost μ h; intro t ht
  apply Law.congr; intro r
  apply eq
  intro X S data z hd hz
  let s := List.finRange b
  have e : calls κ s * R^70 + κ^s.length ≤ R^73 := by
    have x := calculation_count s hk
    have len : s.length = b := List.length_finRange
    rw [len] at x ⊢
    have a : calls κ s ≤ R^2 := by rw [sq]; exact x.trans (Nat.mul_le_mul hb hq)
    have z := Nat.mul_le_mul_right (R^70) a
    rw [← pow_add] at z
    change calls κ s * R^70 ≤ R^72 at z
    have v := hr.out
    have e : R ≤ R^72 := le_self_pow₀ (by omega) (by decide)
    exact (by omega : _ ≤ 2*R^72+1).trans (Small.cap R 72)
  let y (j : Fin (m^2)) (x : X) := pack c 0 (z x,r j)
  have hy (j : Fin (m^2)) (i : Fin b) : Bits S R 0 (fun x => y j x i) := by
    intro k
    change Small S R 0 (fun x => event ((Equiv.funSplitAt 0 (Word n)).symm
      (z x,r j) (Equiv.swap 0 (c k) i) k = true))
    by_cases ha : Equiv.swap 0 (c k) i = 0
    · simp only [ha,Equiv.funSplitAt_symm_apply,dif_pos rfl]; exact hz _
    · simp only [Equiv.funSplitAt_symm_apply,dif_neg ha]; exact Small.lit _ (Fits.indicator _)
  have p (j) : Small S R 73 (fun x => eval (rows μ) s t (data x) (y j x)) :=
    (ht.2 data (y j) hd (hy j)).pad e
  exact (Small.sum (by simpa using hm) p).two .div
    (.lit (Fintype.card (Fin (m^2))) (natural (by simpa using hm)))

end DNF.Arithmetic

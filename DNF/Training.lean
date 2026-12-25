import DNF.GridCircuit

/-! Circuits for all reconstruction rounds. The induction uses a continuation:
the previous grid's output is needed only on the next grid. We store those
values once before advancing to the next round. -/
noncomputable section
namespace DNF.Arithmetic
open Restriction Batch Color Quadratic
variable {X : Type} {S : Set (X → ℝ)} {b n m i c R B L : ℕ}
  [NeZero b] [NeZero m] (A : Algorithm n)

theorem store_grid [hr : Fact (4 ≤ R)] [NeZero B] [NeZero L] (h : A.queries b ≤ R)
    (hi : i ≤ R) (hl : L^2 ≤ R) (hb : B*m^2 ≤ 2^(4*R))
    {a : History A b m i} (g : ∀ j, GridCost A.tape b m R (a j))
    (good : ∀ j, Oracle.Good A b m B (a j))
    (v : X → Score (Word n)) (prec : ∀ x, Local.Grid (L^2) (v x).val)
    (hv : ∀ j, Small S R 3 (fun x => (v x).val (address A a j))) (f : X → ℝ)
    (cont : ∀ U : Set (X → ℝ), S ⊆ U →
      (∀ z : X → Word n, Bits U R 0 z →
        Small U R 76 (fun x => (state A (v x) a).val (z x))) → Build R U f c) :
    Build R S f (i*R^80+c) := by
  induction i generalizing c with
  | zero =>
    rw [zero_mul,zero_add]
    exact cont S (Set.Subset.refl _) fun _ _ =>
      (Small.lit (R := R) 0 Fits.zero).up (by decide)
  | succ i ih =>
    let p := Fin.tail a
    let addr := site A.tape (a 0)
    let d (j : Addresses b A.κ) (x : X) := (input i (state A (v x) p) (v x)).val (addr j)
    have recCost := ih (c := R^80+c) (a := p) (by omega) (fun j => g j.succ)
      (fun j => good j.succ)
      (fun j => hv (j.1.succ,j.2))
    rw [Nat.succ_mul,add_assoc]
    apply recCost
    intro U sub prev
    have hd (j) : Small U R 79 (d j) := by
      have val := (hv (0,j)).weaken sub
      exact (((Small.lit i (natural (by omega))).two .mul (prev _ (fixed (addr j)))).two .add val).two .div
        (.lit ((i:ℝ)+1) (by simpa using natural hi))
    let V := U ∪ Set.range d
    have step (z : X → Word n) (hz : Bits V R 0 z) :
        Small V R 76 (fun x => (state A (v x) a).val (z x)) := by
      apply (g 0 (fun x j => d j x) z (fun j => Small.source (.inr ⟨j,rfl⟩)) hz).rewire
      intro x
      exact A.evaluates _ (input i (state A (v x) p) (v x)) _
    have precD (j) (x) : Compact R (d j x) := by
      have q := Oracle.input_grid (prec x) (precise_state A p (fun j => good j.succ) (v x)) i
      apply Fits.grid (q (addr j)) ((input i (state A (v x) p) (v x)).property _)
      refine (Nat.mul_le_mul (Nat.mul_le_mul (power_limit hi) hb) (power_limit hl)).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine (Build.store d hd precD (cont V (sub.trans Set.subset_union_left) step)).pad ?_
    rw [A.addresses]
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ 79).symm) _

theorem trained [hr : Fact (4 ≤ R)] [NeZero B] [NeZero L] (h : A.queries b ≤ R)
    (hl : L^2 ≤ R) (hb : B*m^2 ≤ 2^(4*R))
    {a : History A b m i} (g : ∀ j, GridCost A.tape b m R (a j))
    (good : ∀ j, Oracle.Good A b m B (a j))
    (v : X → Score (Word n)) (prec : ∀ x, Local.Grid (L^2) (v x).val)
    (hv : ∀ j, Small S R 3 (fun x => (v x).val (address A a j)))
    {z : X → Word n} (hz : Bits S R 0 z) (hi : i ≤ R) (t : Fin (2*(L*(B*m^2)))) :
    Small S R 86 (fun x => (predictAt A B L a (v x) t).val (z x)) := by
  have l : L ≤ R := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans hl
  refine Build.pad (store_grid A (c := R^83) h hi hl hb g good v prec hv _ ?_) ?_
  · intro U sub prev
    have q := (((Small.lit i (natural hi)).two .mul (prev z fun j => (hz j).weaken sub)).two .div
      (.lit L (natural l))).one .clip
    have lim : 2*(L*(B*m^2)) ≤ 2^(8*R) := by
      refine (Nat.mul_le_mul (by decide : 2 ≤ 2^1) (Nat.mul_le_mul (power_limit l) hb)).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := hr.out; omega)
    have ht : Compact R (Oracle.threshold _ t) := by
      simpa [Oracle.threshold] using ratio (R := R) (Nat.succ_le_of_lt t.isLt |>.trans lim) lim
    exact ((((Small.lit 1 Fits.one).two .add q).two .div (.lit 2 two)).two .sub
      (.lit (Oracle.threshold _ t) ht)).one .sign
  · have a := hr.out
    have s : i*R^80 ≤ R^83 := (Nat.mul_le_mul_right _ hi).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))
    have x := (Small.cap R 83).trans (Nat.pow_le_pow_right (by omega) (by decide : 83+1 ≤ 86))
    omega

theorem margin_trained [hr : Fact (4 ≤ R)] (h : A.queries b ≤ R)
    {a : Random A.tape b m} (g : GridCost A.tape b m R a)
    (v : X → Score (Word n)) (prec : ∀ x, Local.Grid 1 (v x).val)
    (hv : ∀ j, Small S R 3 (fun x => (v x).val (site A.tape a j)))
    {z : X → Word n} (hz : Bits S R 0 z) :
    Small S R 86 (fun x => (classify (Color.run A.tape a (v x))).val (z x)) := by
  let u (j : Addresses b A.κ) (x : X) := (v x).val (site A.tape a j)
  let U := S ∪ Set.range u
  have q := g (S := U) (fun x j => u j x) z (fun j => Small.source (.inr ⟨j,rfl⟩))
    (fun j => (hz j).weaken Set.subset_union_left)
  have w : Small U R 77 (fun x => (classify (Color.run A.tape a (v x))).val (z x)) :=
    (q.one .sign).rewire (fun x => congrArg sgn (A.evaluates _ (v x) _))
  refine (Build.store u hv (fun j x => Fits.grid (prec x _) ((v x).property _)
    (one_le_pow₀ (by decide))) w).pad ?_
  rw [A.addresses]
  have a := hr.out
  have s : A.queries b * R^3 ≤ R^77 := (Nat.mul_le_mul_right _ h).trans (by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))
  have x := (Small.cap R 77).trans (Nat.pow_le_pow_right (by omega) (by decide : 77+1 ≤ 86))
  omega

end DNF.Arithmetic

import DNF.Oracle
import DNF.Learning

/-! Denominators of the exact arithmetic. The section average contributes
`m²` to the denominator. No factor depends on the number of directions or
on the denominators from previous rounds. -/
noncomputable section
open Finset
namespace DNF.Oracle
open Restriction Local
variable {X I S P : Type} {n k l b m B L N : ℕ}

theorem average [NeZero N] {v : Fin N → ℝ} (h : Grid B v) :
    ∃ j : ℤ, (uniform (Fin N)).avg v * (B*N:ℕ) = (j:ℝ) := by
  choose j hj using h
  refine ⟨∑ i, j i,?_⟩
  have p : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [uniform,Fintype.card_fin,Nat.cast_mul,Int.cast_sum,← hj,← sum_mul]
  field_simp; ring

theorem empirical [Fintype X] (y : Score X) (N : ℕ) [NeZero N] :
    (table y N).Supports (fun v => Grid N v.val) := by
  intro f g h
  simp only [table,Law.avg_map]
  apply Law.congr
  intro a
  apply h
  intro x
  have p : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  choose j hj using fun i => int_sign (a i).property x
  exact ⟨∑ i, j i,by simp [uniform,Int.cast_sum,hj,p]⟩

theorem input_grid {f u : Score X} (hf : Grid L f.val) (hu : Grid B u.val) (i : ℕ) :
    Grid ((i+1)*B*L) (Quadratic.input i u f).val := by
  intro x
  obtain ⟨j,hj⟩ := hf x
  obtain ⟨a,ha⟩ := hu x
  refine ⟨(i:ℤ)*a*L+j*B,?_⟩
  push_cast
  rw [← ha,← hj]
  have e := Quadratic.input_eq i u f x
  linarith only [congrArg (fun z : ℝ => z*B*L) e]

theorem residual_grid {v : Score X} {a : I → ℝ} (hv : Grid B v.val) (ha : Grid L a)
    (p : I → X) : Grid (2*B*L) (fun i => (a i - v.val (p i))/2) := by
  intro i
  obtain ⟨j,hj⟩ := ha i
  obtain ⟨z,hz⟩ := hv (p i)
  refine ⟨j*B-z*L,?_⟩
  push_cast; rw [← hj,← hz]; ring

theorem estimate_grid [NeZero N] {a : Fin N → ℝ} (ha : Grid L a)
    (cs : I → Score X) (hc : ∀ i, IntegerVal (cs i).val) (z : Fin N → X) :
    Grid (L*N) (Update.estimate cs z a) := by
  intro i
  have d : Grid L (fun j => a j * (cs i).val (z j)) := by
    intro j
    obtain ⟨m,hm⟩ := ha j
    obtain ⟨u,hu⟩ := hc i (z j)
    refine ⟨m*u,?_⟩
    rw [Int.cast_mul,← hm,← hu]; ring
  simpa only [uniform,Fintype.card_fin,Update.estimate] using average d

def Precise (B : ℕ) (A : Algorithm n) :=
  A.tape.Supports (fun l => ∀ data, Grid B (l.eval data))

theorem local_precision (n k l : ℕ) : Precise (denom l) (Reduction.line n k l) := by
  intro f g h
  simp only [Reduction.line,Naming.tape,Local.line,Update.Search.solve,
    Update.Search.program,Law.avg_map]
  exact Law.congr _ fun t => h _ fun _ => line_grid _ (integral _ _) t _

theorem parity_precision (n t : ℕ) : Precise (2^(t+1)) (Threshold.parity n t) := by
  intro f g h
  simp only [Threshold.parity,Parity.line,Update.Search.solve,Update.Search.program,Law.avg_map]
  apply Law.congr; intro tape
  apply h
  have e : tol t/2 = 1/((2^(t+1) : ℕ):ℝ) := by
    rw [tol,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_div]
  intro data
  have hi : Integral (Parity.engine n t (tol t)) :=
    fun _ _ _ _ => int_sign ((Walsh.cube n).sign _)
  exact (congrArg (fun γ => Grid (2^(t+1))
    (((Parity.engine n t (tol t)).compile γ tape).eval data)) e).mpr (line_grid _ hi tape data)

open Color Cartesian
variable {A : Algorithm n} [NeZero b] [NeZero m]

def Good (A : Algorithm n) (b m B : ℕ) [NeZero b] [NeZero m] (r : Random A.tape b m) :=
  ∀ data, Grid (B*m^2) (calcGrid A.tape r data)

theorem grid_precision (h : Precise B A) :
    (tapes A.tape b m).Supports (Good A b m B) := by
  intro f g eq
  have aux (s : List (Fin b)) (hs : s ≠ []) :
      (draw (rows A.tape) s).Supports (fun t => ∀ data x,
        ∃ j : ℤ, eval (rows A.tape) s t data x * B = (j:ℝ)) := by
    cases s with
    | nil => contradiction
    | cons i s =>
      intro F G e
      rw [draw,Law.avg_bind,Law.avg_bind]
      apply Law.congr; intro t
      simp only [Law.avg_map]
      exact h _ _ fun l hl => e _ fun _ _ => hl _ _
  simp only [tapes,Law.avg_bind,Law.avg_map]
  apply Law.congr; intro c
  apply aux _ (by intro z; have := congrArg List.length z; simp [NeZero.ne b] at this)
  intro t ht
  apply Law.congr; intro z
  apply eq
  intro data x
  exact average (fun i => ht data _)

theorem round_grid (r : Random A.tape b m) (h : Good A b m B r) (v : Score (Word n)) :
    Grid (B*m^2) (Color.run A.tape r v).val := by
  intro x
  rw [← A.evaluates]
  exact h _ _

theorem dyadic (u : ℕ) : denom (3*u+1)*Reduction.padding u^2 = 2^(12*u+6) := by
  rw [denom,Reduction.padding,← pow_mul,show 4 = (2:ℕ)^2 by decide,
    ← pow_add,← pow_add]; congr 1; omega

theorem bits_per_round (u i L : ℕ) (hl : L ≤ 2^u) (hi : i < L^2) :
    (i+1)*(denom (3*u+1)*Reduction.padding u^2)*L^2 ≤ 2^(16*u+6) := by
  rw [dyadic]
  have q : L^2 ≤ 2^(u*2) := by rw [pow_mul]; gcongr
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_trans hi q)) q).trans_eq
    (by rw [← pow_add,← pow_add]; congr 1; omega)

end DNF.Oracle

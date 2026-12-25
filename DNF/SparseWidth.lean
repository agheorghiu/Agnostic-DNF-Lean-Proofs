import DNF.Regimes
import DNF.Ordinary

/-! Substituting explicit sparse CNFs in the reconstruction. We round
`log L / (512 log log L)` down and use at least width two. The integer
inequalities include the rounding and the lower bound on accuracy. -/
noncomputable section
open Finset
namespace DNF.Sparse
open Restriction Description Cost
variable {n D u L b w : ℕ} {p q : Rate} {P : Word n → ℝ} {A ξ H : ℝ}

def factor (D : ℕ) := 128*D^3*M D^(D-1)
def width (L : ℕ) := max 2 (Nat.log 2 L / (512*lg (lg L)))

theorem factor_le (hd : 1 ≤ D) : factor D ≤ 2^(56*D*lg D) := by
  have t := lg_bound D
  have j := lg_pos hd
  have a := times (times (by decide : 128 ≤ 2^7) (power t 3))
    (power (power (times (by decide : 16 ≤ 2^4) t) 8) (D-1))
  refine grow a ?_
  have le := Nat.mul_le_mul_left ((4+lg D)*8) (Nat.sub_le D 1)
  nlinarith [Nat.le_mul_of_pos_left (lg D) hd, Nat.le_mul_of_pos_right D j]

theorem lengths (hd : 1 ≤ D) (hu : 1024*D^2 ≤ u) :
    1 ≤ limit D u ∧ limit D u + 1 ≤ 2^(3*u+1) := by
  have pos : 0 < u := by nlinarith
  have a : 56*D*lg D ≤ u := by nlinarith [Nat.mul_le_mul_left (56*D) (lg_le D)]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by unfold limit M; positivity),?_⟩
  exact grow (more (times (factor_le hd) (Nat.lt_two_pow_self (n := u)).le)) (by omega)

theorem width_bounds (h : 2 ≤ L) :
    2 ≤ width L ∧ width L ≤ lg L ∧
    lg L ≤ 1024*width L*lg (lg L) ∧ width L*lg (lg L) ≤ 2*lg L := by
  have r : 2 ≤ lg L := by
    have a : L+1 ≤ 2^lg L := top _
    by_contra! b
    have := a.trans (pow2 (show lg L ≤ 1 by omega))
    omega
  let z := Nat.log 2 L
  let d := 512*lg (lg L)
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    have := lg_pos (by omega : 1 ≤ lg L)
    unfold d; positivity)
  have hlo : lg L ≤ z+1 := (log_compare L).1
  have hhi : z ≤ lg L := (log_compare L).2
  have q : z/d ≤ width L := le_max_right _ _
  refine ⟨le_max_left _ _,max_le r ((Nat.div_le_self _ _).trans hhi),?_,?_⟩
  · have a : lg L ≤ (width L+1)*d := by
      rw [mul_comm]
      exact hlo.trans (Nat.succ_le_of_lt ((Nat.lt_mul_div_succ z hd).trans_le
        (Nat.mul_le_mul_left d (Nat.succ_le_succ q))))
    have b := Nat.mul_le_mul_right d (show width L+1 ≤ 2*width L by unfold width; omega)
    exact (a.trans b).trans_eq (by unfold d; ring)
  · rcases max_choice 2 (z/d) with e|e
    · change width L = 2 at e
      rw [e]; exact Nat.mul_le_mul_left _ (lg_le _)
    · change width L = z/d at e
      have a : d * width L ≤ z := by rw [e]; exact Nat.mul_div_le _ _
      unfold d at a
      nlinarith

theorem eighth_power (h : 2 ≤ L) : factor (width L)^8 ≤ (2^72)^8 * L := by
  obtain ⟨lo,hi,_⟩ := width_bounds h
  by_cases e : width L = 2
  · rw [e]
    exact (show factor 2 ^ 8 ≤ (2^72)^8 by decide).trans (Nat.le_mul_of_pos_right _ (by omega))
  have a : width L = Nat.log 2 L / (512*lg (lg L)) := by
    unfold width at *; omega
  have b : 512*lg (lg L)*width L ≤ Nat.log 2 L := by rw [a]; exact Nat.mul_div_le _ _
  have c : lg (width L) ≤ lg (lg L) := Nat.clog_mono_right _ (by omega)
  refine (grow (power (factor_le (by omega : 1 ≤ width L)) 8) ?_).trans
    ((Nat.pow_log_le_self 2 (by omega : L ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  nlinarith [Nat.mul_le_mul_left (width L) c]

theorem substitution (hd : 1 ≤ D) (hu : 1024*D^2 ≤ u) :
    Reduction.Substitution (n := n) D u (Local.Encoded (Naming.all n (limit D u))) := by
  rintro _ ⟨C,hw,rfl⟩
  obtain ⟨m,F,hm,le,_,below,err⟩ := sparse hd hu C (fun T ht => (hw T ht).le)
  let e := fun x => cnf C x - ∑ i, cnf (F i) x
  refine ⟨⟨m,fun _ => 1,fun i => cnf (F i),
    fun i => Naming.encode_cnf (lengths hd hu).1 _ (le i).2,e,fun x => by simp [e]⟩,?_,?_⟩
  · change (∑ _i : Fin m, |(1:ℝ)|) ≤ _
    simp only [abs_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast hm
  · change l1 e ≤ _
    have pos (x) : 0 ≤ e x := sub_nonneg.mpr (below x)
    simpa only [l1,abs_of_nonneg (pos _)] using
      (show (uniform _).avg (fun x => e x) ≤ 1/2^u from err)

variable [NeZero b]

theorem reconstruction (s : Reduction.Setup p q w D u b) (hu : 1024*D^2 ≤ u)
    (h : Before p w P A ξ) (hh : 0 ≤ H) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n)) :
    (Reduction.program n b u (limit D u)).avg (fun F => |corr P (g.val-(F g).val)|) ≤
      Reduction.rho b u A ξ H := by
  have hd := le_trans (by decide : 1 ≤ 2) s.width
  obtain ⟨hk,hl⟩ := lengths hd hu
  exact Reduction.reconstruction_with s (substitution hd hu)
    (Local.matching _ hk hl (fun _ h => h)) h hh hp g

end DNF.Sparse

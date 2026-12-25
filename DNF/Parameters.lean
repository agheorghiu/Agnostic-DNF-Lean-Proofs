import DNF.Reconstruction

/-! Rounding and explicit trial counts. Both validation and grid sizes
use base-two logarithms rounded up to a whole number of bits. -/
noncomputable section
open Real
namespace DNF.Params
variable {a ε δ : ℝ} {b c d w D u : ℕ}

def bits (x : ℝ) := Nat.clog 2 ⌈x⌉₊
def up (x : ℝ) := 2^(bits x)
instance (x : ℝ) : NeZero (up x) := ⟨by unfold up; positivity⟩

theorem bits_le {x : ℝ} {l : ℕ} : bits x ≤ l ↔ x ≤ 2^l := by
  rw [bits,← Nat.le_pow_iff_clog_le (by decide : 1 < 2),Nat.ceil_le]
  norm_cast

theorem round (x : ℝ) : x ≤ (up x:ℝ) := by
  simpa [up] using (bits_le (x := x)).mp le_rfl

theorem round_bound (h : 0 < a) : (up a:ℝ) ≤ 2*(a+1) := by
  simpa [up,bits] using Bucket.round_up h

def rate (b : ℕ) [NeZero b] := Color.rate b

theorem ext {p q : Rate} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr

theorem product (b c : ℕ) [NeZero b] [NeZero c] :
    (rate b).times (rate c) = rate (b*c) := by
  apply ext
  simp [rate,Color.rate,Rate.times,mul_comm]

theorem power (b d : ℕ) [NeZero b] : (rate b).power d = rate (b^d) := by
  apply ext
  simp [rate,Color.rate,Rate.power]

theorem unchanged : rate 1 = Rate.all := by
  apply ext; simp [rate,Color.rate,Rate.all]

def thin (w : ℕ) := up (512*w)
def shrink (w D : ℕ) := up (64*w/D)
instance (w : ℕ) : NeZero (thin w) := by unfold thin; infer_instance
instance (w D : ℕ) : NeZero (shrink w D) := by unfold shrink; infer_instance

theorem small (w : ℕ) : 512*(rate (thin w)).val*w ≤ 1 := by
  have ht : (0:ℝ) < thin w := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 512*(w:ℝ) ≤ thin w := round _
  change 512*(1/(thin w:ℝ))*w ≤ 1
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_one ht]
  exact h

theorem setup (b : ℕ) [NeZero b] (hd : 2 ≤ D) (hw : D ≤ w) (hu : 64*D ≤ u) :
    Reduction.Setup (rate b) (rate (shrink w D)) w D u (b*shrink w D) := by
  have ht : (0:ℝ) < shrink w D := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 64*(w:ℝ)/D ≤ shrink w D := round _
  refine ⟨hd,hw,hu,div_pos one_pos ht,?_,product _ _⟩
  change 64*(1/(shrink w D:ℝ))*w ≤ D
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm (D:ℝ)]
  exact (div_le_iff₀ (by exact_mod_cast (show 0 < D by omega) : (0:ℝ)<D)).mp h

def width (w : ℕ) := max 2 (Nat.log 2 w / 288)
theorem width_range (hw : 2 ≤ w) : 2 ≤ width w ∧ width w ≤ w :=
  ⟨le_max_left _ _,max_le hw ((Nat.div_le_self _ _).trans (Nat.log_le_self _ _))⟩

def repeats (a δ : ℝ) := ⌈Update.logCount (2/δ)/a⌉₊+1
def validation (a δ : ℝ) (J : ℕ) := Update.checks (2*a) (δ/2) J
instance (a δ : ℝ) : NeZero (repeats a δ) := by unfold repeats; infer_instance
instance (a δ : ℝ) (J : ℕ) : NeZero (validation a δ J) := by unfold validation; infer_instance

theorem repeat_ok (ha : 0 < a) (hu : a ≤ 1) (hd : 0 < δ) :
    (1-a)^repeats a δ ≤ δ/2 := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hu) (one_sub_le_exp_neg a) _).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have h : log (2/δ) ≤ repeats a δ * a :=
    (Update.le_logCount (by positivity)).trans
      ((div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))))
  have e := (log_le_iff_le_exp (by positivity)).mp h
  linarith [(div_le_iff₀ hd).mp e]

theorem validate_ok (ha : 0 < a) (hd : 0 < δ) (J : ℕ) [NeZero J] :
    2*J*exp (-2*validation a δ J*(a/4)^2) ≤ δ/2 := by
  rw [show a/4 = (2*a)/8 by ring]
  have hj : (0:ℝ) < J := Nat.cast_pos.mpr (NeZero.pos _)
  exact Update.enough_checks (by positivity) (by positivity)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) (by positivity)

end DNF.Params

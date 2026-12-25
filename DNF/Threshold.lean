import DNF.Parameters
import DNF.Separator
import DNF.Weighted

/-! The two one-grid algorithms for an unknown threshold. The hypothesis
distribution depends on bounds and labels, never on the separator. -/
noncomputable section
open Finset
namespace DNF.Threshold
open Restriction Circuit Switch Params
variable {n s m d D w b u t : ℕ} {Y : Hyp (Word n)} {W ε δ : ℝ}

def label (Y : Hyp (Word n)) : Score (Word n) := ⟨Y.val,Y.property.bounded⟩
def trials (δ : ℝ) := repeats (3/4) δ
instance (δ : ℝ) : NeZero (trials δ) := by unfold trials; infer_instance
def train (R : Law (Score (Word n) → Score (Word n))) (Y : Hyp (Word n)) (ε δ : ℝ) :=
  validate ((R.map (fun F => F (label Y))).map classify) (label Y) (trials δ)
    (validation ε δ (trials δ))

theorem succeeds (H : Separator Y m d W) (R : Law (Score (Word n) → Score (Word n)))
    (he : 0 < ε) (hd : 0 < δ)
    (bound : R.avg (fun F => |corr H.score (Y.val-(F (label Y)).val)|) ≤ ε/16) :
    (train R Y ε δ).prob (fun h => ε < risk Y.val h.val) ≤ δ := by
  have ht : (1/4:ℝ)^trials δ ≤ δ/2 := by
    simpa only [show (1:ℝ)-3/4 = 1/4 by norm_num] using
      repeat_ok (by norm_num : (0:ℝ) < 3/4) (by norm_num) hd
  exact margin Y H.score H.margin (R.map fun F => F (label Y)) he bound ht (validate_ok he hd _)

def beta (m d : ℕ) := thin 1 * thin (residualDepth m)^d
instance (m d : ℕ) : NeZero (beta m d) := by unfold beta; infer_instance
theorem stages (m d : ℕ) : rate (beta m d) =
    (rate (thin 1)).times ((rate (thin (residualDepth m))).power d) := by
  rw [power,product]; rfl

def M (m d : ℕ) (W : ℝ) := 2*W*factor m^(d+1)
theorem weight (h : 1 ≤ W) (m d : ℕ) : W ≤ M m d W := by
  have k : 1 ≤ factor m := by unfold factor; simp
  exact (by linarith : W ≤ 2*W).trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ k))

theorem before (hm : 1 ≤ m) (H : Separator Y m d W) :
    Before (rate (beta m d)) (residualDepth m) H.score (M m d W) 0 := by
  rw [stages]
  have h (i) : Approx ((rate (thin 1)).times ((rate (thin (residualDepth m))).power d))
      (Narrow (residualDepth m+1)) (bit (H.g i)) (2*factor m^(d+1)) 0 :=
    many hm le_rfl (small 1) (small _) (H.child i)
  obtain ⟨r,hr,he⟩ := approx_linear H.a _ h
  refine ⟨r,hr.trans ?_,he⟩
  unfold M
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.bound (by norm_num))
    (by unfold factor; positivity)

def blocks (m d D : ℕ) := beta m d * shrink (residualDepth m) D
instance (m d D : ℕ) : NeZero (blocks m d D) := by unfold blocks; infer_instance
def amt (m d D : ℕ) (W ε : ℝ) := max (64*D) (bits (256*blocks m d D*M m d W/ε))
def reconstruction (n m d D : ℕ) (W ε : ℝ) :=
  Reduction.program n (blocks m d D) (amt m d D W ε)
    (Description.lengthBound D (amt m d D W ε))

theorem trade (hm : 1 ≤ m) (hd : 2 ≤ D) (hw : D ≤ residualDepth m)
    (H : Separator Y m d W) (he : 0 < ε) (hδ : 0 < δ) :
    (train (reconstruction n m d D W ε) Y ε δ).prob (fun h => ε < risk Y.val h.val) ≤ δ := by
  let b := blocks m d D
  let u := amt m d D W ε
  have hu : 64*D ≤ u := le_max_left _ _
  have lim : 256*b*M m d W/ε ≤ 2^u := bits_le.mp (le_max_right _ _)
  have ll := (div_le_iff₀ he).mp lim
  have hW := H.one_le
  refine succeeds H _ he hδ ?_
  have a := Reduction.reconstruction (setup (beta m d) hd hw hu)
    (before hm H) (by linarith : 0 ≤ W) H.bounded (label Y)
  refine a.trans ((Reduction.realizable_error b (by omega) hW (weight hW m d)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show 0 ≤ ε*2^u by positivity]

def K (d : ℕ) := (60:ℝ)*2^(d+1)
theorem K_ge (d : ℕ) : 1 ≤ K d :=
  (by norm_num : (1:ℝ) ≤ 60).trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num)))

theorem parity_repr (hm : 1 ≤ m) (H : Separator Y m d W) (t : ℕ) :
    Approx (rate (beta m (d+1))) (Parity.short t) H.score (K d * W) (K d * W / 4^t) := by
  rw [stages]
  let p := (rate (thin 1)).times ((rate (thin (residualDepth m))).power (d+1))
  have child (i) : Approx p (Parity.short t) (bit (H.g i)) (K d) (K d / 4^t) := by
    choose r hw he using fun a => Spectrum.truncate t (bit (H.g i) ∘ complete a)
    have bound := Spectrum.weighted hm le_rfl (small 1) (small _) (H.child i)
    refine ⟨r,((p.coin n).mono hw).trans bound,((p.coin n).mono he).trans ?_⟩
    rw [Law.div]
    exact div_le_div_of_nonneg_right bound (by positivity)
  obtain ⟨r,hr,he⟩ := approx_sum (f := H.score) H.a _ 0 (by simp [Separator.score]) child
  have le := mul_le_mul_of_nonneg_left H.bound (zero_le_one.trans (K_ge d))
  rw [mul_comm _ (K d)] at hr
  refine ⟨r,hr.trans le,he.trans ?_⟩
  rw [show l1 (0 : Word n → ℝ) = 0 by simp [l1,Law.const],add_zero,← mul_div_assoc,
    mul_comm _ (K d)]
  exact div_le_div_of_nonneg_right le (by positivity)

def precision (b d : ℕ) (W ε : ℝ) := bits (128*b*K d*W/ε)
def parity (n t : ℕ) : Algorithm n := ⟨_,Parity.line n t (Local.tol t),Parity.uniform_sites⟩
def parityGrid (n b t : ℕ) [NeZero b] := (parity n t).reconstruct b (2^t)
def fast (n m d : ℕ) (W ε : ℝ) :=
  parityGrid n (beta m (d+1)) (precision (beta m (d+1)) d W ε)

theorem parity_grid (hm : 1 ≤ m) (H : Separator Y m d W) (t : ℕ) (g : Score (Word n)) :
    (parityGrid n (beta m (d+1)) t).avg (fun F => |corr H.score (g.val-(F g).val)|) ≤
      6*beta m (d+1)*K d*W / 2^t := by
  let b := beta m (d+1)
  let η := Local.tol t
  have hW := H.one_le
  have hw : 0 ≤ W := by linarith
  have he := (Local.tol_pos t).le
  have ok : Matches (parity n t).tape (Parity.short t) η :=
    fun _ hh => Parity.match_parities t (Local.tol_pos t) hh
  have a := Color.grid _ ok (parity_repr hm H t).lines hw he H.bounded g (2^t)
  refine a.trans ?_
  have bp : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have ww : W ≤ K d*W := le_mul_of_one_le_left hw (K_ge _)
  have e : (K d*W)/4^t ≤ K d*W*Local.tol t := by
    rw [Local.tol,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (hw.trans ww) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have p1 := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg b)
  have p2 := mul_le_mul_of_nonneg_right ww (mul_nonneg (Nat.cast_nonneg b) he)
  have p3 := le_mul_of_one_le_left (mul_nonneg hw he) bp
  change b*(η*(K d*W)+2*(K d*W/4^t)+2*W*η)+W*(1/((2^t : ℕ):ℝ)) ≤ 6*b*K d*W/2^t
  rw [Nat.cast_pow,Nat.cast_ofNat]
  unfold η
  simp only [Local.tol,div_eq_mul_inv] at p1 p2 p3 ⊢
  linarith

theorem threshold (hm : 1 ≤ m) (H : Separator Y m d W) (he : 0 < ε) (hd : 0 < δ) :
    (train (fast n m d W ε) Y ε δ).prob (fun h => ε < risk Y.val h.val) ≤ δ := by
  let b := beta m (d+1)
  refine succeeds H (fast n m d W ε) he hd ?_
  refine (parity_grid hm H (precision b d W ε) (label Y)).trans ?_
  have h : 128*b*K d*W/ε ≤ 2^precision b d W ε := bits_le.mp le_rfl
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_le_iff₀ he).mp h,show 0 ≤ ε*2^precision b d W ε by positivity]

end DNF.Threshold

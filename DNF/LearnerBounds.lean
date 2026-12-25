import DNF.Scaling

/-! Parameter bounds for the learning theorems. The two quantities in
`Resources` count oracle calls and the size of a line's candidate set.
These estimates include all validation inputs. -/
noncomputable section
namespace DNF.Cost
open Params Circuit Switch
variable {s n w r b d u a D : ℕ} {ε δ W : ℝ}

def Resources (n q c E : ℕ) (δ : ℝ) :=
  q ≤ 2^(240*E+16*dim n+conf δ) ∧ c ≤ 2^(240*E+16*dim n+conf δ)

def agnQ (n d w : ℕ) (ε δ : ℝ) :=
  agnosticBatch ε δ (queries n (Agnostic.blocks d w) (Agnostic.amt d w ε) (width w))

def agnC (n d w : ℕ) (ε : ℝ) :=
  let u := Agnostic.amt d w ε
  cap n (Description.lengthBound (width w) u) u

def agnE (d w : ℕ) (ε : ℝ) :=
  let u := Agnostic.amt d w ε
  charge (Agnostic.blocks d w) u (Description.lengthBound (width w) u)

theorem agnostic (n d : ℕ) (hw : 2 ≤ w) (he : 0 < ε) (hd : 0 < δ) :
    Resources n (agnQ n d w ε δ) (agnC n d w ε) (agnE d w ε) δ := by
  have ht := (width_range hw).1
  have hu : 64*width w ≤ Agnostic.amt d w ε := le_max_left _ _
  have hb := NeZero.pos (Agnostic.blocks d w)
  obtain ⟨p,q⟩ := budget d w ε
  exact ⟨grow (agnostic_batch he hd hb (by omega) q (grid n ht hu p))
    (by dsimp only [agnE,charge]; omega),grow (candidates n ht hu hb) (by dsimp only [agnE]; omega)⟩

def L (s : ℕ) := Nat.clog 2 (2*s)

theorem size_bits (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    1 ≤ L s ∧ L s ≤ Agnostic.U s ε ∧ bits (1/ε) ≤ Agnostic.U s ε := by
  have h : 2*s/ε ≤ (2:ℝ)^Agnostic.U s ε := bits_le.mp le_rfl
  have p : (1:ℝ) ≤ s := by exact_mod_cast hs
  have a : 2*(s:ℝ) ≤ 2^Agnostic.U s ε :=
    (le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) hu) |>.trans h
  exact ⟨Nat.clog_pos (by decide) (by omega),c2 (by exact_mod_cast a),
    bits_le.mpr ((div_le_div_of_nonneg_right (by linarith) he.le).trans h)⟩

theorem dnf (n : ℕ) (hr : 1 ≤ r) (he : 0 < ε) (hd : 0 < δ) (ep : bits (1/ε) ≤ r) :
    Resources n (agnQ n 0 (r+2) ε δ) (agnC n 0 (r+2) ε) (agnE 0 (r+2) ε) δ ∧
    agnE 0 (r+2) ε * lg r ≤ coeff 0 3 * r * (lg r + bits (1/ε)) := by
  refine ⟨agnostic n 0 (by omega) he hd,?_⟩
  simpa only [zero_add,pow_one,agnE] using agnostic_exponent 0 (by omega : 2 ≤ r+2) hr
    (by omega) (by omega : r+2 ≤ 3*r) ep

theorem agnostic_ac (n d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let r := Agnostic.U s ε
    let w := Agnostic.wide d r
    Resources n (agnQ n d w ε δ) (agnC n d w ε) (agnE d w ε) δ ∧
    agnE d w ε * lg r ≤ coeff d (2048*(d+1)^2) * r^(d+1) * (lg r + bits (1/ε)) := by
  obtain ⟨p,q,z⟩ := size_bits hs he hu
  have hr := p.trans q
  have m := Agnostic.wide_room d (Agnostic.U s ε)
  have w : 2 ≤ Agnostic.wide d (Agnostic.U s ε) := by omega
  exact ⟨agnostic n d w he hd,agnostic_exponent d w hr (by omega)
    (by unfold Agnostic.wide; nlinarith [Nat.mul_le_mul_left ((d+1)^2) hr]) z⟩

open Threshold

theorem margin_room (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1)
    (hb : 1 ≤ b) (t : ℝ) (ht : 2*W ≤ t) (lim : b*t/ε ≤ (2:ℝ)^u) :
    b ≤ 2^u ∧ 1/ε ≤ 2^u ∧ 1 ≤ u := by
  have bp : (1:ℝ) ≤ b := by exact_mod_cast hb
  have v : 2 ≤ (b:ℝ)*t := by nlinarith
  have q : (b:ℝ)*t ≤ 2^u := ((le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (by linarith) hu)).trans lim
  refine ⟨?_,(div_le_div_of_nonneg_right (by linarith) he.le).trans lim,?_⟩
  · exact_mod_cast (by nlinarith : (b:ℝ) ≤ 2^u)
  · by_contra! h
    rw [show u = 0 by omega,pow_zero] at q; linarith

def tradeQ (n m d D : ℕ) (W ε δ : ℝ) :=
  marginBatch ε δ (queries n (blocks m d D) (amt m d D W ε) D)
def tradeE (m d D : ℕ) (W ε : ℝ) :=
  let u := amt m d D W ε
  charge (blocks m d D) u (Description.lengthBound D u)

theorem trade (n m d : ℕ) (hD : 2 ≤ D) (hw : 1 ≤ W) (he : 0 < ε)
    (hu : ε ≤ 1) (hd : 0 < δ) :
    let u := amt m d D W ε
    let b := blocks m d D
    tradeQ n m d D W ε δ ≤ 2^(240*(b*u)+16*dim n+conf δ) ∧
    cap n (Description.lengthBound D u) u ≤ 2^(200*tradeE m d D W ε+16*dim n) := by
  let b := blocks m d D
  let u := amt m d D W ε
  have h : (b:ℝ)*(256*M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp (le_max_right _ _)
  have h1 := NeZero.pos b
  obtain ⟨p,q,z⟩ := margin_room hw he hu h1 _ (by linarith [weight hw m d]) h
  have k : 64*D ≤ u := le_max_left _ _
  exact ⟨margin_batch he hd h1 z q (grid n hD k p),candidates n hD k h1⟩

def fastQ (n b d : ℕ) (W ε δ : ℝ) :=
  marginBatch ε δ ((Threshold.parity n (precision b d W ε)).queries b)

theorem threshold (n d : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ W) (he : 0 < ε)
    (hu : ε ≤ 1) (hd : 0 < δ) :
    fastQ n b d W ε δ ≤ 2^(240*(b*precision b d W ε)+16*dim n+conf δ) ∧
    precision b d W ε ≤ 14+d+bits (2*b*W/ε) := by
  have h : (b:ℝ)*(128*K d*W)/ε ≤ 2^precision b d W ε := by
    rw [← mul_assoc,← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp le_rfl
  obtain ⟨p,q,z⟩ := margin_room hw he hu hb _ (by nlinarith [K_ge d]) h
  refine ⟨margin_batch he hd hb z q (fast_grid n z p),bits_le.mpr ?_⟩
  have a : 2*b*W/ε ≤ (2:ℝ)^bits (2*b*W/ε) := bits_le.mp le_rfl
  rw [pow_add,pow_add,K,pow_succ]
  have k := mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ 2^14*2^d)
  have t := mul_nonneg (by positivity : (0:ℝ) ≤ 2^d*(b:ℝ)) (div_nonneg (by linarith : 0 ≤ W) he.le)
  simp only [div_eq_mul_inv] at k t ⊢
  linarith only [k,t]

end DNF.Cost

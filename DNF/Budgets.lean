import DNF.Protocols

/-! Explicit envelopes for the label inputs, random bits, query coordinates
and finite Boolean computations. None of the polynomial degrees depend on
the circuit depth or on the number of blocks. -/
noncomputable section
namespace DNF.Cost
open Arithmetic
variable {n q R h a : ℕ} {ε δ : ℝ}

theorem bit_size (hr : R ≤ 2^h) (hq : q ≤ R) (hn : n ≤ R) (ha : a ≤ 106) :
    Boolean.size (q+n) (16*R) (R^a) ≤ 2^(512*h+64) := by
  have x := grow (power hr a) (Nat.mul_le_mul_left h ha)
  have y := times (times (by decide : 16 ≤ 2^4) hr) (more x)
  have w : Arithmetic.width (16*R) (R^a) ≤ 2^(107*h+6) :=
    grow (plus y (grow x (by omega))) (by omega)
  have p := times (plus (hq.trans hr) (hn.trans hr)) (times (by decide : 3 ≤ 2^2) (more w))
  have g := times x (times (by decide : 2048 ≤ 2^11) (power (more (more w)) 3))
  exact grow (plus (grow p (by omega : _ ≤ 512*h+63)) (grow g (by omega))) (by omega)

theorem bits_size (hr : R ≤ 2^h) (hn : n ≤ R) :
    Plan.bits n R ≤ 2^(6*h+12) := by
  have u := hn.trans hr
  have w := times hr u
  have four : 4 ≤ 2^(h+2) := grow (by decide : 4 ≤ 2^2) (by omega)
  have p := times hr (times (plus (grow hr (by omega : h ≤ h+2)) four) u)
  have g := plus (grow w (by omega : _ ≤ 4*h+4))
    (grow (plus (times hr p) (grow (times hr (times u hr)) (by omega))) (by omega))
  have z : 1+R+4*R+n ≤ 2^(h+4) := by
    have : 1 ≤ 2^h := Nat.two_pow_pos _
    rw [pow_add]; omega
  have b := plus (grow hr (by omega : _ ≤ 5*h+6))
    (grow (plus (times hr g) (grow z (by omega))) (by omega))
  exact grow (plus (times hr b) (grow w (by omega))) (by omega)

def allowance (n E : ℕ) (δ : ℝ) :=
  2^(122880*E+64) * ((8*(n+2))^16 * (2*(Params.bits (1/δ)+2)))^512

private theorem distribute {s t u v : ℕ} (e : 2^s ≤ 2^t * u) (m : ℕ) :
    2^(m*s+v) ≤ 2^(t*m+v) * u^m := by
  rw [mul_comm m,pow_add,pow_mul,pow_add,pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e m)).trans_eq
    (by rw [mul_pow,mul_right_comm])

set_option exponentiation.threshold 512 in
theorem envelope (n E : ℕ) (δ : ℝ) :
    2^(512*(240*E+16*dim n+conf δ)+64) ≤ allowance n E δ := by
  have p := polynomial n (240*E) δ
  rw [mul_assoc (2^(240*E))] at p
  rw [allowance,show 122880*E = 240*E*512 by omega]
  exact distribute p 512

theorem protocol_size (n E : ℕ) (δ : ℝ) (hq : q ≤ bound n E δ) :
    let R := bound n E δ
    q*n ≤ allowance n E δ ∧ Plan.bits n R ≤ allowance n E δ ∧
    Boolean.size (q+n) (16*R) (R^106) ≤ allowance n E δ := by
  have hn := (room n E δ).1
  have r : bound n E δ ≤ 2^(240*E+16*dim n+conf δ) := le_rfl
  have t := envelope n E δ
  exact ⟨(grow (times (hq.trans r) (hn.trans r)) (by omega)).trans t,
    (grow (bits_size r hn) (by omega)).trans t,(bit_size r hq hn le_rfl).trans t⟩

def parityFactor (r d : ℕ) (ε δ : ℝ) :=
  2*(r+2) * (2*(⌈1/ε⌉₊+1)) * d * (2*(Params.bits (1/δ)+2)) * 1024

theorem parity_factor (r : ℕ) (h : 2^a ≤ n) (ε δ : ℝ) :
    2^(lg r + Params.bits (1/ε) + a + conf δ + 10) ≤ parityFactor r n ε δ := by
  simp only [pow_add,parityFactor]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (back (r+1)) (back _)) h) (back _)) le_rfl

theorem parity_size (n r : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    let q := Parity.batchSize n r ε δ
    let R := Parity.base n r ε δ
    let w := 2^64 * (parityFactor r (8*(n+2)) ε δ)^30720
    q ≤ (parityFactor r (2*(dim n+1)) ε δ)^50 ∧ q*(2*n) ≤ w ∧
      Boolean.size (q+n) (16*R) (R^70) ≤ w := by
  let u := lg r + Params.bits (1/ε) + dim n + conf δ + 10
  have le : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have m := Parity.query_bound n r he hd
  have q : Parity.batchSize n r ε δ ≤ 2^(60*u) := grow m (by unfold u; omega)
  have z : Parity.base n r ε δ ≤ 2^(60*u) := le_rfl
  have hn := (Parity.budget n r he hd).dimension
  have w : 2^(512*(60*u)+64) ≤ 2^64 * (parityFactor r (8*(n+2)) ε δ)^30720 := by
    have f := distribute (t := 0) (v := 64) (s := u)
      (u := parityFactor r (8*(n+2)) ε δ)
      (by rw [pow_zero,one_mul]; exact parity_factor r (expand n) ε δ) 30720
    rw [zero_mul,zero_add,show 30720*u = 512*(60*u) by omega] at f
    exact f
  have bound := Nat.pow_le_pow_left (parity_factor r (back (dim n)) ε δ) 50
  rw [← pow_mul,mul_comm _ 50] at bound
  exact ⟨m.trans bound,(grow (times q (times (by decide : 2 ≤ 2^1) (hn.trans z)))
    (by omega)).trans w,(bit_size z q hn (by decide)).trans w⟩

end DNF.Cost

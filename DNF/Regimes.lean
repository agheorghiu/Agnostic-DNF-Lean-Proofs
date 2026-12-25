import DNF.Minimum

/-! The parameter regimes in the introduction. The inequalities are
finite, with the factors of log log cleared. All constants are displayed. -/
noncomputable section
namespace DNF.Cost
open Params Agnostic
variable {n x y e s c a z : ℕ} {ε : ℝ}

theorem compare_logs (hx : 1 ≤ x) (h : x ≤ c*y) : x*lg y ≤ (c+1)*y*lg x := by
  have q : y+1 ≤ 2^(lg x+y/x) :=
    (Nat.lt_mul_div_succ y hx).trans_le (times (lg_bound x) Nat.lt_two_pow_self)
  calc
    _ ≤ x*(lg x+y/x) := Nat.mul_le_mul_left _ (c2 q)
    _ ≤ c*y*lg x + y := by
      rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_div_le _ _)
    _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_right y (lg_pos hx)]

theorem enlarge (d : ℕ) (hx : 1 ≤ x) (h : x ≤ c*y) (b : e*lg x ≤ a*x^(d+1)) :
    e*lg y ≤ a*c^d*(c+1)*y^(d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (lg_pos hx)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [pow_succ,pow_succ,mul_assoc a,mul_assoc a, mul_assoc (x^d)]
  have z := Nat.mul_le_mul (Nat.pow_le_pow_left h d) (compare_logs hx h)
  rw [mul_pow] at z
  nlinarith only [Nat.mul_le_mul_left a z]

theorem absorb_root (hx : 1 ≤ x) (ha : 1 ≤ a) (h : z^8 ≤ a*x) :
    z*lg x*lg x ≤ 32*a*x := by
  let j := Nat.log 2 x
  have l : lg x ≤ 2^(j/4+2) := by
    have b : lg x ≤ j+1 := (log_compare x).1
    have := Nat.lt_two_pow_self (n := j/4)
    rw [pow_add]; omega
  have v : z ≤ a*2^(j/4+1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp
    rw [mul_pow,← pow_mul]
    have u : x ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    exact h.trans (Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right ha (by decide : 1 ≤ 8))
      (grow u (by omega)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul v l) l).trans ?_
  rw [mul_assoc a,mul_assoc a,← pow_add,← pow_add]
  have b : 2^(j/4+1+(j/4+2)+(j/4+2)) ≤ 2^(5+j) := pow2 (by omega)
  rw [pow_add 2 5] at b
  exact (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2
    (by omega : x ≠ 0))))).trans_eq (by ring)

def constant (d : ℕ) :=
  2*B d*T d + 32*((2^72)^8*A d)*T d*(80*(T d+2))

theorem simplified (d : ℕ) (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    let p := Realizable.costs s d ε
    min p.1 p.2 * lg (U s ε) ≤ constant d*(U s ε)^(d+2) := by
  let u := U s ε
  let l := L s
  let p := Realizable.costs s d ε
  obtain ⟨hl,le,_⟩ := size_bits hs he hu
  have h : 1 ≤ u := hl.trans le
  have q : l*lg u ≤ 2*u*lg l := compare_logs (c := 1) hl (by simpa using le)
  obtain ⟨_,z,hz,b⟩ := minimum d hs he hu
  let K := (2^72)^8*A d
  have g : z*lg u*lg u ≤ 32*K*u :=
    absorb_root h (show 1 ≤ K by unfold K A; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      (hz.trans (Nat.mul_le_mul_left _ le))
  have f : l^(d+1)*lg u ≤ u^d*(2*u*lg l) := by
    rw [pow_succ,mul_assoc]; exact Nat.mul_le_mul (Nat.pow_le_pow_left le d) q
  have v : u^2 ≤ u^(d+2) := Nat.pow_le_pow_right h (by omega)
  change min p.1 p.2 * lg u ≤ _ * u^(d+2)
  apply Nat.le_of_mul_le_mul_right _ (lg_pos hl)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right (lg u) b).trans ?_
  change (B d*l^(d+1)*(T d*u) + z*(T d*u)*(80*(T d+2)*lg u)*lg l)*lg u ≤ _
  rw [constant,add_mul,add_mul,add_mul]
  apply Nat.add_le_add
  · rw [pow_add u d]
    nlinarith only [Nat.mul_le_mul_left (B d*(T d*u)) f]
  · change _ ≤ 32*K*T d*(80*(T d+2))*u^(d+2)*lg l
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v))
    nlinarith only [Nat.mul_le_mul_left ((T d*u)*(80*(T d+2))*lg l) g]

theorem poly_input (hn : 1 ≤ n) (hs : s ≤ (n+1)^c) (he : 0 < ε) (hp : 1/ε ≤ ((n:ℝ)+1)^c) :
    U s ε ≤ (2*c+1)*lg n := by
  have z : n+1 ≤ 2^lg n := top _
  have w := power z c
  have x : 1/ε ≤ (2:ℝ)^(lg n*c) := hp.trans (by exact_mod_cast w)
  have y : (s:ℝ) ≤ 2^(lg n*c) := by exact_mod_cast hs.trans w
  apply bits_le.mpr
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1+lg n*c+lg n*c ≤ (2*c+1)*lg n by nlinarith [lg_pos hn]))
  rw [pow_add,pow_add,pow_one,← mul_one_div]
  gcongr

theorem polynomial_size (d : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (sz : s ≤ (n+1)^c)
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 1/ε ≤ ((n:ℝ)+1)^c) :
    let p := Realizable.costs s d ε
    min p.1 p.2 * lg (lg n) ≤ constant d*(2*c+1)^(d+1)*(2*c+2)*(lg n)^(d+2) := by
  obtain ⟨a,b,_⟩ := size_bits hs he hu
  exact enlarge (d+1) (a.trans b) (poly_input hn sz he hp) (simplified d hs he hu)

theorem dnf_exponent (hs : 1 ≤ s) (he : 0 < ε) (hu : ε ≤ 1) :
    agnE 0 (U s ε+2) ε * lg (U s ε) ≤ coeff 0 3*U s ε*(lg (U s ε)+bits (1/ε)) := by
  obtain ⟨a,b,h⟩ := size_bits hs he hu
  exact (dnf 0 (a.trans b) he (by norm_num : (0:ℝ)<1) h).2

theorem inverse_polynomial (hn : 1 ≤ n) (hs : 1 ≤ s) (sz : s ≤ (n+1)^c)
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 1/ε ≤ ((n:ℝ)+1)^c) :
    agnE 0 (U s ε+2) ε * lg (lg n) ≤ 2*coeff 0 3*(2*c+1)*(2*c+2)*(lg n)^2 := by
  obtain ⟨a,b,t⟩ := size_bits hs he hu
  suffices z : agnE 0 (U s ε+2) ε * lg (U s ε) ≤ 2*coeff 0 3*(U s ε)^(1+1) by
    simpa only [pow_one] using enlarge 1 (a.trans b) (poly_input hn sz he hp) z
  refine (dnf_exponent hs he hu).trans ?_
  exact (Nat.mul_le_mul_left (coeff 0 3*U s ε)
    (Nat.add_le_add (lg_le (U s ε)) t)).trans_eq (by ring)

theorem inverse_polylog (hn : 1 ≤ n) (hs : 1 ≤ s) (sz : s ≤ (n+1)^c)
    (he : 0 < ε) (hu : ε ≤ 1) (hp : 1/ε ≤ (lg n:ℝ)^c) :
    agnE 0 (U s ε+2) ε ≤ coeff 0 3*(2*c+1+c*(2*c+2))*lg n := by
  obtain ⟨a,b,_⟩ := size_bits hs he hu
  have h := a.trans b
  have p : 1/ε ≤ ((n:ℝ)+1)^c :=
    hp.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (lg_le n).trans (Nat.le_succ _)) _)
  have q := poly_input hn sz he p
  have v : bits (1/ε) ≤ c*lg (lg n) := bits_le.mpr (hp.trans (by
    rw [mul_comm]; exact_mod_cast power (lg_bound (lg n)) c))
  have z := compare_logs h q
  apply Nat.le_of_mul_le_mul_right _ (lg_pos h)
  refine (dnf_exponent hs he hu).trans ?_
  nlinarith only [Nat.mul_le_mul_left (coeff 0 3*U s ε) v,
    Nat.mul_le_mul_left (coeff 0 3*c) z,Nat.mul_le_mul_left (coeff 0 3*lg (U s ε)) q]

end DNF.Cost

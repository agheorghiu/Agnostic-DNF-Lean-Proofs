import DNF.UniformRequest

/-! Compare the exponent used by the uniform machine with the paper
parameters, measured at the requested real tolerances. All inequalities
are finite. Rounding increases U by at most one bit and either local
accuracy by at most two bits. -/
noncomputable section
namespace DNF.Uniform.Request
open Cost Params
variable {p : Request} {f : Family}

def directions (p : Request) := Threshold.blocks p.m p.d p.D
def level (p : Request) := Threshold.amt p.m p.d p.D p.W p.ε + 2
def sparseLevel (p : Request) := Sparse.accuracy p.m p.d p.D p.W p.ε + 2
def blocks (p : Request) := Threshold.beta p.m (p.d+1)

def Growth (p : Request) (f : Family) (E : ℕ) : Prop :=
  let u := Agnostic.U p.s p.ε
  let a := bits (1/p.ε)
  let d := p.d
  let l := L p.s
  match f with
  | .dnf => E * lg u ≤ coeff 0 3 * (u+1) * (lg (u+1)+a)
  | .width => E * lg (p.s+a) ≤ coeff 0 3 * (p.s+a) * (lg (p.s+a)+a)
  | .ac => E * lg u ≤ coeff d (2048*(d+1)^2) * (u+1)^(d+1) * (lg (u+1)+a)
  | .main =>
    E ≤ G d*l^(d+1)*(T d*(u+1)) ∧
    ∃ z : ℕ, z^8 ≤ (2^72)^8 * A d*l ∧
      E*lg l ≤ B d*l^(d+1)*(T d*(u+1)) + z*(T d*(u+1))*(80*(T d+2)*lg (u+1))*lg l
  | .trade => E ≤ charge p.directions p.level (Description.lengthBound p.D p.level)
  | .sparse => E ≤ charge p.directions p.sparseLevel (Sparse.limit p.D p.sparseLevel)
  | .threshold =>
    l^(d+1) ≤ p.blocks ∧ p.blocks ≤ G d*l^(d+1) ∧
      E ≤ 2*p.blocks*(bits (2*p.blocks*p.W/p.ε)+2)
  | .parity => E = 0

private theorem logs_mono {a b : ℕ} (e : a ≤ b) : lg a ≤ lg b :=
  Nat.clog_mono_right _ (Nat.succ_le_succ e)

private theorem ag_bound {u v E c a j : ℕ} (lo : u ≤ v) (hi : v ≤ u+1)
    (g : E * lg v ≤ c * v^j * (lg v+a)) :
    E * lg u ≤ c * (u+1)^j * (lg (u+1)+a) :=
  (Nat.mul_le_mul_left _ (logs_mono lo)).trans (g.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)) (Nat.add_le_add_right (logs_mono hi) _)))

private theorem longer {b u v k l : ℕ} (e : u ≤ v) (t : k ≤ l) :
    charge b u k ≤ charge b v l :=
  Nat.add_le_add (Nat.mul_le_mul_left _ e)
    (Nat.mul_le_mul t (Nat.clog_mono_right _ (Nat.mul_le_mul_left _ t)))

theorem Valid.sparseAccuracy (h : Valid f p) :
    Sparse.accuracy p.m p.d p.D p.encode.W p.encode.ε ≤ p.sparseLevel := by
  have a := h.accuracy
  unfold sparseLevel Sparse.accuracy
  omega

theorem Valid.growth (h : Valid f p) : p.Growth f (p.encode.exponent f) := by
  have e : 0 < (lower p.ε:ℝ) := h.public.pos
  have a : (lower p.ε:ℝ) ≤ 1 := (lowering h.pos h.unit).2.1.trans h.unit
  have w : 1 ≤ (upper p.W:ℝ) := h.public.weight
  have c : 0 < (lower p.δ:ℝ) := h.public.conf
  obtain ⟨lo,hi⟩ := h.logs
  cases f with
  | dnf =>
    have g := (Certified.dnf p.n h.size e a c).2
    rw [lower_bits] at g
    simp only [Growth,Public.exponent,Public.u,encode,Schedule.U_eq]
    simpa only [pow_one] using ag_bound (j := 1) lo hi (by simpa only [pow_one] using g :
      agnE 0 (Agnostic.U p.s (lower p.ε)+2) (lower p.ε) * lg (Agnostic.U p.s (lower p.ε)) ≤
        coeff 0 3 * Agnostic.U p.s (lower p.ε)^1 * (lg (Agnostic.U p.s (lower p.ε))+bits (1/p.ε)))
  | width =>
    have g := (Certified.width p.n h.size e a c).2
    simp only [Growth,Public.exponent,Public.width,encode,Schedule.bits_eq,Rat.cast_div,
      Rat.cast_one,lower_bits] at g ⊢
    exact g
  | ac =>
    have g := (Certified.agnostic_ac p.n p.d h.size e a c).2
    rw [lower_bits] at g
    simp only [Growth,Public.exponent,Public.wide,Public.u,encode,Schedule.U_eq]
    exact ag_bound lo hi g
  | main =>
    obtain ⟨t,z,u,v⟩ := minimum p.d h.size e a
    have y := Nat.mul_le_mul_left (T p.d) hi
    refine ⟨t.trans (Nat.mul_le_mul_left _ y),z,u,v.trans ?_⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left _ y) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ y) (Nat.mul_le_mul_left _ (logs_mono hi))))
  | trade => exact longer h.accuracy (Nat.mul_le_mul_left _ h.accuracy)
  | sparse => exact longer h.sparseAccuracy (Nat.mul_le_mul_left _ h.sparseAccuracy)
  | threshold =>
    obtain ⟨u,v,_,q⟩ := threshold_scale p.d h.size w e a
    exact ⟨u,v,q.trans (Nat.mul_le_mul_left _ (roundedMargin h.pos h.unit h.weight
      (by positivity : (0:ℝ) ≤ 2*p.blocks)))⟩
  | parity => rfl

end DNF.Uniform.Request

import DNF.SparseWidth
import DNF.Certified

/-! The optional explicit-clause learner, with the same query and
device accounting as the main threshold construction. -/
noncomputable section
namespace DNF.Sparse
open Restriction Circuit Switch Cost
variable {n s m d D : ℕ} {ε δ W : ℝ}

def accuracy (m d D : ℕ) (W ε : ℝ) := max (1024*D^2) (Threshold.amt m d D W ε)
def run (n m d D : ℕ) (W ε : ℝ) :=
  let u := accuracy m d D W ε
  Reduction.program n (Threshold.blocks m d D) u (limit D u)

theorem trade (n s d : ℕ) (lo : 2 ≤ D) (hi : D ≤ residualDepth (positions s (d+2)))
    (hw : 1 ≤ W) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let m := positions s (d+2)
    let b := Threshold.blocks m d D
    let u := accuracy m d D W ε
    let k := limit D u
    let q := marginBatch ε δ ((Reduction.machine n k u).queries b)
    Certified.RealizableGuarantee (fun Y => Nonempty (MarginCircuit Y s (d+2) W))
      q (Cost.charge b u k) ε δ (fun Y => Threshold.train (run n m d D W ε) Y ε δ) ∧
    q ≤ Arithmetic.bound n (b*u) δ := by
  let m := positions s (d+2)
  let b := Threshold.blocks m d D
  let u := accuracy m d D W ε
  let k := limit D u
  have hs : 1024*D^2 ≤ u := le_max_left _ _
  have ht : Threshold.amt m d D W ε ≤ u := le_max_right _ _
  have limit1 : 256*b*Threshold.M m d W/ε ≤ 2^u :=
    Params.bits_le.mp ((le_max_right _ _).trans ht)
  have limit2 : (b:ℝ)*(256*Threshold.M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact limit1
  obtain ⟨bp,ep,up⟩ := margin_room hw he hu (NeZero.pos b) _
    (by linarith [Threshold.weight hw m d]) limit2
  obtain ⟨hk,hl⟩ := lengths (by omega : 1 ≤ D) hs
  have q := margin_batch he hd (NeZero.pos b) up ep (grid_for n hk hl up bp)
  have a : marginBatch ε δ ((Reduction.machine n k u).queries b) ≤
      Arithmetic.bound n (Cost.charge b u k) δ := grow q (by unfold Cost.charge; omega)
  have dev := Dynamic.localGridFor n δ hk hl up bp (RandomBits.trade m d D)
  refine ⟨⟨devices (Dynamic.marginDevice dev a) a,?_⟩,q⟩
  rintro Y ⟨H⟩
  have p := H.convert
  have room : 64*D ≤ u := (le_max_left _ _).trans ht
  refine Threshold.succeeds p _ he hd ?_
  have cor := reconstruction (Params.setup (Threshold.beta m d) lo hi room) hs
    (Threshold.before (space _ _).1 p) (by linarith : 0 ≤ W) p.bounded (Threshold.label Y)
  refine cor.trans ((Reduction.realizable_error b up hw (Threshold.weight hw m d)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_le_iff₀ he).mp limit1,show 0 ≤ ε*2^u by positivity]

/-- For the top gate of a depth `d+3` circuit, the extra lower bound
on accuracy still permits `u = O_d(U)` and `k = O(L^(1/8) u)`. -/
theorem parameters (d : ℕ) (hs : 1 ≤ s) (hl : 2 ≤ L s) (he : 0 < ε) (hu : ε ≤ 1) :
    let m := positions s (d+2)
    let D := width (L s)
    let u := accuracy m d D (2*s+3) ε
    2 ≤ D ∧ D ≤ residualDepth m ∧ u ≤ T d * Agnostic.U s ε ∧
      limit D u ^ 8 ≤ (2^72)^8 * L s * u^8 := by
  let m := positions s (d+2)
  let D := width (L s)
  let r := Agnostic.U s ε
  obtain ⟨lo,a,_⟩ := width_bounds hl
  obtain ⟨l,e,_⟩ := size_bits hs he hu
  obtain ⟨b,c⟩ := residual hs d
  have top : D ≤ residualDepth m := a.trans ((lg_le _).trans b)
  have pre := (precision_for hs he (l.trans e) (c.trans (Nat.mul_le_mul_left _ e))
    (by omega : 1 ≤ D) (by omega : D ≤ 2+residualDepth m)).1
  have logs : lg (L s) * lg (L s) ≤ 32*L s := by
    simpa using absorb_root (z := 1) l (by decide : 1 ≤ 1) (by simpa using l)
  have u : 1024*D^2 ≤ T d*r := by
    have a' : D^2 ≤ 32*r := (Nat.pow_le_pow_left a 2).trans
      (by rw [sq]; exact logs.trans (Nat.mul_le_mul_left _ e))
    have ge : 1024*32 ≤ T d :=
      (by decide : 1024*32 ≤ 512*12^2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ d) _))
    exact (Nat.mul_le_mul_left _ a').trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ge)
  refine ⟨lo,top,max_le u pre,?_⟩
  change (factor D * accuracy m d D (2*s+3) ε)^8 ≤ _
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (eighth_power hl)

end DNF.Sparse

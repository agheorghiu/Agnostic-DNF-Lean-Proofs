import DNF.LowerBound
import DNF.Sampling

/-! Translation of characters, including the empty heavy-coefficient list
consequence in Appendix B. -/
noncomputable section
open Finset
namespace DNF.Walsh
variable {X Y I : Type} [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

theorem square (W : Walsh X) (s x : X) : W.χ s x ^ 2 = 1 := by
  rw [← sq_abs, W.unit]; norm_num

theorem sign (W : Walsh X) (s : X) : Sign (W.χ s) := by
  intro x
  have h := W.square s x
  rw [sq_eq_one_iff] at h
  exact h

theorem energy_le (W : Walsh X) {f : X → ℝ} (hf : Bounded f) : ∑ s, W.hat f s ^ 2 ≤ 1 := by
  rw [W.energy]
  apply Law.le
  intro x
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hf x)

def heavy (W : Walsh X) (f : X → ℝ) (θ : ℝ) := univ.filter (fun s => θ ≤ |W.hat f s|)

theorem heavy_bound (W : Walsh X) {f : X → ℝ} (hf : Bounded f) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((W.heavy f θ).card : ℝ)*θ^2 ≤ 1 := by
  calc
    _ = ∑ _s ∈ W.heavy f θ, θ^2 := by simp
    _ ≤ ∑ s ∈ W.heavy f θ, W.hat f s ^ 2 := sum_le_sum fun s hs => by
      rw [← sq_abs (W.hat f s)]
      exact pow_le_pow_left₀ hθ (mem_filter.mp hs).2 _
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans (W.energy_le hf)

structure Shift (W : Walsh X) where
  add : X → X → X
  swap : ∀ x y, add x y = add y x
  cancel : ∀ x y, add (add x y) y = x
  mul : ∀ s x y, W.χ s (add x y) = W.χ s x * W.χ s y

namespace Shift
variable {W : Walsh X} (S : Shift W)

def bitShift : Shift bit where
  add := Bool.xor
  swap := Bool.xor_comm
  cancel x y := by simp [Bool.xor_assoc]
  mul s x y := by cases s <;> cases x <;> cases y <;> norm_num [bit]

def power (I : Type) [Fintype I] [DecidableEq I] : Shift (W.power I) where
  add x y i := S.add (x i) (y i)
  swap x y := funext fun i => S.swap _ _
  cancel x y := funext fun i => S.cancel _ _
  mul s x y := by simp [Walsh.power, S.mul, prod_mul_distrib]

def pair {V : Walsh Y} (T : Shift V) : Shift (W.pair V) where
  add x y := (S.add x.1 y.1,T.add x.2 y.2)
  swap x y := by rw [S.swap x.1, T.swap x.2]
  cancel x y := by simp [S.cancel,T.cancel]
  mul s x y := by simp [Walsh.pair, S.mul, T.mul]; ring

def cubeShift (n : ℕ) : Shift (cube n) := bitShift.power (Fin n)

def translate (z : X) : X ≃ X :=
  ⟨fun x => S.add x z, fun x => S.add x z, fun x => S.cancel x z, fun x => S.cancel x z⟩

theorem uniform_add (z : X) (f : X → ℝ) :
    (uniform X).avg (fun x => f (S.add x z)) = (uniform X).avg f :=
  uniform_equiv (S.translate z) f

theorem hat_add (f : X → ℝ) (s z : X) :
    W.hat (fun x => f (S.add x z)) s = W.hat f s * W.χ s z := by
  unfold hat corr
  rw [← S.uniform_add z, ← Law.mul]
  exact Law.congr _ fun x => by dsimp; rw [S.cancel, S.mul, mul_assoc]

theorem corr_add (f g : X → ℝ) (z : X) :
    corr (fun x => f (S.add x z)) (fun x => g (S.add x z)) = corr f g :=
  S.uniform_add z (fun x => f x * g x)

theorem corr_square (f g : X → ℝ) :
    (uniform X).avg (fun z => corr f (fun x => g (S.add x z)) ^ 2) =
      ∑ s, W.hat f s ^ 2 * W.hat g s ^ 2 := by
  let k := fun s => W.hat f s * W.hat g s
  let h := fun z => corr f (fun x => g (S.add x z))
  have eq (z) : h z = ∑ s, k s * W.χ s z := by
    simp only [h, W.parseval f, S.hat_add, k, mul_assoc]
  have hk (s) : W.hat h s = k s := by
    calc
      _ = ∑ t, k t * corr (W.χ t) (W.χ s) := by
        simp only [hat, corr, eq, sum_mul, mul_assoc, Law.sum, Law.scale]
      _ = _ := by simp [W.orth]
  rw [← W.energy h]
  simp only [hk,k,mul_pow]

/-- If the label spectrum is hidden, a randomized hypothesis independent
of the shift has small average success probability. -/
theorem hidden {f c : X → ℝ} {τ ε : ℝ} (hε : 0 < ε)
    (low : ∀ s, |W.hat f s| ≤ τ) (good : 4*ε ≤ corr c f) (μ : Law (Hyp X)) :
    (uniform X).avg (fun z => μ.prob (fun h =>
      risk (fun x => f (S.add x z)) h.val ≤
        risk (fun x => f (S.add x z)) (fun x => c (S.add x z)) + ε)) ≤ τ^2/(4*ε^2) := by
  unfold Law.prob
  rw [uniform_comm]
  apply Law.le
  intro h
  let g := fun z => corr h.val (fun x => f (S.add x z))
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (uniform X).avg (fun z => g z ^ 2) := by
      rw [← Law.scale]
      apply Law.mono
      intro z
      split
      · rename_i hz
        rw [risk, risk, S.corr_add, corr_comm f, corr_comm _ h.val] at hz
        have h1 : 2*ε ≤ g z := by unfold g; linarith
        nlinarith
      · rw [mul_zero]; exact sq_nonneg _
    _ = _ := S.corr_square h.val f
    _ ≤ ∑ s, W.hat h.val s ^ 2 * τ^2 := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← sq_abs (W.hat f s)]
      exact pow_le_pow_left₀ (abs_nonneg _) (low s) 2
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (W.energy_le h.property.bounded)

end Shift
end DNF.Walsh

namespace DNF.Tribes
def shift (t m w r : ℕ) : Walsh.Shift (basis t m w r) :=
  (((Walsh.Shift.cubeShift w).power (Fin m)).power (Fin t)).pair (Walsh.Shift.cubeShift r)

theorem concentration_lower (a : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ t m w r : ℕ, t*m*w+r = n ∧ t*m ≤ n ∧ 1 ≤ w ∧
    ∀ S : Finset (Input t m w r),
      (∑ s ∈ Sᶜ, (basis t m w r).hat comparator s ^ 2) ≤ (2*ε)^2 →
      (n:ℝ)^(Real.logb 2 (1/ε) / 64) ≤ S.card := by
  obtain ⟨N,h⟩ := global_fourier a
  refine ⟨N+1,fun n hn ε he hu => ?_⟩
  obtain ⟨t,m,w,r,dim,size,hw,b⟩ := h n (by omega) ε he hu
  refine ⟨t,m,w,r,dim,size,hw,fun S tail => ?_⟩
  have h0 := le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) he
  obtain ⟨g,hg,err⟩ := (basis t m w r).project _ S (by positivity : 0 ≤ 2*ε) tail
  exact (b g (.inl err)).2.trans (Nat.cast_le.mpr (Finset.card_le_card hg))

end DNF.Tribes

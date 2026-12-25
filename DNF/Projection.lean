import DNF.Matching
import DNF.Descriptions

/-! Fourier calculations for the short-description search. All frequency
indices use the ambient coordinates, even on a restricted cube. -/
noncomputable section
open Finset
namespace DNF.Local
open Restriction Description Bucket Walsh
variable {n : ℕ}

def maskBit (I : Names n) (x z : Word n) : Word n :=
  fun i => if i ∈ I then x i else z i

def freq (I : Names n) : Word n := fun i => decide (i ∈ I)

@[simp] theorem support_freq (I : Names n) : support (freq I) = I := by
  ext i; simp [support,freq]

@[simp] theorem freq_support (s : Word n) : freq (support s) = s := by
  funext i; simp [support,freq]

def swap (I : Names n) (p : Word n × Word n) :=
  (maskBit I p.1 p.2,maskBit I p.2 p.1)

theorem twice (I : Names n) : Function.Involutive (swap I) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ I <;> simp [swap,maskBit,h]

theorem uniform_mask (I : Names n) (f : Word n → ℝ) :
    (uniform _).avg (fun z => (uniform _).avg (fun x => f (maskBit I x z))) =
      (uniform _).avg f := by
  have h := uniform_equiv ((twice I).toPerm _) (fun z => f z.1)
  rw [uniform_prod,uniform_prod] at h
  rw [uniform_comm]
  exact h.trans (by simp [Law.const])

theorem split_chi (I : Names n) (s x z : Word n) :
    χ s (maskBit I x z) = χ (freq (support s ∩ I)) x * χ (freq (support s \ I)) z := by
  change (∏ i, Walsh.bit.χ (s i) (maskBit I x z i)) =
    (∏ i, Walsh.bit.χ (freq (support s ∩ I) i) (x i)) *
      ∏ i, Walsh.bit.χ (freq (support s \ I) i) (z i)
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ I <;> cases e : s i <;> simp [freq,support,maskBit,h,e,Walsh.bit]

def slice (I : Names n) (z : Word n) (f : Word n → ℝ) (x : Word n) :=
  f (maskBit I x z)

def band (I A : Names n) := univ.filter fun s : Word n => support s ∩ I = A

theorem slice_hat (I A : Names n) (z : Word n) (f : Word n → ℝ) :
    (cube n).hat (slice I z f) (freq A) =
      ∑ s ∈ band I A, (cube n).hat f s * χ (freq (support s \ I)) z := by
  have e (x) : slice I z f x = ∑ s, (cube n).hat f s *
      χ (freq (support s \ I)) z * χ (freq (support s ∩ I)) x := by
    unfold slice; rw [← (cube n).inverse f]
    exact sum_congr rfl fun s _ => by
      change _ * Bucket.χ s (maskBit I x z) = _
      rw [split_chi]; ring
  have o (s : Word n) :
      corr (χ (freq (support s ∩ I))) (χ (freq A)) =
        if support s ∩ I = A then 1 else 0 := by
    rw [Walsh.orth]
    have inj : Function.Injective (freq (n := n)) := Function.LeftInverse.injective support_freq
    simp only [inj.eq_iff]
  change (uniform _).avg (fun x => slice I z f x * χ (freq A) x) = _
  simp only [e,sum_mul,mul_assoc,Law.sum,Law.scale,band,sum_filter]
  apply sum_congr rfl
  intro s _
  unfold corr at o
  rw [o]
  split <;> simp

theorem slice_square (I A : Names n) (f : Word n → ℝ) :
    (uniform _).avg (fun z => ((cube n).hat (slice I z f) (freq A))^2) =
      ∑ s ∈ band I A, ((cube n).hat f s)^2 := by
  simp only [slice_hat,sq,sum_mul,mul_sum,Law.sum]
  apply sum_congr rfl
  intro s hs
  have e (a b : ℝ) (u v : Word n) : (uniform _).avg (fun z =>
      a*χ u z*(b*χ v z)) = a*b*(if u = v then 1 else 0) := by
    rw [← (cube n).orth u v,corr,← Law.scale]
    exact Law.congr _ fun z => by change a*χ u z*(b*χ v z) = a*b*(χ u z*χ v z); ring
  simp_rw [e]
  rw [sum_eq_single_of_mem s hs]
  · simp
  · intro t ht h
    rw [if_neg, mul_zero]
    intro eq
    have k := congrArg support eq
    simp only [support_freq] at k
    have h' := (mem_filter.mp ht).2.trans (mem_filter.mp hs).2.symm
    apply h
    have u : support t = support s := by
      ext i
      by_cases h : i ∈ I
      · simpa [h] using (Finset.ext_iff.mp h' i)
      · simpa [h] using (Finset.ext_iff.mp k i)
    simpa using congrArg freq u

def Depends (q : Word n → ℝ) (T : Names n) :=
  ∀ x y, (∀ i ∈ T, x i = y i) → q x = q y

theorem outside {T : Names n} {q : Word n → ℝ} (hq : Depends q T) {s : Word n}
    (hs : ¬support s ⊆ T) : (cube n).hat q s = 0 := by
  let z : Word n := fun _ => false
  have h : slice T z q = q := funext fun x => hq _ _ fun i hi => by simp [maskBit,hi]
  have k : band T (support s) = ∅ := by
    ext u
    simp [band]
    exact fun e => hs (by rw [← e]; exact inter_subset_right)
  simpa [h,k] using slice_hat T (support s) z q

def remainder (I : Names n) (s : Word n) := support s \ I

def test (I A : Names n) (z : Word n) (q : Word n → ℝ) (x : Word n) :=
  χ (freq A) x * slice I z q x

theorem part_corr (I A : Names n) (f q : Word n → ℝ) :
    ∑ s ∈ univ.filter (fun s => remainder I s = A), (cube n).hat f s * (cube n).hat q s =
      (uniform _).avg (fun z => χ (freq A) z * corr f (test I A z q)) := by
  have e (x z : Word n) : q (maskBit I x z) =
      ∑ s, (cube n).hat q s * χ (freq (support s ∩ I)) x * χ (freq (remainder I s)) z := by
    rw [← (cube n).inverse q]
    exact sum_congr rfl fun s _ => by
      change _ * Bucket.χ s (maskBit I x z) = _
      rw [split_chi,mul_assoc]; rfl
  have eq (x) : (uniform _).avg (fun z => χ (freq A) z * q (maskBit I x z)) =
      ∑ s ∈ univ.filter (fun s => remainder I s = A),
        (cube n).hat q s * χ (freq (support s ∩ I)) x := by
    simp only [e,mul_sum,Law.sum,sum_filter]
    apply sum_congr rfl
    intro s _
    simp_rw [mul_left_comm (χ (freq A) _) ((cube n).hat q s * _),Law.scale]
    change _ * corr (χ (freq A)) (χ (freq (remainder I s))) = _
    have inj : Function.Injective (freq (n := n)) := Function.LeftInverse.injective support_freq
    simp only [Walsh.orth, inj.eq_iff, eq_comm (a := A)]
    split <;> simp
  unfold corr test slice
  simp only [← Law.scale]
  rw [uniform_comm]
  conv_rhs =>
    arg 2; ext x; arg 2; ext z
    rw [← mul_assoc (f x),mul_left_comm]
  simp_rw [Law.scale (uniform (Word n)) (f _ * Bucket.χ _ _),eq,mul_sum,Law.sum]
  apply sum_congr rfl
  intro s hs
  rw [hat,corr,← Law.mul]
  apply Law.congr
  intro x
  have t := split_chi I s x x
  rw [show maskBit I x x = x by ext; simp [maskBit],show support s \ I = A from
    (mem_filter.mp hs).2] at t
  change f x * χ s x * _ = _
  rw [t]; ring

end DNF.Local

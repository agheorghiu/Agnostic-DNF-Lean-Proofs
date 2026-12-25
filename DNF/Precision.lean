import DNF.Blind
import DNF.Grid

/-! A necessary precision for any line representation of the read-once
DNF. The representation may be independently randomized on every line.
Outside coordinates and padding are ignored by the restricted function. -/
noncomputable section
open Finset
namespace DNF.Obstruction
open Tribes
variable {w m t r k b s : ℕ} {η A E ε : ℝ}

def restrict (j : Fin b) (z : Toss b t m w) (x : Input t m w r) :=
  comparator ((fun l i => fill j (z l i) (x.1 l i)),x.2)

theorem restricted (j : Fin b) (z : Toss b t m w) (x : Input t m w r) :
    restrict j z x = 1-2*∏ l, allMiss j (z l) (x.1 l) := by
  have h (i) (u : Bits w) : miss (fill j i u) = 1-success j i u := by
    simp only [miss,funext_iff,success,event]
    split <;> simp_all
  simp only [restrict,comparator,noneHit,h,allMiss]

theorem correlation (j : Fin b) (z : Toss b t m w) (a : ℝ) (ht : 1 ≤ t) :
    corr (restrict (r := r) j z) (witness j a z) =
      -2*∏ l, corr (allMiss j (z l)) (center j a (z l)) := by
  have mean := uniform_pi (fun l => center j a (z l))
  simp only [center_mean,prod_const,card_univ,Fintype.card_fin,zero_pow (by omega : t ≠ 0)] at mean
  have joint := Walsh.coeff_tensor (fun l => allMiss j (z l)) (fun l => center j a (z l))
  rw [corr,uniform_prod]
  simp only [restricted,witness,Law.const,sub_mul,one_mul,mul_assoc,Law.sub,Law.scale,mean]
  unfold corr at joint
  rw [joint]; simp only [corr]; ring

variable [NeZero b]
theorem expected (j : Fin b) (ht : 1 ≤ t) (hs : 1 ≤ s) (hw : 8*b*s ≤ w)
    (hm : 4*m = 2^w) :
    2*(1/32:ℝ)^t ≤ (uniform (Toss b t m w)).avg (fun z =>
      |corr (restrict (r := r) j z) (witness j (threshold s) z)|) := by
  refine le_trans ?_ (Law.abs_avg _ _)
  simp_rw [fun z => correlation (r := r) j z (threshold s) ht,Law.scale]
  rw [uniform_pi (fun (_ : Fin t) z => corr (allMiss j z) (center j (threshold s) z)),
    prod_const,card_univ,Fintype.card_fin,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    ((group_gain j hs hw hm).trans (le_abs_self _)) _) (by norm_num)

def Evidence (j : Fin b) (t m w r k : ℕ) (A E : ℝ) :=
  ∃ R : ∀ z : Toss b t m w, Law (Rep (allowed k) (restrict (r := r) j z)),
    (uniform _).avg (fun z => (R z).avg Rep.weight) ≤ A ∧
    (uniform _).avg (fun z => (R z).avg (fun p => l1 p.err)) ≤ E

def complexity (k : ℕ) := Nat.clog 2 (1+2*k) + 1
theorem precision (j : Fin b) (ht : 1 ≤ t) (hs : complexity k ≤ s)
    (hw : 8*b*s ≤ w) (hm : 4*m = 2^w) (ev : Evidence j t m w r k A E) :
    2*(1/32:ℝ)^t ≤ (1/2:ℝ)^(s*t)*A + 2*E := by
  have hc : 1+2*(k:ℝ) ≤ 2^s := by
    exact_mod_cast (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mpr
      (Nat.le_of_succ_le hs)
  have p : 0 < threshold s := by unfold threshold; positivity
  have weak : ((1+2*k)*threshold s)^t ≤ (1/2:ℝ)^(s*t) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hc p.le).trans_eq ?_) _
    rw [threshold,two_mul,pow_add,div_pow,one_pow,← mul_div_assoc,mul_one]
    field_simp
  obtain ⟨R,hR,hE⟩ := ev
  refine (expected (r := r) j ht (by unfold complexity at hs; omega) hw hm).trans ?_
  let u := (1/2:ℝ)^(s*t)
  have each (z : Toss b t m w) (q : Rep (allowed k) (restrict (r := r) j z)) :
      |corr (restrict (r := r) j z) (witness j (threshold s) z)| ≤
        u*q.weight + 2*l1 q.err := by
    refine le_trans ?_ (q.match_bound (witness_bound j (threshold s) z)
      (show Bounded (0 : Input t m w r → ℝ) by intro; simp) (η := u) ?_)
    · rw [sub_zero]
    · intro f hf
      rw [sub_zero,corr_comm]
      exact (blind j p.le z hf).trans weak
  refine (Law.mono _ fun z => (R z).ge (each z)).trans ?_
  simp only [Law.add,Law.scale]
  exact add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
    (mul_le_mul_of_nonneg_left hE (by norm_num))

structure Budget (j : Fin b) (t m w r k : ℕ) (η ε : ℝ) : Prop where
  nonneg : 0 ≤ η
  proof : ∃ A E, Evidence j t m w r k A E ∧ b*(η*A+2*E+2*η) ≤ ε

def cells (t b k : ℕ) := if complexity k ≤ t/b then (t/b)*t else t

theorem room (t b k : ℕ) [NeZero b] :
    t ≤ cells t b k ∧ t*t ≤ b*cells t b k*(2*complexity k) := by
  have hb := NeZero.pos b
  have hd : 1 ≤ complexity k := Nat.succ_pos _
  have floor : t < b*(t/b+1) := by
    rw [mul_add,mul_one]; have := Nat.mod_add_div t b; have := Nat.mod_lt t hb; omega
  unfold cells
  split
  · rename_i hs
    have h : t ≤ b*(2*(t/b)) := floor.le.trans (Nat.mul_le_mul_left _ (by omega))
    refine ⟨Nat.le_mul_of_pos_left _ (by omega),?_⟩
    nlinarith [Nat.mul_le_mul_right t h, Nat.le_mul_of_pos_right (2*b*(t/b)*t) hd]
  · rename_i hs
    have h := floor.le.trans (Nat.mul_le_mul_left _ (show t/b+1 ≤ complexity k by omega))
    exact ⟨le_rfl,by nlinarith [Nat.mul_le_mul_right t h]⟩

theorem Budget.bound {j : Fin b} (g : Budget j t m w r k η ε) (ht : 1 ≤ t)
    (hw : 8*t ≤ w) (hm : 4*m = 2^w) (he : ε ≤ (1/2:ℝ)^(12*t)) :
    2*b*η ≤ ε ∧ 4*η*2^(cells t b k) ≤ 1 := by
  obtain ⟨A,E,ev,lim⟩ := g.proof
  have nn := g.nonneg
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have ha : 0 ≤ A := by
    obtain ⟨R,a,_⟩ := ev
    exact (Law.ge _ fun _ => Law.ge _ Rep.weight_nonneg).trans a
  have hE : 0 ≤ E := by
    obtain ⟨R,_,e⟩ := ev
    exact (Law.ge _ fun _ => Law.ge _ fun _ => Law.ge _ fun _ => abs_nonneg _).trans e
  have budget := (le_mul_of_one_le_left (by positivity : 0 ≤ η*A+2*E+2*η) hb).trans lim
  have basic : 2*b*η ≤ ε := by
    linarith [show 0 ≤ b*(η*A) by positivity,show (0:ℝ) ≤ b*E by positivity]
  refine ⟨basic,?_⟩
  have sm : ε*4 ≤ (1/32:ℝ)^t := by
    have e := he.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 5*t+2 ≤ 12*t by omega))
    rw [pow_add,pow_mul] at e
    norm_num at e
    linarith
  unfold cells
  split
  · rename_i hs
    have size : 8*b*(t/b) ≤ w := by nlinarith [Nat.mul_div_le t b]
    have l := precision j ht hs size hm ev
    have e : 4*ε ≤ (1/2:ℝ)^(t/b*t)*A := by linarith [mul_nonneg nn ha]
    rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at e
    have ea : η * A ≤ ε := by linarith
    by_cases ep : 0 < ε
    · apply le_of_mul_le_mul_left _ ep
      linarith [mul_le_mul_of_nonneg_left e nn]
    · have z : η = 0 := by linarith [mul_nonneg nn ha]
      simp [z]
  · have k : (1/32:ℝ)^t ≤ (1/2:ℝ)^t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [div_pow (1:ℝ) 2,one_pow] at k
    rw [← le_div_iff₀ (by positivity)]
    linarith [mul_nonneg nn ha]

end DNF.Obstruction

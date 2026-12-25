import DNF.Tribes
import DNF.Search

/-! Appendix A. A term is represented by its independent bit colors and
outside bits. Its second moment bounds the mass of terms that are too
likely on a line. We use 2^(w-2) terms per group. -/
noncomputable section
open Finset Real
namespace DNF.Obstruction
open Tribes
variable {w b m t r : ℕ} {a : ℝ}
abbrev Draw (b w : ℕ) := Fin w → Fin b × Bool
abbrev Batch (b m w : ℕ) := Fin m → Draw b w
abbrev Toss (b t m w : ℕ) := Fin t → Batch b m w

def read (j : Fin b) (y : Fin b × Bool) (x : Bool) := if y.1 = j then x else y.2
def fill (j : Fin b) (z : Draw b w) (x : Bits w) := fun i => read j (z i) (x i)
def success (j : Fin b) (z : Draw b w) (x : Bits w) :=
  event (∀ i, fill j z x i = true)
def chance (j : Fin b) (z : Draw b w) := (uniform _).avg (success j z)
def wide (j : Fin b) (a : ℝ) (z : Draw b w) (x : Bits w) :=
  if chance j z ≤ a then success j z x else 0
def prob (j : Fin b) (a : ℝ) (z : Draw b w) := (uniform _).avg (wide j a z)

theorem term_prod (j : Fin b) (z : Draw b w) :
    chance j z = ∏ i, (uniform Bool).avg (fun x => event (read j (z i) x = true)) := by
  unfold chance success fill
  simp_rw [← prod_event]
  exact uniform_pi (fun i x => event (read j (z i) x = true))

theorem chance_range (j : Fin b) (z : Draw b w) : 0 ≤ chance j z ∧ chance j z ≤ 1 :=
  ⟨Law.ge _ fun _ => event_nonneg _,Law.le _ fun _ => event_le _⟩

theorem wide_range (j : Fin b) (a : ℝ) (z : Draw b w) (x : Bits w) :
    0 ≤ wide j a z x ∧ wide j a z x ≤ success j z x := by
  unfold wide; split <;> simp [success,event_nonneg]

theorem prob_le (j : Fin b) (ha : 0 ≤ a) (z : Draw b w) : prob j a z ≤ a := by
  by_cases h : chance j z ≤ a
  · simpa only [prob,show wide j a z = success j z by funext; simp [wide,h]] using h
  · exact Law.le _ fun _ => by simpa [wide,h] using ha

variable [NeZero b]
def site (j : Fin b) (v : Fin b × Bool) :=
  (uniform Bool).avg (fun x => event (read j v x = true))
omit [NeZero b] in
theorem site_mean (j i : Fin b) :
    (uniform Bool).avg (fun x => site j (i,x)) = 1/2 := by
  by_cases h : i = j <;> norm_num [site,read,h,uniform,event,Fintype.sum_bool]
omit [NeZero b] in
theorem site_square (j i : Fin b) :
    (uniform Bool).avg (fun x => site j (i,x)^2) =
      1/2 - 1/4*event (i=j) := by
  by_cases h : i = j <;> norm_num [site,read,h,uniform,event,Fintype.sum_bool]

theorem chance_mean (j : Fin b) : (uniform (Draw b w)).avg (chance j) = p w := by
  have e : (uniform (Fin b × Bool)).avg (site j) = 1/2 := by
    rw [uniform_prod]; simp_rw [site_mean,Law.const]
  have k := uniform_pi (fun _ : Fin w => site j)
  simp only [e,prod_const,card_univ,Fintype.card_fin,div_pow,one_pow] at k
  simpa only [funext (term_prod (w := w) j),p,site] using k

theorem chance_sq (j : Fin b) :
    (uniform (Draw b w)).avg (fun z => chance j z^2) =
      p w * (1-1/(2*b))^w := by
  have e : (uniform (Fin b × Bool)).avg (fun v => site j v^2) = 1/2*(1-1/(2*b)) := by
    rw [uniform_prod]; simp_rw [site_square,Law.sub,Law.const,Law.scale]
    have e : (uniform (Fin b)).avg (fun i => event (i=j)) = 1/b := by
      simp only [uniform,Fintype.card_fin]
      rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ h => event_false h),event_true rfl]
    rw [e]; ring
  have k := uniform_pi (fun (_ : Fin w) v => site j v^2)
  simp only [e,prod_const,card_univ,Fintype.card_fin,mul_pow,div_pow,one_pow] at k
  simp only [term_prod,← prod_pow]
  simpa only [p,site,div_pow,one_pow] using k

def threshold (s : ℕ) := (1:ℝ)/2^(2*s)
theorem second (w : ℕ) {s : ℕ} (hs : 1 ≤ s) (hw : 8*b*s ≤ w) :
    (1-1/(2*(b:ℝ)))^w ≤ threshold s/2 := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have u : 0 ≤ 1-1/(2*(b:ℝ)) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have e : (1-1/(2*(b:ℝ)))^(2*b) ≤ 1/2 := by
    refine (pow_le_pow_left₀ u (one_sub_le_exp_neg _) _).trans ?_
    rw [← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_neg,mul_div_cancel₀ _
      (by positivity),exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have l : (2*b)*(2*s+1) ≤ w := by nlinarith [Nat.le_mul_of_pos_right b hs]
  refine (pow_le_pow_of_le_one u (by simp) l).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by positivity) e _).trans_eq ?_
  rw [div_pow,one_pow,pow_succ,threshold,div_mul_eq_div_div]

theorem hit_gain (j : Fin b) {s : ℕ} (hs : 1 ≤ s) (hw : 8*b*s ≤ w) :
    p w/4 ≤ (uniform (Draw b w)).avg (fun z =>
      (1-chance j z)*prob j (threshold s) z) := by
  let a := threshold s
  have ap : 0 < a := by unfold a threshold; positivity
  have au : a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 2*s by omega))
  have h (z : Draw b w) : (chance j z - chance j z^2/a)/2 ≤
      (1-chance j z)*prob j a z := by
    obtain ⟨lo,hi⟩ := chance_range j z
    by_cases k : chance j z ≤ a
    · have e : prob j a z = chance j z := congrArg (uniform _).avg
        (funext fun _ => if_pos k)
      rw [e]; nlinarith [show 0 ≤ chance j z^2/a by positivity]
    · have e : prob j a z = 0 := by
        unfold prob; rw [show wide j a z = fun _ => 0 by funext; simp [wide,k],Law.const]
      rw [e,mul_zero]
      have q : chance j z ≤ chance j z^2/a := (le_div_iff₀ ap).mpr (by nlinarith)
      linarith
  refine le_trans ?_ (Law.mono _ h)
  rw [Law.div,Law.sub,Law.div,chance_sq,chance_mean]
  have q : p w*(1-1/(2*b))^w/a ≤ p w/2 := (div_le_iff₀ ap).mpr (by
    have k := mul_le_mul_of_nonneg_left (second w hs hw) (show 0 ≤ p w by unfold p; positivity)
    unfold a; linarith)
  linarith

omit [NeZero b] in
def allMiss (j : Fin b) (z : Batch b m w) (x : GroupBits m w) :=
  ∏ i, (1-success j (z i) (x i))
def keep (j : Fin b) (a : ℝ) (z : Batch b m w) (x : GroupBits m w) :=
  ∏ i, (1-wide j a (z i) (x i))
def center (j : Fin b) (a : ℝ) (z : Batch b m w) (x : GroupBits m w) :=
  keep j a z x - (uniform _).avg (keep j a z)

omit [NeZero b] in
theorem keep_range (j : Fin b) (a : ℝ) (z : Batch b m w) (x) :
    0 ≤ keep j a z x ∧ keep j a z x ≤ 1 := by
  have h (i) (_ : i ∈ univ) : 0 ≤ 1-wide j a (z i) (x i) := sub_nonneg.mpr
    ((wide_range _ _ _ _).2.trans (event_le _))
  exact ⟨prod_nonneg h,prod_le_one h fun i _ => sub_le_self _ (wide_range _ _ _ _).1⟩

omit [NeZero b] in
theorem center_bound (j : Fin b) (a : ℝ) (z : Batch b m w) : Bounded (center j a z) := by
  intro x
  have e := keep_range j a z x
  have l : 0 ≤ (uniform _).avg (keep j a z) := Law.ge _ fun _ => (keep_range _ _ _ _).1
  have u : (uniform _).avg (keep j a z) ≤ 1 := Law.le _ fun _ => (keep_range _ _ _ _).2
  rw [center,abs_le]; constructor <;> linarith

omit [NeZero b] in
theorem center_mean (j : Fin b) (a : ℝ) (z : Batch b m w) :
    (uniform _).avg (center j a z) = 0 := by unfold center; rw [Law.sub,Law.const,sub_self]

omit [NeZero b] in
theorem gain (j : Fin b) (a : ℝ) (z : Batch b m w) :
    corr (allMiss j z) (center j a z) =
    (∏ i, (1-chance j (z i))) - ∏ i, ((1-chance j (z i))*(1-prob j a (z i))) := by
  have keep_eq (x) : allMiss j z x * keep j a z x = allMiss j z x := by
    rw [allMiss,keep,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    unfold wide; split
    · unfold success event; split <;> norm_num
    · ring
  have e : (uniform _).avg (allMiss j z) = ∏ i, (1-chance j (z i)) := by
    simpa only [Law.sub,Law.const,chance,allMiss] using
      uniform_pi (fun i x => 1-success j (z i) x)
  have f : (uniform _).avg (keep j a z) = ∏ i, (1-prob j a (z i)) := by
    simpa only [Law.sub,Law.const,prob,keep] using
      uniform_pi (fun i x => 1-wide j a (z i) x)
  rw [prod_mul_distrib]
  simp only [corr,center,mul_sub,keep_eq,Law.sub,Law.mul,e,f]

theorem group_gain (j : Fin b) {s : ℕ} (hs : 1 ≤ s) (hw : 8*b*s ≤ w)
    (hm : 4*m = 2^w) : 1/32 ≤ (uniform (Batch b m w)).avg
      (fun z => corr (allMiss j z) (center j (threshold s) z)) := by
  let a := threshold s
  let y := (uniform (Draw b w)).avg fun z => (1-chance j z)*(1-prob j a z)
  let x := 1-p w
  have e : (4:ℝ)*m = 2^w := by exact_mod_cast hm
  have l : (m:ℝ) * p w = 1/4 := by
    rw [p,← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by norm_num)]; linarith
  have h : p w/4 ≤ x-y := by
    have k := hit_gain j hs hw
    have b : x = (uniform (Draw b w)).avg fun z => 1-chance j z := by
      rw [Law.sub,Law.const,chance_mean]
    rw [b]
    unfold y
    rw [← Law.sub]
    exact k.trans_eq (Law.congr _ fun z => by unfold a; ring)
  have low : 1-2*p w ≤ y := by
    have k : 1-2*p w = (uniform (Draw b w)).avg fun z => 1-2*chance j z := by
      rw [Law.sub,Law.const,Law.scale,chance_mean]
    rw [k]
    apply Law.mono
    intro z
    have b : prob j a z ≤ chance j z := Law.mono _ fun _ => (wide_range _ _ _ _).2
    have g := (chance_range j z).2
    exact (show 1-2*chance j z ≤ (1-chance j z)*(1-chance j z) by
      nlinarith [sq_nonneg (chance j z)]).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left b _) (sub_nonneg.mpr g))
  have mp : 1 ≤ m := by
    have : 0 < 2^w := by positivity
    omega
  have pp : 0 ≤ p w := by unfold p; positivity
  have pm : p w ≤ 1/4 := (le_mul_of_one_le_left pp
    (by exact_mod_cast mp : (1:ℝ) ≤ m)).trans_eq l
  have yp : 0 < y := by linarith
  have yu : y ≤ 1 := by unfold x at h; linarith
  have ym : 1/2 ≤ y^m := by
    have k := one_add_mul_le_pow (show -2 ≤ -(2*p w) by linarith) m
    exact le_trans (by linarith : 1/2 ≤ 1 + m * -(2*p w))
      (k.trans (pow_le_pow_left₀ (by linarith) (by linarith) _))
  have xy : 0 ≤ x-y := (div_nonneg pp (by norm_num : (0:ℝ) ≤ 4)).trans h
  have k := one_add_mul_le_pow (show -2 ≤ (x-y)/y by linarith [div_nonneg xy yp.le]) m
  have eq : (1+(x-y)/y)*y = x := by field_simp
  have hk := mul_le_mul_of_nonneg_right k (pow_nonneg yp.le m)
  rw [← mul_pow,eq] at hk
  have low' : 1/16 ≤ m*((x-y)/y) := by
    rw [← mul_div_assoc,le_div_iff₀ yp]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)]
  have out : 1/32 ≤ x^m-y^m := by nlinarith
  simp_rw [gain,Law.sub]
  rw [uniform_pi (fun (_ : Fin m) z => 1-chance j z),
    uniform_pi (fun (_ : Fin m) z => (1-chance j z)*(1-prob j (threshold s) z))]
  simp only [prod_const,card_univ,Fintype.card_fin,Law.sub,Law.const,chance_mean]
  exact out

end DNF.Obstruction

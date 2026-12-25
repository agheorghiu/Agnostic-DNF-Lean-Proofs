import DNF.Trace

/-! The counting step in the common partial decision tree lemma.
We sum over possible decodings, counting a restriction at least once. -/
noncomputable section
open Finset
namespace DNF.Switch
open Restriction
variable {n m a t j : ℕ} {C : Family n m} {p : ℝ}

def random (n : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) :=
  law (β := 1-p) (by linarith) (by linarith) n

private theorem count {X Y : Type} [Fintype X] [Fintype Y] (w : X → ℝ)
    (h : ∀ x, 0 ≤ w x) (one : ∑ x, w x = 1) (bad : X → Prop)
    (dec : Y → X → X) (z : ℝ) (hz : 0 ≤ z)
    (enc : ∀ r, bad r → ∃ y q, dec y q = r ∧ w r = z*w q) :
    (∑ r, w r * event (bad r)) ≤ Fintype.card Y * z := by
  classical
  let f := fun r y q => z*w q*event (dec y q = r)
  have nn (r y q) : 0 ≤ f r y q := mul_nonneg (mul_nonneg hz (h _)) (event_nonneg _)
  calc
    _ ≤ ∑ r, ∑ y, ∑ q, f r y q := by
      apply sum_le_sum
      intro r _
      by_cases b : bad r
      · obtain ⟨y,q,eq,ratio⟩ := enc r b
        rw [event_true b,mul_one,ratio]
        refine le_trans ?_ (single_le_sum (fun y _ => sum_nonneg (fun q _ => nn r y q)) (mem_univ y))
        refine le_trans ?_ (single_le_sum (fun q _ => nn r y q) (mem_univ q))
        simp [f,eq]
      · rw [event_false b,mul_zero]
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _
    _ = _ := by
      rw [sum_comm]
      have step (y : Y) : ∑ r, ∑ q, f r y q = z := by
        rw [sum_comm]
        have e (q : X) : ∑ r, f r y q = z*w q := by
          rw [sum_eq_single_of_mem (dec y q) (mem_univ _)]
          · simp [f]
          · intro b _ ne; simp [f,Ne.symm ne]
        simp_rw [e,← mul_sum,one,mul_one]
      simp [step]

abbrev Advice (m a j t : ℕ) :=
  (Fin j → Action t) × (Fin (j/(a+1)+1) → Fin m)

theorem advice_bound (ha : m ≤ 2^(a+1)) :
    Fintype.card (Advice m a j t) ≤ m*(24*t)^j := by
  have h : m^(j/(a+1)) ≤ 2^j := by
    refine (Nat.pow_le_pow_left ha _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  simp only [Advice,Action,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m h)).trans_eq ?_
  rw [← mul_assoc,← mul_pow]
  ring

private theorem as_vector {X : Type} {l : List X} {k : ℕ} (h : l.length = k) :
    ∃ v : Fin k → X, List.ofFn v = l := by
  subst k; exact ⟨l.get,List.ofFn_get l⟩

theorem switching (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (ha : m ≤ 2^(a+1)) (width : Width C t) (j : ℕ) :
    (random n hp hu).prob (fun r => j < depth C a r) ≤ m*(49*p*t)^j := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  by_cases h : 1 ≤ 49*p
  · exact (Law.prob_le_one _ _).trans (one_le_mul_of_one_le_of_one_le hm'
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h ht')))
  have hl : p < 1 := by linarith
  have hz : 0 ≤ 2*p/(1-p) := div_nonneg (by positivity) (by linarith)
  have nn (r : Mask n) : 0 ≤ weight p r :=
    prod_nonneg fun _ _ => wt_pos (by linarith) (by linarith) _
  have one : ∑ r : Mask n, weight p r = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (fun _ : Fin n => wt (1-p))]
    simp only [wt_sum,prod_const_one]
  let s : State n m := ⟨⟨0,hm⟩,⟨∅,fun _ => false⟩,blank⟩
  let dec := fun (v : Advice m a j t) => decode C (List.ofFn v.1) s (List.ofFn v.2)
  unfold random
  rw [prob_event,density]
  refine (count _ nn one _ dec _ (pow_nonneg hz j) ?_).trans ?_
  swap
  · have lim : (24:ℝ)*t*(2*p/(1-p)) ≤ 49*p*t := by
      rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
      linarith [mul_nonneg (mul_nonneg hp (Nat.cast_nonneg t)) (show 0 ≤ 1-49*p by linarith)]
    have size : (Fintype.card (Advice m a j t):ℝ) ≤ m*((24:ℝ)*t)^j := by
      exact_mod_cast advice_bound (j := j) (t := t) ha
    refine (mul_le_mul_of_nonneg_right size (pow_nonneg hz j)).trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lim _) (by positivity)
  · intro r hr
    have init : Legal C t s r ∅ 0 :=
      ⟨fun _ _ => rfl,by simp [s],by simp,fun d h => by omega⟩
    have room : j ≤ (j/(a+1)+1)*(a+1)+0 := by
      rw [add_zero,mul_comm]; exact (Nat.lt_mul_div_succ j (by omega)).le
    obtain ⟨w,ids,q,hw,hi,_,_,hd,hratio⟩ := encode hl width
      (fun h => (not_le.mpr hr) (depth_le h)) init room
    obtain ⟨u,hu⟩ := as_vector hw
    obtain ⟨v,hv⟩ := as_vector hi
    exact ⟨(u,v),q,by simpa only [dec,hu,hv] using hd,hratio⟩

def residualDepth (m : ℕ) := Nat.clog 2 (2*m)

/-- Lemma 8.2. The family consists of CNFs with the corresponding
forbidden patterns. `fixed_complement` allows either polarity independently. -/
theorem common_tree (hp : 0 ≤ p) (hu : p ≤ 1) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (width : Width C t) (j : ℕ) :
    (random n hp hu).prob (fun r => j < depth C (residualDepth m) r) ≤ m*(49*p*t)^j := by
  have h : 2*m ≤ 2^residualDepth m := Nat.le_pow_clog (by decide) _
  apply switching hp hu hm ht _ width
  rw [pow_succ]; omega

theorem fixed_complement (f : Word n → ℝ) (r : Mask n) :
    Fixed (fun x => 1 - f x) r ↔ Fixed f r := by
  simp [Fixed]

end DNF.Switch

import DNF.Arrays
import DNF.Independent

/-! Instantiating the proper parity learner. Its query count is polynomial
in the support limit, inverse accuracy, bit length of the dimension and
confidence logarithm. Only the search sites need empirical averages. -/
noncomputable section
open Finset
namespace DNF.Parity
open Restriction Bucket
variable {n r m J N : ℕ} {ε δ : ℝ}

abbrev Tapes (n r : ℕ) (ε : ℝ) :=
  Fin (repetitions (ε/4) (1/8)) → Tape (plan n r (ε/4))
def touched (a : Tapes n r ε) := univ.image (sites (plan n r (ε/4)) a)

def trim (a : Round n r ε) : Round n r ε :=
  (Oracle.fill (touched a.2) (Oracle.view (touched a.2) a.1),a.2)

def sample (y : Score (Word n)) (r : ℕ) (ε : ℝ) (m : ℕ) [NeZero m] : Law (Round n r ε) :=
  (uniform (Tapes n r ε)).bind fun a =>
    (Oracle.answers y (touched a) (m^2)).map fun v => (v,a)

theorem sample_eq (y : Score (Word n)) (r : ℕ) (ε : ℝ) (m : ℕ) [NeZero m] :
    sample y r ε m = (draw y r ε m).map trim := by
  apply Law.same
  intro f
  simp only [sample,Oracle.answers,Oracle.table_view,draw,Law.avg_map,Law.avg_bind,trim]
  exact uniform_comm _ _

theorem trim_found (a : Round n r ε) : found (trim a) = found a := by
  unfold found run
  apply congrArg (search _ _ a.2)
  funext i
  have h := mem_image_of_mem (sites (plan n r (ε/4)) a.2) (mem_univ i)
  simp [trim,Oracle.fill,Oracle.view,touched,h]

theorem train_batch (signed : Bool) (y : Score (Word n)) (r : ℕ) (ε : ℝ)
    (m J N : ℕ) [NeZero m] :
    train signed y r ε m J N =
      ((sample y r ε m).iid J).bind fun v =>
        ((examples y).iid N).map (select (choice signed v)) := by
  apply Law.same
  intro f
  rw [train,sample_eq,Law.avg_bind,Law.avg_bind,Law.map_iid]
  apply Law.congr
  intro v
  have e : raw (trim ∘ v) = raw v := by
    funext i
    unfold raw
    apply congrArg (fun d => attempt _ _ d i.2.2)
    funext j z
    have h := mem_image_of_mem (sites (plan n r (ε/4)) (v i.1).2)
      (mem_univ (i.2.1,j,z))
    simp only [sites] at h
    simp only [Function.comp_apply,trim,Oracle.fill,Oracle.view,touched,dif_pos h]
  have k : neighbor (trim ∘ v) = neighbor v := by
    funext i; cases i <;> simp [neighbor,e]
  have l : skip (trim ∘ v) = skip v := by
    funext i; simp only [skip,k,e]
  have same : choice signed (trim ∘ v) = choice signed v := by
    funext i; simp only [choice,entry,fallback,k,l,e]
  rw [same]

def repeats (ε : ℝ) := Params.up (32/ε)
instance (ε : ℝ) : NeZero (repeats ε) := by unfold repeats; infer_instance
def limit (n r : ℕ) (ε δ : ℝ) := 2*count n ε r (Threshold.trials δ)
def tests (n r : ℕ) (ε δ : ℝ) := Params.validation ε δ (limit n r ε δ)
instance (n r : ℕ) (ε δ : ℝ) : NeZero (limit n r ε δ) :=
  ⟨by unfold limit count; positivity⟩
instance (n r : ℕ) (ε δ : ℝ) : NeZero (tests n r ε δ) := by unfold tests; infer_instance

theorem proper_opt (signed : Bool) (y : Score (Word n)) (r : ℕ) (he : 0 < ε)
    (hd : 0 < δ) :
    (train signed y r ε (repeats ε) (Threshold.trials δ) (tests n r ε δ)).prob
      (fun h => ∃ s b, (support s).card ≤ r ∧
        risk y.val (parity signed b s).val+ε < risk y.val h.val) ≤ δ := by
  let S := univ.filter (fun v : Word n × Bool => (support v.1).card ≤ r)
  have hn : S.Nonempty := ⟨((Walsh.cube n).dc,false),by
    simp [S,support,Walsh.cube,Walsh.power,Walsh.bit]⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun i => risk y.val (parity signed i.2 i.1).val) hn
  have hm : 32 ≤ ε*repeats ε := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (Params.round _)
  have ht : (1/4:ℝ)^Threshold.trials δ ≤ δ/2 := by
    simpa only [show (1:ℝ)-3/4 = 1/4 by norm_num] using
      Params.repeat_ok (by norm_num : (0:ℝ) < 3/4) (by norm_num) hd
  have z := Params.validate_ok he hd (limit n r ε δ)
  refine le_trans ?_ (learn_parities (N := tests n r ε δ) signed v.2 v.1
    (mem_filter.mp hv).2 y he hm ht ?_)
  · apply Law.prob_mono
    rintro h ⟨s,b,hs,hb⟩
    exact lt_of_le_of_lt (add_le_add_right (hmin (s,b) (mem_filter.mpr ⟨mem_univ _,hs⟩)) _) hb
  · unfold tests
    simp only [limit,Nat.cast_mul,Nat.cast_ofNat] at z ⊢
    linarith

def batchSize (n r : ℕ) (ε δ : ℝ) :=
  Threshold.trials δ * (Fintype.card (Fin (repetitions (ε/4) (1/8)) × Position (plan n r (ε/4))) *
    repeats ε^2) + tests n r ε δ

open Cost
theorem query_bound (n r : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    batchSize n r ε δ ≤
      2^(50*(lg r+Params.bits (1/ε)+over n+conf δ+10)) := by
  let u := lg r+Params.bits (1/ε)+over n+conf δ+10
  have u1 : 10 ≤ u := by unfold u; omega
  have x : 1/ε ≤ (2:ℝ)^Params.bits (1/ε) := Params.bits_le.mp le_rfl
  have a : 32/ε ≤ (2:ℝ)^u := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 5+Params.bits (1/ε) ≤ u by unfold u; omega))
    rw [pow_add,← mul_one_div]; linarith
  have p : 1/(ε/4) ≤ (2:ℝ)^u := by
    rw [one_div_div]; exact (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) he.le).trans a
  have v : repeats ε ≤ 2^u := pow2 (Params.bits_le.mpr a)
  have j : Threshold.trials δ ≤ 2^u := grow (validation_trials
    (by norm_num : (0:ℝ) < 3/4) (by norm_num : 1/(3/4:ℝ) ≤ 2^1) hd) (by unfold u; omega)
  obtain ⟨s,c⟩ := bucket n (lg_bound r) (by positivity) p (by norm_num : 1/(1/8:ℝ) ≤ 2^3)
  have S := s.trans (times Nat.lt_two_pow_self.le (le_refl _))
  have C := c.trans (times Nat.lt_two_pow_self.le (le_refl _))
  have M : limit n r ε δ ≤ 2^(conf δ+12*u+6) :=
    grow (times (by decide : 2 ≤ 2^1) (more (times j C))) (by unfold u; omega)
  have t := validation_size he (x.trans (pow_le_pow_right₀ (by norm_num)
    (show Params.bits (1/ε) ≤ 12*u by unfold u; omega))) hd (NeZero.pos _) M
  exact grow (plus (grow (times j (times S (power v 2))) (by unfold u; omega : _ ≤ 49*u))
    (grow t (by unfold u; omega))) (by unfold u; omega)

end DNF.Parity

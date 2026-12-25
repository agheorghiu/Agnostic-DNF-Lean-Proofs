import DNF.Search
import DNF.Validation

/-! Proper learning with stochastic labels. We use a bounded empirical
table for each independent list, so repeated queries within the list
read the same values. This also works with collisions and rank deficiency. -/
noncomputable section
open Finset Real
namespace DNF.Parity
open Restriction Bucket Walsh

variable {n r m J N : ℕ} {ε δ : ℝ}

def parity (signed b : Bool) (s : Word n) : Hyp (Word n) :=
  if signed && b then
    ⟨fun x => -χ s x, fun x => by
      rcases (cube n).sign s x with h|h <;> simp [h]⟩
  else ⟨χ s,(cube n).sign s⟩

theorem offset (signed b : Bool) (s : Word n) (y : Score (Word n)) :
    |risk y.val (parity signed b s).val - 1/2| = |(cube n).hat y.val s|/2 := by
  unfold parity
  split
  · change |(1 - corr y.val (fun x => -χ s x))/2-1/2| = _
    have k : corr y.val (fun x => -χ s x) = -(cube n).hat y.val s := by
      simp only [corr,mul_neg,Law.neg]; rfl
    rw [k, show ∀ x : ℝ, (1- -x)/2-1/2 = x/2 by intros; ring, abs_div]
    norm_num
  · change |(1 - (cube n).hat y.val s)/2-1/2| = _
    rw [show ∀ x : ℝ, (1-x)/2-1/2 = -x/2 by intros; ring, abs_div]
    norm_num

/-- A missing support can be found by scanning the empty support and
the one-coordinate extensions of the returned list. -/
def fringe (r : ℕ) (A : Finset (Word n)) :=
  (insert (cube n).dc (A.biUnion fun s =>
    univ.image fun i => Function.update s i true)).filter fun s => (support s).card ≤ r ∧ s ∉ A

theorem fringe_size (r : ℕ) (A : Finset (Word n)) : (fringe r A).card ≤ A.card*n+1 := by
  refine (card_filter_le _ _).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le.trans ?_) _))
  refine le_trans (sum_le_sum (fun s _ => card_image_le)) ?_
  simp

theorem fringe_nonempty {A : Finset (Word n)} {s : Word n}
    (hs : (support s).card ≤ r) (ho : s ∉ A) : (fringe r A).Nonempty := by
  let U := univ.filter fun t : Word n => (support t).card ≤ r ∧ t ∉ A
  obtain ⟨t,ht,hmin⟩ := exists_min_image U (fun t => (support t).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs,ho⟩⟩
  have good := (mem_filter.mp ht).2
  refine ⟨t,mem_filter.mpr ⟨?_,good⟩⟩
  by_cases h : (support t).Nonempty
  · obtain ⟨i,hi⟩ := h
    let v := Function.update t i false
    have eq : support v = (support t).erase i := by
      ext j; by_cases hj : j = i <;> simp [v,support,hj]
    have e : (support v).card < (support t).card := by rw [eq]; exact card_erase_lt_of_mem hi
    have hv : v ∈ A := by
      by_contra no
      exact (not_le.mpr e) (hmin v (mem_filter.mpr ⟨mem_univ _,e.le.trans good.1,no⟩))
    have back : Function.update v i true = t := by
      unfold v
      rw [show true = t i from (mem_filter.mp hi).2.symm,
        Function.update_idem,Function.update_eq_self]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨i,mem_univ _,back⟩⟩)
  · have e : t = (cube n).dc := by
      funext i
      change t i = false
      exact Bool.eq_false_iff.mpr fun k => h ⟨i,mem_filter.mpr ⟨mem_univ _,k⟩⟩
    exact mem_insert.mpr (.inl e)

abbrev Round (n m : ℕ) (ε : ℝ) :=
  Score (Word n) × (Fin (repetitions (ε/4) (1/8)) → Tape (plan n m (ε/4)))

def draw (y : Score (Word n)) (r : ℕ) (ε : ℝ) (m : ℕ) [NeZero m] :
    Law (Round n r ε) :=
  (table y (m^2)).bind fun f => (uniform _).map (Prod.mk f)

def found (v : Round n r ε) := run (plan n r (ε/4)) r v.1.val v.2

theorem single_list (y : Score (Word n)) (r : ℕ) (he : 0 < ε) [NeZero m]
    (hm : 32 ≤ ε*m) :
    (draw y r ε m).prob (fun v => missing r (ε/2) y.val (found v)) ≤ 1/4 := by
  let ν := table y (m^2)
  have h0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have b : ν.prob (fun f => ε/4 ≤ l1 (f.val-y.val)) ≤ 1/8 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<ε/4)
    refine (ν.markov (f := fun f => l1 (f.val-y.val))
      (fun _ => Law.ge _ fun _ => abs_nonneg _) _).trans ((table_error y m).trans ?_)
    rw [div_le_iff₀ h0]; linarith
  have h : ν.prob (fun f => ¬ l1 (f.val-y.val) < ε/4) ≤ 1/8 := by simpa using b
  rw [draw, Law.prob, Law.avg_bind, show (1:ℝ)/4 = 1/8 + 1*(1/8) by norm_num]
  apply ν.on_success (by norm_num) (by norm_num) _ _ h
  · intro f hf
    refine le_trans ?_ (find_short r (by positivity : 0 < ε/4)
      (by norm_num : (0:ℝ)<1/8) f.property)
    rw [Law.avg_map]
    apply Law.prob_mono
    rintro v ⟨s,hs,hh,ho⟩
    refine ⟨s,hs,?_,ho⟩
    have d := (cube n).hat_bound (f.val-y.val) s
    have e : (cube n).hat (f.val-y.val) s =
        (cube n).hat f.val s - (cube n).hat y.val s := by
      simp only [hat,corr,Pi.sub_apply,sub_mul,Law.sub]
    rw [e] at d
    have k := abs_sub_le ((cube n).hat y.val s) ((cube n).hat f.val s) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at k
    linarith
  · exact fun _ => Law.le _ fun _ => by split <;> norm_num

def pool (v : Fin J → Round n r ε) := univ.biUnion fun i => found (v i)
def count (n : ℕ) (ε : ℝ) (r J : ℕ) :=
  J * (repetitions (ε/4) (1/8) * 2^(plan n r (ε/4)).l) + 1

/-- Keep an entry for each bucket, including duplicates. The validation
index type and its tie-breaking order are independent of the responses. -/
abbrev Slot (n r J : ℕ) (ε : ℝ) :=
  Fin J × Fin (repetitions (ε/4) (1/8)) × Word (plan n r (ε/4)).l
abbrev Edge (n r J : ℕ) (ε : ℝ) := Option (Slot n r J ε × Fin n)
abbrev Choices (n r J : ℕ) (ε : ℝ) := Option (Slot n r J ε) × Bool

def raw (v : Fin J → Round n r ε) (i : Slot n r J ε) :=
  let P := plan n r (ε/4)
  let a := (v i.1).2 i.2.1
  attempt P.addr a.1 (fun j z => (v i.1).1.val (query P a (j,z))) i.2.2

theorem listed (v : Fin J → Round n r ε) (s : Word n) :
    s ∈ pool v ↔ (support s).card ≤ r ∧ ∃ i, raw v i = s := by
  simp only [pool,found,run,search,output,mem_biUnion,mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,j,⟨a,h⟩,hs⟩
    exact ⟨hs,(i,j,a),h⟩
  · rintro ⟨hs,⟨i,j,a⟩,h⟩
    exact ⟨i,j,⟨a,h⟩,hs⟩

def neighbor (v : Fin J → Round n r ε) : Edge n r J ε → Word n
  | none => (cube n).dc
  | some (i,j) => Function.update (raw v i) j true

def skip (v : Fin J → Round n r ε) (e : Edge n r J ε) :=
  event (¬ ((support (neighbor v e)).card ≤ r ∧ ¬ ∃ i, raw v i = neighbor v e))

def fallback (v : Fin J → Round n r ε) := neighbor v (best (skip v))

theorem fallback_ok (v : Fin J → Round n r ε) {s : Word n}
    (hs : (support s).card ≤ r) (ho : s ∉ pool v) :
    (support (fallback v)).card ≤ r ∧ fallback v ∉ pool v := by
  obtain ⟨a,ha⟩ := fringe_nonempty hs ho
  obtain ⟨mem,le,out⟩ := mem_filter.mp ha
  obtain ⟨e,he⟩ : ∃ e, neighbor v e = a := by
    rcases mem_insert.mp mem with eq|he
    · exact ⟨none,eq.symm⟩
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,rfl⟩ := ((listed v b).mp hb).2
    exact ⟨some (i,j),rfl⟩
  have x : skip v e = 0 := by
    have h : ¬ ∃ i, raw v i = a := fun k => out ((listed v a).mpr ⟨le,k⟩)
    rw [skip,he,event_false (not_not.mpr ⟨le,h⟩)]
  have z := (best_le (skip v) e).trans_eq x
  have t : (support (fallback v)).card ≤ r ∧ ¬ ∃ i, raw v i = fallback v := by
    by_contra h
    change event (¬ ((support (fallback v)).card ≤ r ∧ ¬ ∃ i, raw v i = fallback v)) ≤ 0 at z
    rw [event_true h] at z
    norm_num at z
  exact ⟨t.1,fun k => t.2 ((listed _ _).mp k).2⟩

def clean (r : ℕ) (s : Word n) := if (support s).card ≤ r then s else (cube n).dc
def entry (v : Fin J → Round n r ε) (i : Option (Slot n r J ε)) :=
  clean r (i.elim (fallback v) (raw v))
def choice (signed : Bool) (v : Fin J → Round n r ε) (i : Choices n r J ε) :=
  parity signed i.2 (entry v i.1)

theorem candidate_short (v : Fin J → Round n r ε) (i : Option (Slot n r J ε)) :
    (support (entry v i)).card ≤ r := by
  unfold entry clean
  split
  · assumption
  · simp [support,cube,Walsh.power,bit]

theorem count_eq (n r J : ℕ) (ε : ℝ) :
    Fintype.card (Choices n r J ε) = 2*count n ε r J := by
  simp [Choices,Slot,count,Word,Fintype.card_fun,mul_comm]

theorem competitive (signed b : Bool) (s : Word n) (hs : (support s).card ≤ r) (he : 0 < ε)
    (y : Score (Word n)) (v : Fin J → Round n r ε) (ok : ¬ missing r (ε/2) y.val (pool v)) :
    ∃ i, risk y.val (choice signed v i).val ≤ risk y.val (parity signed b s).val + ε/2 := by
  by_cases h : s ∈ pool v
  · obtain ⟨i,e⟩ := ((listed v s).mp h).2
    refine ⟨(some i,b),?_⟩
    simp only [choice,entry,Option.elim_some,e,clean,if_pos hs]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨(none,b),?_⟩
  have low (s : Word n) (hs : (support s).card ≤ r) (ho : s ∉ pool v) :
      |risk y.val (parity signed b s).val - 1/2| ≤ ε/4 := by
    have h1 : |(cube n).hat y.val s| < ε/2 := lt_of_not_ge fun h1 => ok ⟨s,hs,h1,ho⟩
    rw [offset]; linarith
  obtain ⟨le,no⟩ := fallback_ok v hs h
  simp only [choice,entry,Option.elim_none,clean,if_pos le]
  linarith [(abs_le.mp (low _ hs h)).1,(abs_le.mp (low _ le no)).2]

def train (signed : Bool) (y : Score (Word n)) (r : ℕ) (ε : ℝ)
    (m J N : ℕ) [NeZero m] : Law (Hyp (Word n)) :=
  ((draw y r ε m).iid J).bind fun v =>
    ((examples y).iid N).map (select (choice signed v))

theorem proper (signed : Bool) (v : Fin J → Round n r ε) (z : Fin N → Word n × Bool) :
    ∃ s b, (support s).card ≤ r ∧ select (choice signed v) z = parity signed b s := by
  let i := best (fun i => Law.sampleAvg (loss (choice signed v i)) z)
  exact ⟨entry v i.1,i.2,candidate_short v i.1,rfl⟩

/-- Corollary 7.2. Compare against any allowed parity, in particular a
minimizer. The unsigned case maps both sign choices to the same parity. -/
theorem learn_parities (signed b : Bool) (s : Word n) (hs : (support s).card ≤ r)
    (y : Score (Word n)) (he : 0 < ε) [NeZero m] [NeZero N] (hm : 32 ≤ ε*m)
    (trials : (1/4:ℝ)^J ≤ δ/2)
    (sample : 4*count n ε r J*exp (-2*N*(ε/4)^2) ≤ δ/2) :
    (train signed y r ε m J N).prob (fun h =>
      risk y.val (parity signed b s).val + ε < risk y.val h.val) ≤ δ := by
  let μ := draw y r ε m
  let bad := fun v => missing r (ε/2) y.val (found (r := r) (ε := ε) v)
  have hb : (μ.iid J).prob (fun v => missing r (ε/2) y.val (pool v)) ≤ δ/2 := by
    refine le_trans ?_ (((μ.all_iid bad J).le.trans (pow_le_pow_left₀
      (μ.prob_nonneg _) (single_list y r he hm) J)).trans trials)
    apply Law.prob_mono
    rintro v ⟨t,ht,hh,ho⟩ i
    exact ⟨t,ht,hh,fun h => ho (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
  rw [train,Law.prob,Law.avg_bind,show δ = δ/2 + 1*(δ/2) by ring]
  have hd : 0 ≤ δ/2 := (by positivity : (0:ℝ) ≤ (1/4:ℝ)^J).trans trials
  apply (μ.iid J).on_success (p := fun v => ¬missing r (ε/2) y.val (pool v))
    hd zero_le_one
  · intro v ok
    obtain ⟨i,hi⟩ := competitive signed b s hs he y v ok
    have hv := select_bound (choice signed v) y (by positivity : 0 ≤ ε/4) N i
    rw [Law.avg_map]
    refine le_trans ?_ (hv.trans (le_trans ?_ sample))
    · apply Law.prob_mono
      intro z hz; linarith
    · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [count_eq,Nat.cast_mul,Nat.cast_ofNat]
      linarith
  · exact fun _ => Law.le _ fun _ => by split <;> norm_num
  · simpa using hb

end DNF.Parity

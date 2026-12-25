import DNF.Recovery

/-! Listing small subsets by testing a randomly restricted residual. A
single bucket trial suffices on each restriction; the restrictions are
repeated independently. -/
noncomputable section
open Finset Real
namespace DNF.Local
open Restriction Description Bucket Walsh
variable {n k t b r : ℕ} {T R : Names n} {f : Word n → ℝ} {θ ξ : ℝ}

abbrev Paint (n b : ℕ) := Fin n → Fin b
variable [NeZero b]
def free (c : Paint n b) := univ.filter fun i => c i = 0

theorem isolate (hb : 2*k ≤ b) (h : T.card ≤ k) (hr : R ∈ small T t) :
    1/(2*(b:ℝ)^t) ≤ (uniform (Paint n b)).prob (fun c => T ∩ free c = R) := by
  obtain ⟨sub,hc⟩ := mem_small.mp hr
  let P := fun i (a : Fin b) => (i ∈ T ∧ a = 0) ↔ i ∈ R
  let p : ℝ := 1/b
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have pp : 0 < p := by unfold p; positivity
  have kp : (k:ℝ)*p ≤ 1/2 := by
    rw [show p = 1/b from rfl,← mul_div_assoc,mul_one,div_le_div_iff₀ bp (by norm_num)]
    linarith [show 2*(k:ℝ) ≤ b by exact_mod_cast hb]
  have one : p ≤ 1 := (div_le_one bp).mpr (by exact_mod_cast NeZero.pos b)
  have z : (uniform (Fin b)).prob (· = 0) = p := by
    simp only [prob_event,uniform]
    rw [sum_eq_single_of_mem (0 : Fin b) (mem_univ _)]
    · simp [p]
    · intro a _ ha; exact event_false ha
  have each (i : Fin n) : (uniform (Fin b)).avg (fun a => event (P i a)) =
      if i ∈ T then (if i ∈ R then p else 1-p) else 1 := by
    by_cases hi : i ∈ T
    · by_cases hj : i ∈ R
      · simpa [P,hi,hj] using (show (uniform (Fin b)).avg (fun a => event (a = 0)) = p from z)
      · have he := (uniform (Fin b)).prob_not (· = 0)
        rw [z,prob_event] at he
        simpa [P,hi,hj] using he
    · have hj : i ∉ R := fun h => hi (sub h)
      simp [P,hi,hj,Law.const]
  have e : (fun c : Paint n b => T ∩ free c = R) = fun c => ∀ i, P i (c i) := by
    funext c; apply propext; simp [Finset.ext_iff,P,free]
  rw [e,prob_event]
  simp_rw [← prod_event,uniform_pi (fun i a => event (P i a)),each]
  rw [prod_ite_mem,univ_inter,← prod_sdiff sub]
  have e1 : (∏ i ∈ T \ R, if i ∈ R then p else 1-p) = (1-p)^(T \ R).card := by
    rw [← prod_const]
    exact prod_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
  have e2 : (∏ i ∈ R, if i ∈ R then p else 1-p) = p^R.card := by
    rw [← prod_const]; exact prod_congr rfl fun _ hi => if_pos hi
  rw [e1,e2]
  have a : 1/2 ≤ (1-p)^(T \ R).card := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -p) (by linarith) _)
    have le : ((T \ R).card:ℝ) ≤ k := by exact_mod_cast (card_le_card sdiff_subset).trans h
    linarith [mul_le_mul_of_nonneg_right le pp.le]
  refine le_trans ?_ (mul_le_mul a (pow_le_pow_of_le_one pp.le one hc)
    (pow_nonneg pp.le t) (by linarith))
  simp [p,div_pow,div_eq_mul_inv,mul_comm]

abbrev Trial (P : Plan n) (b : ℕ) := Paint n b × Word n × Tape P
variable (P : Plan n)

def point (u : Trial P b) (i : Position P) :=
  maskBit (free u.1) (query P u.2.2 i) u.2.1

theorem uniform_point (i : Position P) (g : Word n → ℝ) :
    (uniform (Trial P b)).avg (fun u => g (point P u i)) = (uniform _).avg g := by
  rw [uniform_prod]
  apply Eq.trans _ (Law.const (uniform (Paint n b)) _)
  apply Law.congr
  intro c
  rw [uniform_prod,← uniform_mask (free c) g]
  exact Law.congr _ fun z => query_uniform P i (fun x => g (maskBit (free c) x z))

def listed (t : ℕ) (f : Word n → ℝ) (u : Trial P b) :=
  once P t (slice (free u.1) u.2.1 f) u.2.2

omit [NeZero b] in
private theorem detected (sz : Sized P t θ) (ht : 0 < θ) (hf : Bounded f)
    (hr : R ∈ small T t) (hm : 2*θ^2 ≤ mass T R f)
    {I : Names n} (hi : T ∩ I = R) :
    θ^2/2 ≤ (uniform (Word n × Tape P)).prob
      (fun z => freq R ∈ once P t (slice I z.1 f) z.2) := by
  have sub : terms T R ⊆ band I R := by
    intro s hs
    obtain ⟨a,c⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _,Subset.antisymm
      ((inter_subset_inter_right a).trans (le_of_eq hi))
      (subset_inter c (by rw [← hi]; exact inter_subset_right))⟩
  have e := hm.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [← slice_square] at e
  rw [prob_event,uniform_prod]
  suffices h : 2*θ^2 ≤ θ^2+2*(uniform (Word n)).avg (fun z => (uniform (Tape P)).prob
      (fun v => freq R ∈ once P t (slice I z f) v)) by
    simp only [prob_event] at h; linarith
  refine e.trans ?_
  rw [← Law.scale,← (uniform (Word n)).const (θ^2),← Law.add]
  apply Law.mono
  intro z
  have bd : Bounded (slice I z f) := fun _ => hf _
  rw [← sq_abs]
  by_cases h : θ ≤ |(cube n).hat (slice I z f) (freq R)|
  · have h1 := single P sz ht (s := freq R) (by simpa using (mem_small.mp hr).2) bd h
    have h2 := ((cube n).hat_bound (slice I z f) (freq R)).trans (Law.le _ bd)
    rw [show (fun v => freq R ∉ once P t (slice I z f) v) =
      (fun v => ¬freq R ∈ once P t (slice I z f) v) by rfl,Law.prob_not] at h1
    linarith [pow_le_one₀ (abs_nonneg _) h2 (n := 2),sq_nonneg θ]
  · exact (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Law.prob_nonneg _ _)))

def chance (b t : ℕ) (θ : ℝ) := 1/(2*(b:ℝ)^t)*(θ^2/2)

theorem hit (sz : Sized P t θ) (ht : 0 < θ) (hf : Bounded f) (hb : 2*k ≤ b)
    (h : T.card ≤ k) (hr : R ∈ small T t) (hm : 2*θ^2 ≤ mass T R f) :
    chance b t θ ≤ (uniform (Trial P b)).prob (fun u => freq R ∈ listed P t f u) := by
  refine (mul_le_mul_of_nonneg_right (isolate hb h hr) (by positivity : 0 ≤ θ^2/2)).trans ?_
  rw [prob_event,prob_event,uniform_prod,← Law.mul]
  apply Law.mono
  intro c
  by_cases hi : T ∩ free c = R
  · rw [event_true hi,one_mul]
    simp only [listed]
    exact detected P sz ht hf hr hm hi
  · rw [event_false hi,zero_mul]; exact Law.ge _ fun _ => event_nonneg _

def tries (b k t : ℕ) (θ ξ : ℝ) :=
  ⌈Update.logCount ((k+1:ℝ)^t/ξ) / chance b t θ⌉₊ + 1

def sites (u : Fin r → Trial P b) (i : Fin r × Position P) := point P (u i.1) i.2
def entry (u : Fin r → Trial P b) (y : Fin r × Position P → ℝ) (j : Fin r × Word P.l) :=
  support (attempt P.addr (u j.1).2.2.1 (fun i z => y (j.1,i,z)) j.2)

def found (u : Fin r → Trial P b) (y : Fin r × Position P → ℝ) := univ.image (entry P u y)

theorem listed_all (sz : Sized P t θ) (ht : 0 < θ) (hξ : 0 < ξ) (hf : Bounded f)
    (hb : 2*k ≤ b) (h : T.card ≤ k) :
    (uniform (Fin (tries b k t θ ξ) → Trial P b)).prob (fun u =>
      ¬Covers (found P u (f ∘ sites P u)) T t f (2*θ^2)) ≤ ξ := by
  let r := tries b k t θ ξ
  let A := (small T t).filter fun R => 2*θ^2 ≤ mass T R f
  let bad := fun R (u : Fin r → Trial P b) => ∀ i, freq R ∉ listed P t f (u i)
  have bound (R) (hr : R ∈ A) : (uniform _).prob (bad R) ≤ exp (-(r:ℝ)*chance b t θ) := by
    obtain ⟨hr,hm⟩ := mem_filter.mp hr
    rw [show -(r:ℝ)*chance b t θ = (r:ℝ)*(-chance b t θ) by ring,exp_nat_mul]
    unfold bad
    rw [uniform_all (fun u => freq R ∉ listed P t f u)]
    apply pow_le_pow_left₀ (Law.prob_nonneg _ _)
    refine le_trans ?_ (one_sub_le_exp_neg _)
    rw [Law.prob_not]
    exact sub_le_sub_left (hit P sz ht hf hb h hr hm) _
  refine le_trans ?_ (((uniform _).union_finite A bad bound).trans ?_)
  · apply Law.prob_mono
    intro u miss
    unfold Covers at miss
    push_neg at miss
    obtain ⟨R,hr,hm,ne⟩ := miss
    refine ⟨R,mem_filter.mpr ⟨hr,hm⟩,fun i hi => ne ?_⟩
    obtain ⟨a,_,ha⟩ := mem_image.mp (mem_filter.mp hi).1
    exact mem_image.mpr ⟨(i,a),mem_univ _,(congrArg support ha).trans (support_freq _)⟩
  · have hk : (A.card:ℝ) ≤ (k+1:ℝ)^t := by
      exact_mod_cast (card_filter_le _ _).trans (small_count h t)
    refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
    have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hp : 0 < chance b t θ := by unfold chance; positivity
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm ξ,
      ← div_le_iff₀ hξ,← log_le_iff_le_exp (by positivity)]
    exact (Update.le_logCount (by positivity)).trans
      ((div_le_iff₀ hp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))))

end DNF.Local

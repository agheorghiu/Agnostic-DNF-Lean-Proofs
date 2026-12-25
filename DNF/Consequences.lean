import DNF.Shifts
import DNF.Restrictions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Appendix B: access only to large coefficients, and the distinction
between approximating the value of a sign and representing it by a threshold. -/
noncomputable section
open Finset Real Filter Topology
namespace DNF.Tribes
variable {n t m w r : ℕ}

def term (x : Bits w) := event (∀ j, x j = true)
def score (x : Input t m w r) :=
  (∑ i : Fin t, ∑ j : Fin m, term (x.1 i j)) - 1/2

theorem threshold_eq (x : Input t m w r) : sgn (score x) = comparator x := by
  by_cases h : ∃ i j, ∀ k, x.1 i j k = true
  · rw [(accepts x).mpr h]
    obtain ⟨i,j,hit⟩ := h
    have a : 1 ≤ ∑ i : Fin t, ∑ j : Fin m, term (x.1 i j) := by
      rw [← event_true hit]
      exact (single_le_sum (f := fun j => term (x.1 i j)) (fun _ _ => event_nonneg _)
        (mem_univ j)).trans (single_le_sum (f := fun i => ∑ j : Fin m, term (x.1 i j))
          (fun _ _ => sum_nonneg fun _ _ => event_nonneg _) (mem_univ i))
    exact if_pos (show 0 ≤ score x by unfold score; linarith)
  · have v := (comparator_sign x).resolve_left (mt (accepts x).mp h)
    have z (i j) : term (x.1 i j) = 0 := event_false (fun p => h ⟨i,j,p⟩)
    norm_num [sgn,score,z,v]

def embed (r : ℕ) (i : Fin t) (j : Fin m) (s : Bits w) : Input t m w r :=
  (fun a b => if i = a then (if j = b then s else (Walsh.cube w).dc)
    else (Walsh.cube w).dc, (Walsh.cube r).dc)

theorem embedded (i : Fin t) (j : Fin m) (s : Bits w) (x : Input t m w r) :
    (basis t m w r).χ (embed r i j s) x = (Walsh.cube w).χ s (x.1 i j) := by
  change (∏ a, ∏ b, (Walsh.cube w).χ _ (x.1 a b)) * (Walsh.cube r).χ _ x.2 = _
  rw [show (embed r i j s).2 = (Walsh.cube r).dc from rfl,Walsh.one,mul_one,
    prod_eq_single_of_mem i (mem_univ _)]
  · rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp [embed]
    · intro b _ h; simp [embed,Ne.symm h,Walsh.one]
  · intro a _ h; simp [embed,Ne.symm h,Walsh.one]

theorem term_zero (i : Fin t) (j : Fin m) (s : Input t m w r)
    (hs : ∀ z, embed r i j z ≠ s) :
    (basis t m w r).hat (fun x => term (x.1 i j)) s = 0 := by
  let W := basis t m w r
  have e (x : Input t m w r) :
      term (x.1 i j) = ∑ z, (Walsh.cube w).hat term z * W.χ (embed r i j z) x := by
    simp only [W,embedded,Walsh.inverse]
  change corr _ (W.χ s) = _
  have h (z) : corr (W.χ (embed r i j z)) (W.χ s) = 0 := by rw [W.orth,if_neg (hs z)]
  calc
    _ = ∑ z, (Walsh.cube w).hat term z * corr (W.χ (embed r i j z)) (W.χ s) := by
      simp only [corr,e,sum_mul,mul_assoc,Law.sum,Law.scale]
    _ = 0 := by simp [h]

theorem sparse_score (t m w r : ℕ) :
    ((basis t m w r).supp score).card ≤ 1+t*m*2^w := by
  let W := basis t m w r
  let E (u : (Fin t × Fin m) × Bits w) := embed r u.1.1 u.1.2 u.2
  have sub : W.supp score ⊆ insert W.dc (univ.image E) := by
    intro s hs
    by_contra h
    obtain ⟨ne,absent⟩ := not_or.mp (mt mem_insert.mpr h)
    have e (i j) : W.hat (fun x => term (x.1 i j)) s = 0 :=
      term_zero i j s (fun z hz => absent (mem_image.mpr ⟨((i,j),z),mem_univ _,hz⟩))
    have a : W.hat (fun _ => 1) s = 0 := by rw [W.hat_one,if_neg (Ne.symm ne)]
    apply (mem_filter.mp hs).2
    calc
      _ = (∑ i : Fin t, ∑ j : Fin m, W.hat (fun x => term (x.1 i j)) s) -
          (1/2)*W.hat (fun _ => 1) s := by
        simp only [Walsh.hat,corr,score,sub_mul,sum_mul,Law.sub,Law.sum,Law.scale,one_mul]
      _ = 0 := by simp [a,e]
  refine (card_le_card sub).trans ((card_insert_le _ _).trans
    ((Nat.add_le_add_right card_image_le 1).trans ?_))
  simp [Bits,Fintype.card_fun,add_comm]

theorem classification (hn : t*m*w+r = n) (hw : 1 ≤ w) (hp : t*2^w*w ≤ n) :
    ∃ f : Input t m w r → ℝ, (∀ x, sgn (f x) = comparator x) ∧
      ((basis t m w r).supp f).card ≤ 1+n^2 := by
  refine ⟨score,threshold_eq,(sparse_score _ _ _ _).trans (Nat.add_le_add_left ?_ 1)⟩
  have a : m ≤ n ∨ t = 0 := by
    by_cases h : t = 0
    · exact .inr h
    have := Nat.le_mul_of_pos_left m (by omega : 0 < t)
    have := Nat.le_mul_of_pos_right (t*m) hw
    exact .inl (by omega)
  rcases a with a|a
  · rw [mul_right_comm,sq]
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ hw).trans hp) a
  · simp [a]

def chance (n : ℕ) := (n:ℝ)^(-(1/64:ℝ))

theorem hidden_labels (a : ℝ) :
    Tendsto chance atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ t m w r : ℕ, t*m*w+r = n ∧ t*m ≤ n ∧ 1 ≤ w ∧
      (∀ τ : ℝ, (2*p w)^t < τ → ∀ z : Input t m w r,
        (basis t m w r).heavy (fun x => labels ((shift t m w r).add x z)) τ = ∅) ∧
      (∀ μ : Law (Hyp (Input t m w r)), (uniform _).avg (fun z => μ.prob (fun h =>
        risk (fun x => labels ((shift t m w r).add x z)) h.val ≤
        risk (fun x => labels ((shift t m w r).add x z))
          (fun x => comparator ((shift t m w r).add x z)) + ε)) ≤ chance n) ∧
      ∃ f : Input t m w r → ℝ, (∀ x, sgn (f x) = comparator x) ∧
        ((basis t m w r).supp f).card ≤ 1+n^2 := by
  obtain ⟨N,h⟩ := parameters a
  refine ⟨(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/64)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)),N+1,fun n hn ε he hu => ?_⟩
  obtain ⟨w,t,hw,sz,ht,lim⟩ := h n (by omega) ε he hu
  obtain ⟨m,hm,hq,hq',bal⟩ := balance hw
  have nd : t*m*w ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans sz
  let r := n-t*m*w
  have eq : t*m*w+r = n := by unfold r; omega
  refine ⟨t,m,w,r,eq,(Nat.le_mul_of_pos_right _ hw).trans nd,hw,?_,?_,classification eq hw sz⟩
  · intro τ hτ z
    ext s
    refine iff_of_false ?_ (by simp)
    intro hs
    have k := (mem_filter.mp hs).2
    rw [(shift _ _ _ _).hat_add,abs_mul,Walsh.unit,mul_one] at k
    exact (not_le_of_gt hτ) (k.trans (labels_hat bal s))
  · intro μ
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : (0:ℝ) < n := by linarith
    have hε := (rpow_pos_of_pos hp (-a)).trans_le he
    have hc : 4*ε ≤ corr (comparator : Input t m w r → ℝ) labels := by
      rw [labels_corr]
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hq t,
        pow_le_pow_left₀ (by linarith : 0 ≤ 2*q w m-1) (by linarith : 2*q w m-1 ≤ q w m) t]
    refine ((shift t m w r).hidden hε (labels_hat bal) hc μ).trans ?_
    have ha : 1 ≤ logb 2 (1/ε) := by
      conv_lhs => rw [← logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
      exact logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
    have hl : (2*p w)^t ≤ ε * chance n := by
      rw [chance,rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn'
        (show (1:ℝ)/64 ≤ logb 2 (1/ε)/64 by linarith)) (by unfold p; positivity)).trans lim
    have low : 0 ≤ chance n := by unfold chance; positivity
    have le : chance n ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (by unfold p; positivity) hl 2).trans ?_
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show chance n^2 ≤ 4*chance n by nlinarith) (sq_nonneg ε)]

end DNF.Tribes

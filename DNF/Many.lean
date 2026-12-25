import DNF.Expansion

/-! Exact representations after successive layer removals. The same
induction is used with a different branch factor for the Fourier norm. -/
noncomputable section
open Finset
namespace DNF.Circuit
open Switch Restriction
variable {n m t w d : ℕ} {p q : Rate} {f : Pred n} {B z : ℝ}

def after (A : Pred n → ℝ) (q : Rate) (f : Pred n) :=
  (q.coin n).avg fun s => A (f ∘ complete s)

theorem after_all (A : Pred n → ℝ) (f : Pred n) : after A Rate.all f = A f :=
  Rate.unchanged _

theorem after_times (A : Pred n → ℝ) (p q : Rate) (f : Pred n) :
    after A (p.times q) f = (p.coin n).avg fun r => after A q (f ∘ complete r) := by
  simp only [after,Rate.combine,Function.comp_def,complete_overlay]

def Branch (A : Pred n → ℝ) (z : ℝ) :=
  ∀ (f : Pred n) (r : Mask n) (i : Fin n), r i = none →
    A (f ∘ complete r) ≤ z/2 * (A (f ∘ complete (put r i true)) +
      A (f ∘ complete (put r i false)))

theorem charge {A : Pred n → ℝ} (branch : Branch A z) (hz : 1 ≤ z) (hB : 0 ≤ B)
    {P : Mask n → Prop} {r : Mask n} (h : Tree P r d)
    (leaf : ∀ s, P s → A (f ∘ complete s) ≤ B) :
    A (f ∘ complete r) ≤ z^d * B := by
  induction h with
  | leaf h => exact (leaf _ h).trans (le_mul_of_one_le_left hB (one_le_pow₀ hz))
  | @query r d i hi _ ih =>
    refine (branch f r i hi).trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left (add_le_add (ih true) (ih false))
      (by linarith : 0 ≤ z/2)).trans_eq (by ring)

theorem remove_layer {A : Pred n → ℝ} {K : ℝ} (branch : Branch (after A q) z)
    (hz : 1 ≤ z) (hB : 0 ≤ B) (leaf : ∀ g : Pred n, Layered m w d g → after A q g ≤ B)
    (moment : ∀ C : Family n m, Width C t →
      (p.coin n).avg (fun r => z ^ depth C w r) ≤ K)
    (h : Layered m t (d+1) f) : after A (p.times q) f ≤ K*B := by
  obtain ⟨C,b,U,hw,e⟩ := h
  rw [after_times]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moment C hw) hB)
  rw [← Law.mul]
  exact Law.mono _ fun r => charge branch hz hB (depth_spec C w r)
    fun s hs => leaf _ (collapse b U e hs)

def count (hw : 1 ≤ w) (f : Pred n) : ℝ := price hw f

theorem count_branch (hw : 1 ≤ w) (q : Rate) : Branch (after (count (n := n) hw) q) 2 := by
  intro f r i hi
  norm_num only [show (2:ℝ)/2 = 1 by norm_num, one_mul]
  unfold after
  rw [← Law.add]
  apply Law.mono
  intro s
  unfold count
  exact_mod_cast branch_cost hw f hi s

theorem log_pos (hm : 1 ≤ m) : 1 ≤ residualDepth m :=
  Nat.clog_pos (by decide) (by omega)

def factor (m : ℕ) : ℝ := 1+4*m

theorem count_layers (hm : 1 ≤ m) (small : 512*q.val*residualDepth m ≤ 1)
    (h : Layered m (residualDepth m) d f) :
    after (count (log_pos hm)) (q.power d) f ≤ 2*factor m^d := by
  induction d generalizing f with
  | zero =>
    have he : q.power 0 = Rate.all := by simp [Rate.power,Rate.all]
    rw [he,after_all,pow_zero,mul_one,count]
    exact_mod_cast simple_cost (log_pos hm) (bottom h)
  | succ d ih =>
    rw [Rate.power_succ, pow_succ',mul_left_comm]
    exact remove_layer (count_branch _ _) (by norm_num) (by unfold factor; positivity)
      (fun g hg => ih hg) (fun _ hw => leaves hm (log_pos hm) small hw) h

theorem price_bound (hm : 1 ≤ m) (ht : 1 ≤ t) (hp : 512*p.val*t ≤ 1)
    (hq : 512*q.val*residualDepth m ≤ 1) (h : Layered m t (d+1) f) :
    after (count (log_pos hm)) (p.times (q.power d)) f ≤ 2*factor m^(d+1) := by
  rw [pow_succ',mul_left_comm]
  exact remove_layer (count_branch _ _) (by norm_num) (by unfold factor; positivity)
    (fun _ h => count_layers hm hq h) (fun _ hw => leaves hm ht hp hw) h

/-- An exact signed sum. With a dummy layer just above the literals
`t = 1` and `d = h - 2`. `m` bounds the positions on each upper layer. -/
theorem many (hm : 1 ≤ m) (ht : 1 ≤ t) (hp : 512*p.val*t ≤ 1)
    (hq : 512*q.val*residualDepth m ≤ 1) (h : Layered m t (d+1) f) :
    Before (p.times (q.power d)) (residualDepth m) (bit f) (2*factor m^(d+1)) 0 := by
  have point (r : Mask n) : ∃ e : Rep (Narrow (residualDepth m+1)) (bit f ∘ complete r),
      e.weight = count (log_pos hm) (f ∘ complete r) ∧ e.err = 0 := by
    obtain ⟨L,hv,hl⟩ := achieve (log_pos hm) (f ∘ complete r)
    rw [count,← hl]
    exact exact_rep L hv
  choose e he hz using point
  exact ⟨e,by simp_rw [he]; exact price_bound hm ht hp hq h,
    by simp [hz,l1,Law.const]⟩

end DNF.Circuit

import DNF.Layers
import DNF.Moments
import DNF.Grid

/-! Restricting all the gates one at a time, with a failure allowance.
All gates and summands in a round receive the same random restriction. -/
noncomputable section
open Finset
namespace DNF
open Switch Restriction

/-- The representation hypothesis (8.1), allowing the expansion to be
chosen separately on each mask. `w` is inclusive. -/
def Before {n : ℕ} (p : Rate) (w : ℕ) (f : Word n → ℝ) (M ξ : ℝ) :=
  ∃ r : ∀ s, Rep (Narrow (w+1)) (f ∘ complete s),
    (p.coin n).avg (fun s => (r s).weight) ≤ M ∧
    (p.coin n).avg (fun s => l1 (r s).err) ≤ ξ

namespace Circuit
variable {n m d w t : ℕ} {p : Rate} {f : Pred n}

theorem single_ready (hw : 1 ≤ w) (small : 512*p.val*w ≤ 1)
    {C : Family n m} (width : Width C w) :
    (p.coin n).prob (fun r => ¬Ready C w r) ≤ (m:ℝ)*(1/8:ℝ)^(w-1) := by
  let fail := fun (i : Fin m) r => w-1 < depth (fun _ : Fin 1 => C i) 1 r
  have h (i : Fin m) : (p.coin n).prob (fail i) ≤ (1/8:ℝ)^(w-1) := by
    simpa [fail] using tail (C := fun _ : Fin 1 => C i) (a := 1)
      le_rfl hw (by decide) small (fun _ => width i) (w-1)
  refine le_trans ?_ (((p.coin n).union_bound fail).trans ?_)
  · apply Law.prob_mono
    intro r bad
    by_contra! ok
    apply bad
    intro i
    have hi := depth_spec (fun _ : Fin 1 => C i) 1 r
    apply (hi.bind (fun _ h => h 0)).weaken
    have : depth (fun _ : Fin 1 => C i) 1 r ≤ w-1 := le_of_not_gt (ok i)
    omega
  · simpa using sum_le_card_nsmul univ (fun i => (p.coin n).prob (fail i))
      ((1/8:ℝ)^(w-1)) (fun i _ => h i)

theorem surviving (hw : 1 ≤ w) (small : 512*p.val*w ≤ 1) (h : Layered m w d f) :
    ((p.power d).coin n).prob (fun r => ¬Simple w (f ∘ complete r)) ≤
      (d:ℝ)*(m*((1/8:ℝ)^(w-1))) := by
  induction d generalizing f with
  | zero =>
    have he : p.power 0 = Rate.all := by simp [Rate.power,Rate.all]
    have h0 : Simple w (f ∘ complete blank) := bottom h
    rw [he,prob_event,Rate.unchanged,event_false (not_not.mpr h0),Nat.cast_zero,zero_mul]
  | succ d ih =>
    obtain ⟨C,b,U,width,e⟩ := h
    rw [Rate.power_succ,prob_event,Rate.combine,Nat.cast_succ,add_mul]
    apply (p.coin n).on_success (p := Ready C w) (by positivity) zero_le_one _ _
      (single_ready hw small width)
    · intro r hr
      have k := ih (collapse b U e hr)
      rw [prob_event] at k
      simpa only [Function.comp_def,complete_overlay] using k
    · exact fun _ => Law.le _ fun _ => event_le _

theorem narrow_one : Narrow (w+1) (fun _ : Word n => 1) := ⟨[],by simp,rfl⟩

def empty (Q : (Word n → ℝ) → Prop) (g : Word n → ℝ) : Rep Q g :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,g,by simp⟩

theorem simple_rep (h : Simple w f) :
    ∃ r : Rep (Narrow (w+1)) (signed f), r.weight ≤ 3 ∧ r.err = 0 := by
  obtain ⟨b,hb⟩ := h
  let q := fun x => f x ↔ b = true
  let z : ℝ := if b then 1 else -1
  let c := fun i : Fin 2 => if i = 0 then -z else 2*z
  let g := fun i : Fin 2 => if i = 0 then (fun _ : Word n => (1:ℝ)) else bit q
  have ok (i) : Narrow (w+1) (g i) := by
    unfold g; split
    · exact narrow_one
    · exact clauses_bit hb
  have eq (x) : signed f x = (∑ i, c i * g i x) + (0 : Word n → ℝ) x := by
    cases b <;> by_cases hx : f x <;>
      norm_num [Fin.sum_univ_two,signed,bit,q,c,g,z,hx]
  refine ⟨⟨2,c,g,ok,0,eq⟩,?_,rfl⟩
  change (∑ i : Fin 2, |c i|) ≤ 3
  rw [Fin.sum_univ_two]
  cases b <;> norm_num [c,z]

theorem simple_before {ξ : ℝ}
    (h : (p.coin n).prob (fun r => ¬Simple w (f ∘ complete r)) ≤ ξ) :
    Before p w (signed f) 3 ξ := by
  have point (r : Mask n) : ∃ e : Rep (Narrow (w+1)) (signed f ∘ complete r),
      e.weight ≤ 3 ∧ l1 e.err ≤ event (¬Simple w (f ∘ complete r)) := by
    by_cases hs : Simple w (f ∘ complete r)
    · obtain ⟨e,he,h0⟩ := simple_rep hs
      exact ⟨e,he,by simp [h0,l1,Law.const,hs]⟩
    · have empty_sum (g : Fin 0 → ℝ) : ∑ i, |g i| ≤ 3 := by norm_num
      refine ⟨empty _ _,empty_sum _,?_⟩
      rw [event_true hs]
      exact Law.le _ fun x => (is_sign f).bounded _
  choose e hw he using point
  exact ⟨e,Law.le _ hw,((p.coin n).mono he).trans h⟩

/-- One surviving formula, for `d = h - 2`. In particular the case `d=0`
covers both polarities without any preliminary restriction. -/
theorem one (hw : 1 ≤ w) (small : 512*p.val*w ≤ 1) (h : Layered m w d f) :
    Before (p.power d) w (signed f) 3 (d*(m*((1/8:ℝ)^(w-1)))) :=
  simple_before (surviving hw small h)

theorem dnf_before (h : Simple w f) : Before Rate.all w (signed f) 3 0 := by
  apply simple_before
  have h0 : Simple w (f ∘ complete blank) := h
  rw [prob_event,Rate.unchanged,event_false (not_not.mpr h0)]

end Circuit
end DNF

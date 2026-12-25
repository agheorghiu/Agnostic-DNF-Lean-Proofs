import DNF.Circuits
import DNF.Script

/-! Every intermediate region of a valid description is a width-bounded
CNF. The final disjoint approximation uses the literal count of the
scripts, including the cost of writing the first-hit patterns. -/
noncomputable section
open Finset
namespace DNF.Naming
open Circuit Restriction Description
variable {n D k a u : ℕ} {O : Order n D} {F : Region n} {J : Names n}

theorem Script.clauses (hd : 1 ≤ D) (h : Script O a F J) : Clauses D F := by
  induction h with
  | start => exact ⟨[],by simp,by simp [satisfies]⟩
  | forbid h T _ hi ih =>
    apply from_certificates
    intro x hx
    by_cases hT : T.holds x
    · exact ⟨T,hi,hT,fun _ hy e => e.2 hy⟩
    obtain ⟨S,le,hs,fail⟩ := cert_of_clauses ih x (fun e => hx ⟨e,hT⟩)
    exact ⟨S,le,hs,fun y hy e => fail y hy e.1⟩
  | @hit a F J h i ih =>
    apply from_certificates
    intro x hx
    by_cases hF : F x
    · by_cases hi : ((O F J).item i).holds x
      · have prev : ¬∀ j < i, ¬((O F J).item j).holds x := fun e => hx ⟨hF,hi,e⟩
        push_neg at prev
        obtain ⟨j,lt,hj⟩ := prev
        exact ⟨_,((O F J).valid j).2.2.1,hj,fun _ hy e => e.2.2 j lt hy⟩
      obtain ⟨S,le,hs,fail⟩ := cert_of_clauses (holds_clauses (some ((O F J).item i))) x hi
      exact ⟨S,le.trans hd,hs,fun y hy e => fail y hy e.2.1⟩
    obtain ⟨S,le,hs,fail⟩ := cert_of_clauses ih x hF
    exact ⟨S,le,hs,fun y hy e => fail y hy e.1⟩

theorem Short.region {Q : Region n} (hd : 1 ≤ D) (h : Short O k Q) :
    Clauses D Q ∧ ∃ J : Names n, J.card ≤ k ∧ onVars Q J := by
  obtain ⟨a,F,J,h,le,rfl⟩ := h
  refine ⟨from_certificates ?_,J,h.scope.2.trans le,(O F J).stop_local h.scope.1⟩
  intro x hx
  by_cases hF : F x
  · have someHit : ¬∀ i, ¬((O F J).item i).holds x := fun e => hx ⟨hF,e⟩
    push_neg at someHit
    obtain ⟨i,hi⟩ := someHit
    exact ⟨_,((O F J).valid i).2.2.1,hi,fun _ hy e => e.2 i hy⟩
  obtain ⟨S,hw,hs,fail⟩ := cert_of_clauses (h.clauses hd) x hF
  exact ⟨S,hw,hs,fun y hy e => fail y hy e.1⟩

theorem describe (O : Order n D) (hd : 1 ≤ D) (hu : 16*D ≤ u)
    (C : List (Pattern n)) (hw : ∀ T ∈ C, T.vars.card ≤ D) :
    let k := lengthBound D u
    ∃ (m : ℕ) (Q : Fin m → Region n), m ≤ 2^u ∧
    (∀ i, Short O k (Q i) ∧ Clauses D (Q i) ∧ ∃ J : Names n, J.card ≤ k ∧ onVars (Q i) J) ∧
    (∀ i j x, Q i x → Q j x → i = j) ∧
    (∀ x, ∑ i, event (Q i x) ≤ cnf C x) ∧
    (uniform _).avg (fun x => cnf C x - ∑ i, event (Q i x)) ≤ 1/2^u := by
  obtain ⟨m,Q,sz,hq,disj,le,err⟩ := disjoint_descriptions O hd hu C hw
  exact ⟨m,Q,sz,fun i => ⟨shorter (hq i),(shorter (hq i)).region hd⟩,disj,le,err⟩

end DNF.Naming

namespace DNF
open Restriction Circuit Switch Description

theorem Switch.mixed {n m t : ℕ} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : 1 ≤ m) (ht : 1 ≤ t) {f : Fin m → Pred n} (hf : ∀ i, Simple t (f i)) (j : ℕ) :
    (random n hp hu).prob (fun r => ¬Tree
      (fun v => ∀ i, Tree (Fixed (bit (f i))) v (residualDepth m)) r j) ≤ m*(49*p*t)^j := by
  unfold Simple Clauses at hf
  choose b C hw e using hf
  have fixed (i : Fin m) (v : Mask n) (h : Fixed (cnf (C i)) v) : Fixed (bit (f i)) v := by
    have eq : bit (f i) = if b i then cnf (C i) else fun x => 1 - cnf (C i) x := by
      funext x
      specialize e i x
      cases y : b i <;> by_cases z : f i x <;> simp [bit,cnf_event,← e,y,z]
    rw [eq]
    split
    · exact h
    · exact (fixed_complement _ _).mpr h
  refine le_trans ?_ (common_tree hp hu hm ht (C := C) hw j)
  apply Law.prob_mono
  intro r bad
  exact lt_of_not_ge fun le => bad (((depth_spec C _ r).weaken le).map
    (fun _ ok i => (ok i).map (fixed i)))

theorem Line.Calibrated.interval {X : Type} [Fintype X] [Nonempty X]
    {κ : ℕ} {η : ℝ} {l : Line X κ} {h : X → ℝ} (ok : Line.Calibrated η h l)
    (hh : Bounded h) (ψ : Set.Icc (-1:ℝ) 1 → Set.Icc (-1:ℝ) 1) (mono : Monotone ψ) :
    |corr (h-l.run h) (fun x => (ψ ⟨l.run h x,abs_le.mp (l.bounded hh x)⟩).val)| ≤ η := by
  let c : ℝ → Set.Icc (-1:ℝ) 1 := fun x => ⟨clip x,abs_le.mp (clip_bound x)⟩
  have m : Monotone c := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  have e (x) : c (l.run h x) = ⟨l.run h x,abs_le.mp (l.bounded hh x)⟩ := by
    obtain ⟨lo,hi⟩ := abs_le.mp (l.bounded hh x)
    exact Subtype.ext (by simp [c,clip,min_eq_left hi,max_eq_right lo])
  simpa only [e] using ok (fun x => (ψ (c x)).val)
    (fun _ _ le => mono (m le)) (fun x => abs_le.mpr (ψ (c x)).property)

end DNF

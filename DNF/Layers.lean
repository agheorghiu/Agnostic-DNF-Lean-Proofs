import DNF.Composition

/-! A width-t CNF (or its complement) at each position, followed by
arbitrary layers of AND/OR gates, with shared wires. `collapse` absorbs a
whole layer at any leaf of the common tree. -/
noncomputable section
open Finset
namespace DNF.Circuit
open Switch Restriction Description
variable {n m d t w : ℕ} {r : Mask n}

abbrev Pred (n : ℕ) := Word n → Prop
def bit (f : Pred n) := fun x => event (f x)
def signed (f : Pred n) := fun x => 2*bit f x - 1
theorem is_sign (f : Pred n) : Sign (signed f) := by
  intro x
  by_cases h : f x <;> norm_num [signed,bit,h]

def Clauses (t : ℕ) (f : Pred n) :=
  ∃ F : Formula n, (∀ T ∈ F, T.vars.card ≤ t) ∧ ∀ x, f x ↔ satisfies F x
def Simple (t : ℕ) (f : Pred n) := ∃ b : Bool, Clauses t (fun x => f x ↔ b = true)

theorem clauses_bit {f : Pred n} (h : Clauses t f) : Narrow (t+1) (bit f) := by
  obtain ⟨F,hw,e⟩ := h
  exact ⟨F,fun T ht => Nat.lt_succ_of_le (hw T ht),funext fun x => by rw [cnf_event,bit,e]⟩

theorem from_certificates {f : Pred n} (h : ∀ x, ¬f x → ∃ T : Pattern n,
    T.vars.card ≤ t ∧ T.holds x ∧ ∀ y, T.holds y → ¬f y) : Clauses t f := by
  classical
  letI : Fintype (Pattern n) := Fintype.ofInjective
    (fun T => (T.vars,T.val)) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  let A := univ.filter (fun T : Pattern n => T.vars.card ≤ t ∧ ∀ y, T.holds y → ¬f y)
  refine ⟨A.toList,fun T hT => (mem_filter.mp (mem_toList.mp hT)).2.1,fun x => ⟨?_,?_⟩⟩
  · intro hx T hT ht
    exact (mem_filter.mp (mem_toList.mp hT)).2.2 x ht hx
  · intro hx
    by_contra k
    obtain ⟨T,hw,ht,hf⟩ := h x k
    exact hx T (mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw,hf⟩)) ht

theorem cert_of_clauses {f : Pred n} (h : Clauses t f) (x : Word n) (hx : ¬f x) :
    ∃ T : Pattern n, T.vars.card ≤ t ∧ T.holds x ∧ ∀ y, T.holds y → ¬f y := by
  obtain ⟨F,hw,e⟩ := h
  rw [e] at hx
  unfold satisfies at hx
  push_neg at hx
  obtain ⟨T,hm,ht⟩ := hx
  exact ⟨T,hw _ hm,ht,fun y hy h => (e y).mp h T hm hy⟩

theorem tree_cert {f : Word n → ℝ} (h : Tree (Fixed f) r d) (x : Word n) :
    ∃ T : Pattern n, T.vars.card ≤ d ∧ T.holds x ∧
      ∀ y, T.holds y → f (complete r x) = f (complete r y) := by
  induction h with
  | leaf h =>
    exact ⟨⟨∅,x⟩,by simp,by simp [Pattern.holds],fun y _ => h x y⟩
  | @query r d i hi _ ih =>
    obtain ⟨T,hw,ht,he⟩ := ih (x i)
    refine ⟨⟨insert i T.vars,x⟩,(card_insert_le _ _).trans (Nat.add_le_add_right hw _),
      fun _ _ => rfl,fun y hy => ?_⟩
    have e : y i = x i := hy i (mem_insert_self _ _)
    have h' := he y (fun j hj => (hy j (mem_insert_of_mem hj)).trans (ht j hj))
    rw [complete_put hi, ← e, complete_put hi] at h'
    exact h'

structure Gate (m : ℕ) where
  isAnd : Bool
  src : Finset (Fin m)

def Gate.eval (G : Gate m) (v : Fin m → Prop) :=
  (∀ i ∈ G.src, v i ↔ G.isAnd = true) ↔ G.isAnd = true

inductive Network (m : ℕ) : ℕ → Type
  | out (i : Fin m) : Network m 0
  | layer {d} (g : Fin m → Gate m) (u : Network m d) : Network m (d+1)

def Network.eval : ∀ {d}, Network m d → (Fin m → Prop) → Prop
  | _, .out i, v => v i
  | _, .layer g u, v => u.eval (fun j => (g j).eval v)

def inputs (C : Family n m) (b : Fin m → Bool) (x : Word n) (i : Fin m) :=
  satisfies (C i) x ↔ b i = true

/-- `d` is the number of layers above the bottom two. -/
def Layered (m t d : ℕ) (f : Pred n) :=
  ∃ (C : Family n m) (b : Fin m → Bool) (U : Network m d), Width C t ∧
    ∀ x, f x ↔ U.eval (inputs C b x)

theorem of_simple {f : Pred n} (h : Simple t f) (hm : 0 < m) : Layered m t 0 f := by
  obtain ⟨b,F,hw,e⟩ := h
  refine ⟨fun _ => F,fun _ => b,.out ⟨0,hm⟩,fun _ => hw,fun x => ?_⟩
  simp only [Network.eval,inputs,← e]
  cases b <;> simp

theorem bottom {f : Pred n} (h : Layered m t 0 f) : Simple t f := by
  obtain ⟨C,b,U,hw,e⟩ := h
  cases U with
  | out i =>
    refine ⟨b i,C i,hw i,fun x => ?_⟩
    simp only [e,Network.eval,inputs]
    cases b i <;> simp

theorem child {C : Family n m} (b : Fin m → Bool) (h : Ready C w r)
    (i : Fin m) (v : Bool) :
    Clauses w (fun x => inputs C b (complete r x) i ↔ v = true) := by
  apply from_certificates
  intro x hx
  obtain ⟨T,hw,ht,e⟩ := tree_cert (h i) x
  refine ⟨T,hw,ht,fun y hy => ?_⟩
  have k := e y hy
  rw [cnf_event,cnf_event] at k
  have same : satisfies (C i) (complete r x) ↔ satisfies (C i) (complete r y) := by
    by_cases a : satisfies (C i) (complete r x) <;>
      by_cases c : satisfies (C i) (complete r y) <;> simp_all only [event_true,event_false,
        one_ne_zero,zero_ne_one,iff_self,not_false_eq_true]
  unfold inputs at *
  rwa [← same]

theorem merge_gate (G : Gate m) (v : Word n → Fin m → Prop)
    (h : ∀ i, Clauses w (fun x => v x i ↔ G.isAnd = true)) :
    Simple w (fun x => G.eval (v x)) := by
  refine ⟨G.isAnd,?_⟩
  have e : (fun x => G.eval (v x) ↔ G.isAnd = true) =
      (fun x => ∀ i ∈ G.src, v x i ↔ G.isAnd = true) := by
    funext x; unfold Gate.eval; cases G.isAnd <;> simp
  rw [e]
  apply from_certificates
  intro x hx
  simp only at hx
  rw [not_forall] at hx
  obtain ⟨i,hi⟩ := hx
  obtain ⟨hm,hn⟩ := _root_.not_imp.mp hi
  obtain ⟨T,hw,ht,he⟩ := cert_of_clauses (h i) x hn
  exact ⟨T,hw,ht,fun y hy hk => he y hy (hk i hm)⟩

theorem package (v : Word n → Fin m → Prop) (h : ∀ i, Simple w (fun x => v x i))
    (U : Network m d) {f : Pred n} (e : ∀ x, f x ↔ U.eval (v x)) : Layered m w d f := by
  unfold Simple Clauses at h
  choose b C hw hC using h
  refine ⟨C,b,U,hw,fun x => ?_⟩
  have eq : inputs C b x = v x := by
    funext i
    simp only [inputs,← hC]
    cases b i <;> simp
  rw [eq,e]

theorem collapse {C : Family n m} (b : Fin m → Bool) (U : Network m (d+1))
    {f : Pred n} (e : ∀ x, f x ↔ U.eval (inputs C b x)) (h : Ready C w r) :
    Layered m w d (f ∘ complete r) := by
  cases U with
  | layer g u =>
    exact package (fun x j => (g j).eval (inputs C b (complete r x)))
      (fun j => merge_gate _ _ (fun i => child b h i _)) u (fun x => e _)

end DNF.Circuit

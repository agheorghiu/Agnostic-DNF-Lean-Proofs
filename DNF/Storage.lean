import DNF.Machine

/-! Bound the stored code as well as the values during evaluation. The
address `a` denotes zero in a program of length at most `a`. -/
namespace DNF.Arithmetic
variable {I X : Type} {a d : ℕ}

def cap (a : ℕ) : Wire I → Wire I := Sum.map id (min a)
def inRange (a : ℕ) : Wire I → Prop := Sum.elim (fun _ => True) (· ≤ a)

def trim (a : ℕ) : Instruction I → Instruction I
  | .lit c => .lit c
  | .gate op i j => .gate op (cap a i) (cap a j)

def instructionBound (a d : ℕ) : Instruction I → Prop
  | .lit c => Sized (width d a) c
  | .gate _ i j => inRange a i ∧ inRange a j

def Program.bounded (a d : ℕ) (p : Program I) :=
  p.body.length ≤ a ∧ inRange a p.out ∧ ∀ i ∈ p.body, instructionBound a d i

theorem cap_ok (i : Wire I) : inRange a (cap a i) := by
  cases i
  · trivial
  · exact min_le_left _ _

theorem cap_read (v : I → ℚ) (m : List ℚ) (h : m.length ≤ a) (i : Wire I) :
    read v m (cap a i) = read v m i := by
  cases i with
  | inl => rfl
  | inr j =>
    change m[min a j]?.getD 0 = m[j]?.getD 0
    rcases le_total j a with le|le
    · rw [min_eq_right le]
    · rw [min_eq_left le,List.getElem?_eq_none h,List.getElem?_eq_none (h.trans le)]

theorem trim_run (v : I → ℚ) (m : List ℚ) (p : List (Instruction I))
    (h : m.length+p.length ≤ a) :
    run v m (p.map (trim a)) = run v m p := by
  induction p generalizing m with
  | nil => rfl
  | cons i p ih =>
    rw [List.length_cons] at h
    have e : runGate v m (trim a i) = runGate v m i := by
      cases i <;> simp [trim,runGate,cap_read v m (by omega : m.length ≤ a)]
    change run v (runGate v m (trim a i)::m) (p.map (trim a)) = _
    rw [e]
    exact ih _ (by simp; omega)

theorem registers (v : I → ℚ) (m : List ℚ) (p : List (Instruction I)) :
    (run v m p).length = m.length+p.length ∧
    ∀ z, z ∈ m ∨ Instruction.lit z ∈ p → z ∈ run v m p := by
  induction p generalizing m with
  | nil => simp [run]
  | cons i p ih =>
    obtain ⟨l,k⟩ := ih (runGate v m i :: m)
    change (run v (runGate v m i :: m) p).length = _ ∧ _
    refine ⟨by rw [l]; simp; omega,?_⟩
    intro z h
    apply k
    rcases h with h|h
    · exact .inl (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl List.mem_cons_self
    · exact .inr h

/-- All references belong to `I ⊕ Fin (a+1)`. Each literal and each
register uses two integers of at most `width d a + 1` magnitude bits. -/
theorem Compiled.storage {v : X → I → ℚ} {f : X → ℝ} (h : Compiled v d a f) :
    ∃ p : Program I, p.bounded a d ∧ ∀ x, (p.eval (v x) : ℝ) = f x ∧
      ∀ z ∈ run (v x) [] p.body, Sized (width d a) z := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨⟨[],.inr 0⟩,⟨Nat.zero_le _,Nat.zero_le _,by simp⟩,fun x => (h.false x).elim⟩
  | inr hX =>
    obtain ⟨x₀⟩ := hX
    obtain ⟨p,hp,k⟩ := h
    refine ⟨⟨p.body.map (trim a),cap a p.out⟩,⟨by simpa using hp,cap_ok _,?_⟩,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      cases j with
      | gate => exact ⟨cap_ok _,cap_ok _⟩
      | lit z => exact (k x₀).2 z ((registers _ _ _).2 z (.inr hj))
    · intro x
      have e := trim_run (v x) [] p.body (a := a) (by simpa using hp)
      have le : (run (v x) [] p.body).length ≤ a := by
        rw [(registers _ _ _).1]; simpa using hp
      simp only [Program.eval,e,cap_read _ _ le]
      exact k x

end DNF.Arithmetic

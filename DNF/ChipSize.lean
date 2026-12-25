import DNF.ChipCompile

/-! A common size bound for the compiler, including all the wires
needed to look up a register by its unary address. -/
namespace DNF.Hardware
open Chip Restriction
variable {n w cap : ℕ} {r : List Emit.Code}

theorem cost_floor (w : ℕ) : 100 ≤ cost w := by
  have : 1 ≤ (w+1)^3 := one_le_pow₀ (by omega)
  unfold cost; omega

theorem size_slot (i : ℕ) : (slot i).size = 2*i+1 := by
  induction i <;> simp only [slot,size]
  omega

theorem size_bank (b : Emit.Bank) : (bank b).size ≤ 5 ∧ (setBank b).size ≤ 32 := by
  cases b <;> decide

def FitsSize (w : ℕ) (e : Emit.Code) := (compile w e).size ≤ e.size * cost w

theorem size_rows (h : ∀ e ∈ r, FitsSize w e) :
    FitsSize w (.sum r) ∧ FitsSize w (.prod r) ∧
      ((r.map (compile w)).foldr appendCell empty).size ≤
        ((r.map Emit.Code.size).sum + r.length)*cost w + 1 := by
  have l := cost_floor w
  induction r with
  | nil =>
    simp only [FitsSize,Emit.Code.size,compile,List.map_nil,List.foldr_nil,List.sum_nil,
      List.length_nil,zero_add,one_mul,zero_mul,number,size]
    omega
  | cons e r ih =>
    have a := h e List.mem_cons_self
    obtain ⟨b,c,d⟩ := ih fun _ i => h _ (List.mem_cons_of_mem _ i)
    have := size_operation w .add
    have := size_operation w .mul
    simp only [FitsSize,Emit.Code.size,compile,List.map_cons,List.foldr_cons,List.length_cons,
      List.sum_cons,binary,appendCell,size,add_mul,one_mul] at a b c d ⊢
    exact ⟨by omega,by omega,by omega⟩

theorem size_compile (w : ℕ) (e : Emit.Code) : FitsSize w e := by
  have l := cost_floor w
  induction e using Emit.Code.rec (motive_2 := fun r => ∀ e ∈ r, FitsSize w e) with
  | num i =>
    simp only [FitsSize,compile,Emit.Code.size,number,size,add_mul,one_mul]
    have := Nat.mul_le_mul_left i l
    omega
  | read b i =>
    simp only [FitsSize,compile,Emit.Code.size,size_slot,size,add_mul,one_mul]
    have := (size_bank b).1
    have := Nat.mul_le_mul_left i l
    omega
  | gate o _ _ a b =>
    simp only [FitsSize,compile,Emit.Code.size,binary,size,add_mul,one_mul] at a b ⊢
    have := size_operation w o
    omega
  | mux _ _ _ a b c =>
    simp only [FitsSize,compile,Emit.Code.size,test,size,add_mul,one_mul] at a b c ⊢
    have := size_condition w
    omega
  | sum _ h => exact (size_rows h).1
  | prod _ h => exact (size_rows h).2.1
  | bind b r e h k =>
    have := (size_bank b).2
    have := (size_rows h).2.2
    simp only [FitsSize,compile,Emit.Code.size,size,add_mul,one_mul] at k this ⊢
    omega
  | nil => rename_i e he; exact (List.not_mem_nil he).elim
  | cons _ _ a b =>
    rename_i f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact a
    · exact b _ h

abbrev Predictor := Chip regs .pin

/-- The checked output is 0 or 1, so its numerator's low bit suffices. -/
def predictor (w : ℕ) (e : Emit.Code) : Predictor := compile w e ⋙ᶜ left ⋙ᶜ low

def predict (c : Predictor) (x : Word n) : Bool := c.run (banks (Emit.registers x))

theorem predictor_size (w : ℕ) (e : Emit.Code) :
    (predictor w e).size ≤ e.size * cost w + 4 := by
  simp only [predictor,size]
  have h := size_compile w e
  unfold FitsSize at h
  omega

theorem predict_ok {e : Emit.Code} {x : Word n} {y : Bool} (h : cap < w)
    (ok : e.checked cap (Emit.Input x) = some (Emit.bit y)) :
    predict (predictor w e) x = y := by
  rw [← Emit.registers_ok] at ok
  have a := (compile_correct h e (Emit.registers x) _ ok).1
  simp only [predict,predictor,run,a]
  cases y <;> rfl

end DNF.Hardware

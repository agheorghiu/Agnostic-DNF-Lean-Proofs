import DNF.ChipOps
import DNF.EmitValidation

/-! Compile the returned rational expression into a network of Boolean
gates and wires. The width is supplied once, before any prediction input
is known. A simultaneous binding uses one compiled copy of its row. -/
namespace DNF.Hardware
open Chip
variable {n cap i : ℕ} {r : List Emit.Code}

def banks (s : Emit.Registers) : Registers :=
  ((s .input).map encode,(s .data).map encode,(s .state).map encode,(s .history).map encode)

def bank : Emit.Bank → Chip regs .row
  | .input => left
  | .data => right ⋙ᶜ left
  | .state => right ⋙ᶜ right ⋙ᶜ left
  | .history => right ⋙ᶜ right ⋙ᶜ right

def slot : ℕ → Chip .row rat
  | 0 => head
  | i+1 => tail ⋙ᶜ slot i

def setBank (b : Emit.Bank) : Chip (.row ×ₚ regs) regs :=
  let f := fun a => if a = b then left else right ⋙ᶜ bank a
  fork (f .input) (fork (f .data) (fork (f .state) (f .history)))

theorem run_bank (b : Emit.Bank) (s : Emit.Registers) :
    (bank b).run (banks s) = (s b).map encode := by cases b <;> rfl

theorem run_slot (i : ℕ) (v : List ℚ) :
    (slot i).run (v.map encode) = encode (v[i]?.getD 0) := by
  induction i generalizing v with
  | zero => cases v <;> rfl
  | succ i ih =>
    cases v with
    | nil => simpa only [List.getElem?_nil] using ih []
    | cons a v => exact ih v

theorem run_setBank (b : Emit.Bank) (s : Emit.Registers) (v : List ℚ) :
    (setBank b).run (v.map encode,banks s) = banks (Emit.replace s b v) := by
  cases b <;> rfl

abbrev Expression := Chip regs rat

def binary (n : ℕ) (o : Arithmetic.Op) (a b : Expression) :=
  fork a b ⋙ᶜ operation n o

def appendCell (e : Expression) (r : Chip regs .row) :=
  fork e r ⋙ᶜ cons

def test (n : ℕ) (a b c : Expression) :=
  fork (a ⋙ᶜ isOne n) (fork b c) ⋙ᶜ choose n

def compile (n : ℕ) : Emit.Code → Expression
  | .num i => number i
  | .read b i => bank b ⋙ᶜ slot i
  | .gate o x y => binary n o (compile n x) (compile n y)
  | .mux p x y => test n (compile n p) (compile n x) (compile n y)
  | .sum r => (r.map (compile n)).foldr (binary n .add) (number 0)
  | .prod r => (r.map (compile n)).foldr (binary n .mul) (number 1)
  | .bind b r e =>
    fork ((r.map (compile n)).foldr appendCell empty) pass ⋙ᶜ setBank b ⋙ᶜ compile n e

def Agrees (n : ℕ) (v : Option ℚ) (a : Fraction) :=
  ∀ q, v = some q → a = encode q ∧ Small n q

theorem checked (l : cap < n) (q : ℚ) : Agrees n (Emit.check cap q) (encode q) := by
  intro v e
  unfold Emit.check at e
  split at e
  · cases e; exact ⟨rfl,small (by assumption) l⟩
  · contradiction

theorem combine (l : cap < n) (o : Arithmetic.Op) {a b : Fraction} {v w : Option ℚ}
    (h : Agrees n v a) (k : Agrees n w b) :
    Agrees n (Emit.combine cap o v w) ((operation n o).run (a,b)) := by
  intro q e
  cases v with
  | none => contradiction
  | some y =>
    cases w with
    | none => contradiction
    | some z =>
      obtain ⟨rfl,u⟩ := h y rfl
      obtain ⟨rfl,t⟩ := k z rfl
      rw [run_operation o (by omega) u t]
      exact checked l _ _ e

theorem conditional (hn : 1 ≤ n) {a b c : Fraction} {u v w : Option ℚ}
    (h : Agrees n u a) (i : Agrees n v b) (j : Agrees n w c) :
    Agrees n (do if (← u) = 1 then v else w)
      ((choose n).run ((isOne n).run a,b,c)) := by
  intro q e
  cases u with
  | none => contradiction
  | some y =>
    obtain ⟨rfl,z⟩ := h y rfl
    rw [run_isOne hn z]
    change (if y = 1 then v else w) = some q at e
    split at e
    · rename_i k
      obtain ⟨a,d⟩ := i _ e
      exact ⟨run_choose _ d (by simp [k,a]),d⟩
    · rename_i k
      obtain ⟨a,d⟩ := j _ e
      exact ⟨run_choose _ d (by simp [k,a]),d⟩

def Correct (n cap : ℕ) (s : Emit.Registers) (e : Emit.Code) :=
  Agrees n (e.checked cap (Emit.view s)) ((compile n e).run (banks s))

theorem rows (l : cap < n) (s : Emit.Registers) (h : ∀ e ∈ r, Correct n cap s e) :
    Correct n cap s (.sum r) ∧ Correct n cap s (.prod r) ∧
    ∀ v, Emit.collect (r.map (Emit.Code.checked cap (Emit.view s))) = some v →
      ((r.map (compile n)).foldr appendCell empty).run (banks s) = v.map encode := by
  induction r with
  | nil =>
    have z : Small n 0 := small (d := 0) (by norm_num [Arithmetic.Sized]) (by omega)
    simp only [Correct,Emit.Code.checked,compile,List.map_nil,List.foldr_nil,Agrees,
      run_number,Nat.cast_zero,Nat.cast_one,Emit.collect,Option.some.injEq,forall_eq',run]
    exact ⟨⟨trivial,z⟩,⟨trivial,small_one (by omega)⟩,trivial⟩
  | cons e r ih =>
    have a := h e List.mem_cons_self
    obtain ⟨b,c,d⟩ := ih fun f hf => h _ (List.mem_cons_of_mem _ hf)
    simp only [Correct,Emit.Code.checked,compile,List.map_cons,List.foldr_cons,binary,run] at b c ⊢
    refine ⟨combine l .add a b,combine l .mul a c,?_⟩
    intro v hv
    rw [Emit.collect] at hv
    cases u : e.checked cap (Emit.view s) with
    | none => simp [u] at hv
    | some q =>
      cases t : Emit.collect (r.map (Emit.Code.checked cap (Emit.view s))) with
      | none => simp [t] at hv
      | some w =>
        simp [u,t] at hv
        subst v
        simp only [appendCell,run,(a q u).1,d w t,List.map_cons]

theorem compile_correct (l : cap < n) (e : Emit.Code) (s : Emit.Registers) :
    Correct n cap s e := by
  induction e using Emit.Code.rec (motive_2 := fun r => ∀ s, ∀ e ∈ r, Correct n cap s e)
      generalizing s with
  | num i =>
    rw [Correct,compile,run_number,Emit.Code.checked]; exact checked l _
  | read b i =>
    rw [Correct,compile,run,run_bank,run_slot,Emit.Code.checked]; exact checked l _
  | gate o e f a b =>
    simp only [Correct,compile,binary,run,Emit.Code.checked]
    exact combine l o (a s) (b s)
  | mux p e f a b c =>
    simp only [Correct,compile,test,run,Emit.Code.checked]
    exact conditional (by omega) (a s) (b s) (c s)
  | sum _ h => exact (rows l s (h s)).1
  | prod _ h => exact (rows l s (h s)).2.1
  | bind b r e h k =>
    intro q eq
    rw [Emit.Code.checked] at eq
    cases t : Emit.collect (r.map (Emit.Code.checked cap (Emit.view s))) with
    | none => simp [t] at eq
    | some v =>
      simp only [t,Option.bind_eq_bind,Option.bind] at eq
      simp only [compile,run,(rows l s (h s)).2.2 v t]
      erw [run_setBank b s v]
      exact k _ q (by rw [Emit.view_replace]; exact eq)
  | nil => rename_i f hf; exact (List.not_mem_nil hf).elim
  | cons _ _ a b =>
    rename_i s f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact a s
    · exact b s _ h

end DNF.Hardware

import DNF.ChipAssembly
import DNF.ChipSize

/-! Assemble a predictor into a stored instruction list. The input bank
uses a single input wire per coordinate and the fixed denominator one.
The fallback is unreachable when the caller supplies the proved budget. -/
namespace DNF.Hardware
open Restriction Builder
variable {n g w cap : ℕ}

def inputs (n : ℕ) : regs.Bundle (Fin n) :=
  (List.ofFn (fun i : Fin n => ([Wire.input i],[],[Wire.const true])),[],[],[])

theorem inputs_ok (x : Word n) :
    Holds (X := regs) x (start (g := g)) (inputs n) (banks (Emit.registers x)) := by
  intro m
  change (List.map (Wire.value x (m ++ (start (g := g)).memory x))
    (List.ofFn (fun i : Fin n => ([Wire.input i],[],[Wire.const true]))),[],[],[]) =
    ((List.ofFn (Emit.bit ∘ x)).map encode,[],[],[])
  rw [List.map_ofFn,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply,Wire.value,Wire.number,Wire.read]
  cases x i <;> rfl

def assemble (n g : ℕ) (c : Predictor) := link (start (g := g)) c (inputs n)

theorem assemble_ok (c : Predictor) (h : c.size ≤ g) (x : Word n) :
    let z := assemble n g c
    z.1.count ≤ g ∧ z.2.read x (z.1.memory x) = predict c x := by
  obtain ⟨a,b⟩ := link_ok c (start (g := g)) x (inputs n) _ (by simpa [start] using h)
    (inputs_ok x)
  exact ⟨a.1.trans (by simpa [start] using h),b []⟩

def save (n g : ℕ) (c : Predictor) : Stored.Program (Fin n) g :=
  if h : c.size ≤ g then
    let z := assemble n g c
    ⟨z.1.code.reverse,z.2.ref g z.1.count,by
      rw [List.length_reverse,z.1.length]
      exact (assemble_ok c h (fun _ => false : Word n)).1⟩
  else ⟨[],.inr (.inl false),Nat.zero_le _⟩

theorem save_ok (c : Predictor) (h : c.size ≤ g) (x : Word n) :
    ((save n g c).eval x).1 = predict c x := by
  let z := assemble n g c
  obtain ⟨le,ok⟩ := assemble_ok c h x
  rw [((save n g c).correct x).1,save,dif_pos h]
  change Boolean.fetch x (z.1.memory x) (z.2.ref g z.1.count) = _
  rw [← z.1.length_memory x,Wire.fetch x _ ((z.1.length_memory x).le.trans le)]
  exact ok

def build (n g w : ℕ) (e : Emit.Code) := save n g (predictor w e)

theorem build_ok {e : Emit.Code} {x : Word n} {b : Bool} (hw : cap < w)
    (h : e.size * Chip.cost w + 4 ≤ g)
    (ok : e.checked cap (Emit.Input x) = some (Emit.bit b)) :
    ((build n g w e).eval x).1 = b :=
  (save_ok _ ((predictor_size w e).trans h) x).trans (predict_ok hw ok)

end DNF.Hardware

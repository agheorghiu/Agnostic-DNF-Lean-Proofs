import DNF.EmitHistory
import DNF.EmitEval
import DNF.EmitChecked

/-! Validate the actual generated programs on the held-out inputs. Keep
the winner as code. The order of the code vector preserves the tie rule
for the original candidate indices. -/
namespace DNF.Emit
open Restriction Run
variable {n R N : ℕ} {C : Type}

def registers (x : Word n) : Registers :=
  replace (fun _ => []) .input (List.ofFn (bit ∘ x ∘ Numbered.code.symm))

theorem registers_ok (x : Word n) : view (registers x) = Input x := by
  rw [registers,view_replace]
  have e : view (fun _ => []) = (fun _ _ => 0) := by funext a i; simp [view]
  rw [e]; rfl

def Code.predict (e : Code) (x : Word n) : Bool × ℕ :=
  let v := e.run (registers x)
  (decide (v.1 = 1),v.2)

theorem Code.predict_ok {x : Word n} {e : Code} {y : Bool} (h : e.eval (Input x) = bit y) :
    (e.predict x).1 = y ∧ (e.predict x).2 ≤ e.size := by
  have a := e.run_ok (registers x)
  rw [registers_ok,h] at a
  exact ⟨by simp [predict,a.1],a.2⟩

theorem input_ready (x : Word n) : Ready R (Input x) := by
  have h : Ready R (fun _ _ => 0) := by
    intro b i; rw [Rat.cast_zero]; exact Arithmetic.Fits.zero
  apply h.put
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  simp only [Function.comp_apply]
  cases x (Numbered.code.symm i)
  · rw [bit_false,Rat.cast_zero]; exact Arithmetic.Fits.zero
  · rw [bit_true,Rat.cast_one]; exact Arithmetic.Fits.one

structure Pool (n : ℕ) where
  count : ℕ
  [positive : NeZero count]
  tests : ℕ
  entry : Vector Code count
  sample : Fin tests → Word n × Bool

attribute [instance] Pool.positive

namespace Pool
variable (p : Pool n)

def candidate (i : Fin p.count) := p.entry[i]

def run (i : Fin p.count) (x : Word n) : Measured Bool :=
  let a := (p.candidate i).predict x
  ⟨a.1,a.2⟩

def scores := Meter.scores p.run p.sample
def index := minimum p.scores.value
def winner := p.candidate p.index

def calls := p.count*(p.tests+1)+1
def totalSize := ∑ i : Fin p.count, (p.candidate i).size
def visits (x : Word n) := p.scores.visits + (p.winner.predict x).2

def Valid (R : ℕ) := ∀ i : Fin p.count, ∀ x : Word n,
  ∃ y, Good (Input x) R 102 (p.candidate i) (bit y)

theorem measured (h : p.Valid R) (x : Word n) :
    p.totalSize ≤ p.count*R^102 ∧ p.visits x ≤ p.calls*(R^102+1) := by
  have size (i : Fin p.count) : (p.candidate i).size ≤ R^102 := by
    obtain ⟨_,g⟩ := h i (fun _ => false)
    exact g.2
  constructor
  · simpa [totalSize] using Finset.sum_le_sum (s := Finset.univ) fun i _ => size i
  · have le (i : Fin p.count) (u : Word n) : (p.run i u).visits ≤ R^102 :=
      ((p.candidate i).run_ok (registers u)).2.trans (size i)
    have w := Meter.choose_le le p.sample x
    rw [Fintype.card_fin] at w
    exact w

section
variable [Numbered C] [Nonempty C]

def make (v : C → Code) (t : Fin N → Word n × Bool) : Pool n :=
  letI : NeZero (Numbered.size C) :=
    ⟨(Nat.zero_lt_of_lt (Numbered.code (firstIndex C)).isLt).ne'⟩
  ⟨Numbered.size C,N,Vector.ofFn (v ∘ Numbered.code.symm),t⟩

theorem reindex [Fintype C] [NeZero (Numbered.size C)] (s : C → ℚ) :
    minimum (s ∘ Numbered.code.symm) = Numbered.code (minimum s) := by
  rw [minimum_eq,minimum_eq]
  apply (best_iff ..).mpr
  intro i
  have h := (best_iff (rational s) _).mp rfl (Numbered.code.symm i)
  simpa [rational,Numbered.code] using h

theorem make_ok [Fintype C] (v : C → Code) (c : C → Word n → Bool)
    (t : Fin N → Word n × Bool)
    (h : ∀ i x, Good (Input x) R 102 (v i) (bit (c i x))) :
    (make v t).Valid R ∧
    ∀ x, Good (Input x) R 102 (make v t).winner (bit (Run.select c t x)) := by
  letI : NeZero (Numbered.size C) := (make v t).positive
  have hv (i : Fin (Numbered.size C)) :
      (make v t).candidate i = v (Numbered.code.symm i) := by simp [candidate,make]
  constructor
  · intro i x
    rw [hv i]
    exact ⟨_,h _ _⟩
  let s := fun i => (∑ j, (1-label (t j).2*label (c i (t j).1))/2)/(N:ℚ)
  have eq : (make v t).scores.value = s ∘ Numbered.code.symm := by
    have e (i : Fin (Numbered.size C)) (x : Word n) :
        ((make v t).run i x).value = c (Numbered.code.symm i) x := by
      rw [run,hv i]
      exact (Code.predict_ok (h _ _).1).1
    simp only [scores,Meter.scores,Measured.values,e]
    rfl
  have win : (make v t).winner = v (minimum s) := by
    rw [winner,hv (make v t).index,index,eq,reindex,Equiv.symm_apply_apply]
  rw [win]
  exact h _
end
end Pool
end DNF.Emit

import DNF.FirstHit

/-! Exact reverse signed expansion. The list order below is the processing
order (last original clause first). A zero branch contributes an empty list. -/
noncomputable section
open Finset
namespace DNF
open Restriction
variable {n D : ℕ}

def complete (r : Mask n) (x : Word n) : Word n := fun i => (r i).getD (x i)

theorem agrees_complete (r : Mask n) (x : Word n) : agrees r (complete r x) := by
  intro i b hi
  simp [complete, hi]

namespace Pattern

def possible (T : Pattern n) (r : Mask n) :=
  ∀ i ∈ T.vars, r i = none ∨ r i = some (T.val i)

def rest (T : Pattern n) (r : Mask n) : Pattern n :=
  ⟨T.vars.filter fun i => r i = none, T.val⟩

def count (T : Pattern n) (r : Mask n) := (T.rest r).vars.card

theorem holds_iff (T : Pattern n) (r : Mask n) (x : Word n) :
    T.holds (complete r x) ↔ T.possible r ∧ (T.rest r).holds x := by
  constructor
  · intro h
    constructor
    · intro i hi
      specialize h i hi
      cases e : r i <;> simp [complete, e] at h ⊢
      exact h
    · intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      simpa [complete, he, rest] using h i hi
  · rintro ⟨hp,h⟩ i hi
    rcases hp i hi with e|e
    · simpa [complete, e, rest] using h i (mem_filter.mpr ⟨hi,e⟩)
    · simp [complete,e]

theorem complete_fill (T : Pattern n) (r : Mask n) (x : Word n)
    (h : T.holds (complete r x)) : complete (T.fill r) x = complete r x := by
  funext i
  by_cases hi : i ∈ T.vars
  · simpa [complete, fill, write, hi] using (h i hi).symm
  · simp [complete, fill, write, hi]

def clause (T : Pattern n) (x : Word n) := 1 - event (T.holds x)

end Pattern

def cnf : List (Pattern n) → Word n → ℝ
  | [], _ => 1
  | T::F, x => T.clause x * cnf F x

def Narrow (D : ℕ) (f : Word n → ℝ) :=
  ∃ F : List (Pattern n), (∀ T ∈ F, T.vars.card < D) ∧ f = cnf F

theorem narrow_mul {f g : Word n → ℝ} (hf : Narrow D f) (hg : Narrow D g) :
    Narrow D (fun x => f x * g x) := by
  obtain ⟨F,hF,rfl⟩ := hf
  obtain ⟨G,hG,rfl⟩ := hg
  refine ⟨F++G, fun T ht => (List.mem_append.mp ht).elim (hF T) (hG T), ?_⟩
  funext x
  clear hF
  induction F with
  | nil => simp [cnf]
  | cons T F ih => simp [cnf, mul_assoc, ih]

theorem narrow_clause (T : Pattern n) (h : T.vars.card < D) : Narrow D T.clause := by
  exact ⟨[T], by simpa using h, by funext x; simp [cnf]⟩

theorem narrow_pattern (T : Pattern n) (h : 2 ≤ D) :
    Narrow D (fun x => event (T.holds x)) := by
  obtain ⟨s,v⟩ := T
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by funext x; simp [Pattern.holds, cnf]⟩
  | @insert i s hi ih =>
    let L : Pattern n := ⟨{i},fun _ => !(v i)⟩
    have hl := narrow_clause (D := D) L (by simp [L]; omega)
    have e : (fun x => event ((Pattern.mk (insert i s) v).holds x)) =
        fun x => L.clause x * event ((Pattern.mk s v).holds x) := by
      funext x
      by_cases k : x i = v i
      · simp [L, Pattern.clause, Pattern.holds, k]
      · have kn : x i = !(v i) := by cases hx : x i <;> cases hv : v i <;> simp_all
        simp [L, Pattern.clause, Pattern.holds, k, kn]
    rw [e]
    exact narrow_mul hl ih

namespace Reverse

structure Atom (n D : ℕ) where
  sign : ℝ
  unit : sign = 1 ∨ sign = -1
  test : Word n → ℝ
  width : Narrow D test
  fixes : ℕ

def attach (g : Word n → ℝ) (hg : Narrow D g) (a : Atom n D) : Atom n D :=
  ⟨a.sign,a.unit,_,narrow_mul hg a.width,a.fixes⟩

def correct (hd : 2 ≤ D) (T : Pattern n) (a : Atom n D) : Atom n D :=
  ⟨-a.sign, by rcases a.unit with h|h <;> simp [h], _,
    narrow_mul (narrow_pattern T hd) a.width, T.vars.card+a.fixes⟩

open Classical in
def expand (hd : 2 ≤ D) : List (Pattern n) → Mask n → List (Atom n D)
  | [], _ => [⟨1, Or.inl rfl, fun _ => 1, ⟨[], by simp, rfl⟩, 0⟩]
  | T::F, r =>
    if T.forced r then []
    else if T.possible r then
      if hw : T.count r < D then
        (expand hd F r).map (attach _ (narrow_clause (T.rest r) hw))
      else
        expand hd F r ++ (expand hd F (T.fill r)).map (correct hd (T.rest r))
    else expand hd F r

def value (l : List (Atom n D)) (x : Word n) :=
  (l.map (fun a => a.sign * a.test x)).sum

theorem value_attach (l : List (Atom n D)) {g} (hg : Narrow D g) (x : Word n) :
    value (l.map (attach g hg)) x = g x * value l x := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [attach]
    ring

theorem value_correct (hd : 2 ≤ D) (T : Pattern n) (l : List (Atom n D)) (x : Word n) :
    value (l.map (correct hd T)) x = -event (T.holds x) * value l x := by
  induction l with
  | nil => simp [value]
  | cons a l ih =>
    simp only [value, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [correct]
    ring

theorem identity (hd : 2 ≤ D) (F : List (Pattern n)) (r : Mask n) (x : Word n) :
    value (expand hd F r) x = cnf F (complete r x) := by
  classical
  induction F generalizing r with
  | nil => simp [value, expand, cnf]
  | cons T F ih =>
    rw [expand, cnf, Pattern.clause]
    split
    · rename_i ht
      simp [value, Pattern.forced_holds ht (agrees_complete r x)]
    split
    · rename_i hp
      split
      · rw [value_attach, ih]
        simp [Pattern.clause, Pattern.holds_iff, hp]
      · have add (l k : List (Atom n D)) : value (l++k) x = value l x + value k x := by
          simp [value]
        rw [add, value_correct, ih, ih]
        by_cases hx : T.holds (complete r x)
        · rw [T.complete_fill r x hx, event_true hx,
            event_true ((T.holds_iff r x).mp hx).2]
          ring
        · have hn : ¬(T.rest r).holds x := fun ht => hx ((T.holds_iff r x).mpr ⟨hp,ht⟩)
          simp [hn,hx]
    · rename_i hp
      simp [Pattern.holds_iff, hp, ih]

def mass (z : ℝ) (l : List (Atom n D)) := (l.map fun a => z^a.fixes).sum

theorem mass_nonneg {z : ℝ} (hz : 0 ≤ z) (l : List (Atom n D)) : 0 ≤ mass z l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    exact add_nonneg (by positivity) ih

theorem mass_correct (hd : 2 ≤ D) (T : Pattern n) (l : List (Atom n D)) (z : ℝ) :
    mass z (l.map (correct hd T)) = z^T.vars.card * mass z l := by
  simp only [mass, List.map_map, Function.comp_def, correct, pow_add, List.sum_map_mul_left]

theorem zero_count (hd : 2 ≤ D) (F : List (Pattern n)) (r : Mask n) :
    mass 0 (expand hd F r) ≤ 1 := by
  induction F generalizing r with
  | nil => simp [mass, expand]
  | cons T F ih =>
    rw [expand]
    split
    · simp [mass]
    split
    · split
      · simpa only [mass, List.map_map, Function.comp_def, attach] using ih r
      · rename_i h
        have ht : 0 < (T.rest r).vars.card := lt_of_lt_of_le (by omega) (not_lt.mp h)
        have add (l k : List (Atom n D)) : mass 0 (l++k) = mass 0 l + mass 0 k := by
          simp [mass]
        rw [add, mass_correct, zero_pow ht.ne', zero_mul, add_zero]
        exact ih r
    · exact ih r

end Reverse
end DNF

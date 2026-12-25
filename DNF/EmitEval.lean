import DNF.Emit

/-! Evaluate the emitted code with four lists of rational registers.
Count each scalar operation, each sequential lookup probe and each
element of a row. A conditional evaluates only the selected branch. -/
namespace DNF.Emit
open Restriction

abbrev Registers := Bank → List ℚ
def view (s : Registers) : Memory := fun b i => (s b)[i]?.getD 0

def scan : List ℚ → ℕ → ℚ × ℕ
  | [],_ => (0,1)
  | a::_,0 => (a,1)
  | _::l,i+1 => let v := scan l i; (v.1,v.2+1)

theorem scan_ok (l : List ℚ) (i : ℕ) :
    (scan l i).1 = l[i]?.getD 0 ∧ (scan l i).2 ≤ i+1 := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons a l ih =>
    cases i with
    | zero => simp [scan]
    | succ i => exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

def replace (s : Registers) (b : Bank) (l : List ℚ) : Registers :=
  fun a => if a = b then l else s a

theorem view_replace (s : Registers) (b : Bank) (l : List ℚ) :
    view (replace s b l) = put (view s) b l := by
  funext a i
  by_cases h : a = b <;> simp [replace,view,put,h]

def values (r : List (ℚ × ℕ)) := r.map Prod.fst
def cost (r : List (ℚ × ℕ)) := (r.map Prod.snd).sum + r.length

def Code.run (s : Registers) : Code → ℚ × ℕ
  | .num i => (i,i+1)
  | .read b i => scan (s b) i
  | .gate o a b =>
    let x := run s a
    let y := run s b
    (o.apply x.1 y.1,x.2+y.2+1)
  | .mux a b c =>
    let p := run s a
    let v := if p.1 = 1 then run s b else run s c
    (v.1,p.2+v.2+1)
  | .sum r =>
    let u := r.map (run s)
    ((values u).sum,cost u+1)
  | .prod r =>
    let u := r.map (run s)
    ((values u).prod,cost u+1)
  | .bind b r e =>
    let u := r.map (run s)
    let v := run (replace s b (values u)) e
    (v.1,cost u+1+v.2)

theorem Code.run_ok (e : Code) (s : Registers) :
    (e.run s).1 = e.eval (view s) ∧ (e.run s).2 ≤ e.size := by
  induction e using Code.rec (motive_2 := fun r => ∀ s : Registers,
      values (r.map (run s)) = r.map (eval (view s)) ∧
      cost (r.map (run s)) ≤ (r.map size).sum + r.length) generalizing s with
  | num i => simp [run,eval,size]
  | read b i => rw [run,eval,size]; exact scan_ok _ _
  | gate o a b ha hb =>
    rw [run,eval,size]
    exact ⟨congrArg₂ o.apply (ha s).1 (hb s).1,Nat.succ_le_succ (Nat.add_le_add (ha s).2 (hb s).2)⟩
  | mux a b c ha hb hc =>
    rw [run,eval,size]
    simp only [(ha s).1]
    split
    · exact ⟨(hb s).1,Nat.succ_le_succ ((Nat.add_le_add (ha s).2 (hb s).2).trans
        (Nat.le_add_right _ _))⟩
    · exact ⟨(hc s).1,Nat.succ_le_succ (Nat.add_le_add ((ha s).2.trans
        (Nat.le_add_right _ _)) (hc s).2)⟩
  | sum r h | prod r h =>
    rw [run,eval,size]
    simp only [(h s).1,true_and]
    exact Nat.succ_le_succ (h s).2
  | bind b r e h he =>
    rw [run,eval,size]
    simp only [(h s).1]
    have q := he (replace s b (r.map (eval (view s))))
    rw [view_replace] at q
    exact ⟨q.1,Nat.add_le_add (Nat.succ_le_succ (h s).2) q.2⟩
  | nil => simp [cost,values]
  | cons a r ha hr =>
    rename_i s
    have z := (hr s).2
    simp only [cost,List.length_map] at z
    constructor
    · simp only [List.map_cons,values,List.cons.injEq,(ha s).1,true_and]
      exact (hr s).1
    · simp only [cost,List.map_cons,List.sum_cons,List.length_cons,List.length_map]
      have := (ha s).2
      omega

end DNF.Emit

import DNF.MeterLine

/-! Traverse a tree of line computations and the prefix of grids selected
by the tape. The counter sums the individual costs returned by the child
calls. A cached table is charged once, including at a change of grid. -/
namespace DNF.Run.LineMeter
open Restriction Color Cartesian Procedure Measured
variable {n κ b m i L B c : ℕ} {p : Procedure n κ}
  (a : LineMeter p c)

def compute : ∀ s : List (Fin b), Seeds p.coins s → (Index κ s → ℚ) →
    Rows n b → Measured ℚ
  | [],_,d,_ => ⟨d Fin.elim0,1⟩
  | j::s,t,d,x =>
    let z := t (0 : Fin (s.length+1))
    let y := gather fun k => compute s (Fin.tail t) (fun r => d (Fin.cons k r))
      (Procedure.insert j (p.site z k) x)
    let v := a.run z y.value (x j)
    ⟨v.value,y.visits + κ*(Traversal.location n κ+1) + v.visits + 1⟩

theorem compute_eq (s : List (Fin b)) (t : Seeds p.coins s) (d : Index κ s → ℚ) (x : Rows n b) :
    (a.compute s t d x).value = p.compute s t d x := by
  induction s generalizing x with
  | nil => rfl
  | cons j s ih =>
    simp only [compute,Procedure.compute,values,a.correct,cache_eq,ih]

theorem compute_le (s : List (Fin b)) (t : Seeds p.coins s) (d : Index κ s → ℚ) (x : Rows n b) :
    (a.compute s t d x).visits ≤
      κ^s.length + calls κ s * (κ*(Traversal.location n κ+1)+c+1) := by
  induction s generalizing x with
  | nil => simp [compute,calls]
  | cons j s ih =>
    rw [compute,calls]
    let D := κ^s.length + calls κ s * (κ*(Traversal.location n κ+1)+c+1)
    refine le_trans (b := Fintype.card (Fin κ)*D + κ*(Traversal.location n κ+1)+c+1) ?_ ?_
    · exact Nat.succ_le_succ (Nat.add_le_add
        (Nat.add_le_add_right (visits_le fun _ => ih _ _ _) _) (a.limit ..))
    · rw [Fintype.card_fin,List.length_cons,pow_succ']
      unfold D
      exact le_of_eq (by ring)

def gridCost (n b m κ c : ℕ) :=
  m^2 * (κ^b + calls κ (List.finRange b) * (κ*(Traversal.location n κ+1)+c+1))

def addrCost (n b κ : ℕ) := b*(Traversal.location n κ+1)+n

variable [NeZero b]

def grid (r : Grid p b m) (d : Addresses b κ → ℚ) (x : Word n) : Measured ℚ :=
  let w := gather fun j : Fin (m^2) => a.compute _ r.2.1 d
    (pack r.1 0 (x,fun k => r.2.2 j k.val))
  ⟨(∑ j, w.value j)/(m^2:ℕ),w.visits⟩

theorem grid_eq (r : Grid p b m) (d : Addresses b κ → ℚ) (x : Word n) :
    (a.grid r d x).value = p.grid r d x := by
  simp only [grid,Procedure.grid,values,compute_eq]

theorem grid_le (r : Grid p b m) (d : Addresses b κ → ℚ) (x : Word n) :
    (a.grid r d x).visits ≤ gridCost n b m κ c := by
  unfold gridCost
  simp only [grid]
  refine le_trans (visits_le fun _ => a.compute_le _ _ _ _) ?_
  rw [Fintype.card_fin,List.length_finRange]

def history : ∀ {i}, (Fin i → Grid p b m) → (Fin i × Addresses b κ → ℚ) →
    Measured (Word n → Measured ℚ)
  | 0,_,_ => ⟨fun _ => ⟨0,0⟩,0⟩
  | i+1,t,v =>
    let prev := history (Fin.tail t) (fun j => v (j.1.succ,j.2))
    let d := gather fun j =>
      let w := prev.value (p.locate (t 0) j)
      ⟨(i*w.value+v (0,j))/(i+1:ℚ), addrCost n b κ + w.visits + 1⟩
    ⟨a.grid (t 0) d.value,prev.visits+d.visits⟩

theorem history_eq (t : Fin i → Grid p b m) (v : Fin i × Addresses b κ → ℚ) (x : Word n) :
    ((a.history t v).value x).value = p.history t v x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => simp only [history,Procedure.history_succ,values,grid_eq,cache_eq,ih]

theorem history_le (t : Fin i → Grid p b m) (v : Fin i × Addresses b κ → ℚ) :
    (a.history t v).visits ≤ i*(κ^b*(addrCost n b κ+gridCost n b m κ c+1)) ∧
      ∀ x, ((a.history t v).value x).visits ≤ gridCost n b m κ c := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    obtain ⟨build,next⟩ := ih (Fin.tail t) (fun j => v (j.1.succ,j.2))
    rw [history,Nat.succ_mul]
    refine ⟨Nat.add_le_add build ?_,fun x => a.grid_le _ _ x⟩
    rw [← Color.queries b κ]
    exact visits_le fun _ => Nat.succ_le_succ (Nat.add_le_add_left (next _) _)

def round (t : Sequence p b m L B) (v : Fin (L^2) × Addresses b κ → ℚ)
    (x : Word n) : Measured Bool :=
  let i := t.1
  let u := fun j : Fin i.val => t.2.1 (j.castLE i.isLt.le)
  let h := a.history u (fun j => v (j.1.castLE i.isLt.le,j.2))
  let w := h.value x
  let cut := (t.2.2.val+1:ℚ)/(2*(L*(B*m^2):ℕ))
  ⟨classify ((1+bound (i.val*w.value/L))/2-cut),h.visits+w.visits+1⟩

theorem round_eq (t : Sequence p b m L B) (v : Fin (L^2) × Addresses b κ → ℚ) (x : Word n) :
    (a.round t v x).value = rounded p t v x := by
  simp only [round,rounded,history_eq]

theorem round_le (t : Sequence p b m L B) (v : Fin (L^2) × Addresses b κ → ℚ) (x : Word n) :
    (a.round t v x).visits ≤
      L^2*(κ^b*(addrCost n b κ+gridCost n b m κ c+1))+gridCost n b m κ c+1 := by
  obtain ⟨h,w⟩ := a.history_le (fun j : Fin t.1.val => t.2.1 (j.castLE t.1.isLt.le))
    (fun j => v (j.1.castLE t.1.isLt.le,j.2))
  exact Nat.succ_le_succ (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ t.1.isLt.le)) (w x))

end DNF.Run.LineMeter

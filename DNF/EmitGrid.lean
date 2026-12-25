import DNF.EmitEngine

/-! At each grid node the children are evaluated once and become the
data bank of the line. Counting their syntax gives a bound linear in
the number of nodes, even with arbitrary re-use inside a line. -/
namespace DNF.Emit
open Restriction Run Color Cartesian
variable {n κ R b m : ℕ} (p : Procedure n κ) (l : Line n p.coins)

abbrev Matrix (n b : ℕ) := Fin b → Fin n → Code

def insert (j : Fin b) (w : Word n) (z : Matrix n b) : Matrix n b :=
  fun i => if i = j then flag ∘ w else z i

def pad [NeZero b] (c : Paint n b) (z : Fin n → Code) (y : Rows n b) : Matrix n b :=
  fun i a => insertCode (Equiv.swap 0 (c a) i) a where
    insertCode (j : Fin b) (a : Fin n) := if j = 0 then z a else flag (y j a)

def compute : ∀ s : List (Fin b), Procedure.Seeds p.coins s → (Index κ s → Code) →
    Matrix n b → Code
  | [],_,d,_ => d Fin.elim0
  | j::s,t,d,x =>
    let z := t (0 : Fin (s.length+1))
    let y := fun k => compute s (Fin.tail t) (fun r => d (Fin.cons k r))
      (insert j (p.site z k) x)
    .bind .data (row y) (l z (x j))

def grid [NeZero b] (r : Grid p b m) (d : Addresses b κ → Code) (z : Fin n → Code) :=
  Code.gate .div (sum fun j : Fin (m^2) => compute p l _ r.2.1 d
    (pad r.1 z (r.2.2 j))) (.num (m^2))

structure GridRoom (R κ b m : ℕ) : Prop where
  length : κ ≤ R
  positive : 1 ≤ κ
  cells : κ^b ≤ R
  directions : b ≤ R
  padding : m^2 ≤ R

variable {p l} [hr : Fact (4 ≤ R)] {s : Memory}

theorem insert_ok {z : Matrix n b} {x : Rows n b}
    (h : ∀ i, Stable s R (z i) (x i)) (j : Fin b) (w : Word n) (i : Fin b) :
    Stable s R (insert j w z i) (Procedure.insert j w x i) := by
  by_cases e : i = j
  · subst i
    simp [insert,Procedure.insert,Equiv.funSplitAt_symm_apply]
    exact fun _ _ => .const _
  · simpa [insert,Procedure.insert,Equiv.funSplitAt_symm_apply,e] using h i

theorem pad_ok [NeZero b] (c : Paint n b) (y : Rows n b) {z : Fin n → Code} {x : Word n}
    (h : Stable s R z x) (i : Fin b) :
    Stable s R (pad c z y i) (pack c 0 (x,fun k => y k.val) i) := by
  intro u hu a
  change Good u R 2 (pad c z y i a) (bit ((Equiv.funSplitAt 0 (Word n)).symm
    (x,fun k => y k.val) (Equiv.swap 0 (c a) i) a))
  by_cases e : Equiv.swap 0 (c a) i = 0
  · simpa [pad,pad.insertCode,Equiv.funSplitAt_symm_apply,e] using h u hu a
  · simpa [pad,pad.insertCode,Equiv.funSplitAt_symm_apply,e] using
      (Bits.const (R := R) (m := u) (y (Equiv.swap 0 (c a) i)) a)

theorem compute_ok (line : OnLine R p l) (a : List (Fin b)) (t : Procedure.Seeds p.coins a)
    (d : Index κ a → Code) (v : Index κ a → ℚ) (z : Matrix n b) (x : Rows n b)
    (hd : ∀ j, Good s R 8 (d j) (v j)) (hv : ∀ j, Arithmetic.Fits (bankBits R) (v j:ℝ))
    (hz : ∀ j, Stable s R (z j) (x j)) :
    Checked s R (κ^a.length*R^8 + calls κ a * (κ+1+R^84))
      (compute p l a t d z) (p.compute a t v x)
      (fun q => Arithmetic.Fits (bankBits R) (q:ℝ) ∧ (a ≠ [] → Arithmetic.Fits (2*R) (q:ℝ))) := by
  induction a generalizing z x with
  | nil =>
    simp only [compute,Procedure.compute,calls,List.length_nil,pow_zero,one_mul,zero_mul,add_zero]
    exact ⟨(hd _).1,(hd _).2,(hd _).3,hv _,fun h => (h rfl).elim⟩
  | cons j a ih =>
    let w := t (0 : Fin (a.length+1))
    let y := fun k => compute p l a (Fin.tail t) (fun r => d (Fin.cons k r))
      (insert j (p.site w k) z)
    let u := fun k => p.compute a (Fin.tail t) (fun r => v (Fin.cons k r))
      (Procedure.insert j (p.site w k) x)
    let D := κ^a.length*R^8 + calls κ a * (κ+1+R^84)
    have child (k) : Checked s R D (y k) (u k)
        (fun q => Arithmetic.Fits (bankBits R) (q:ℝ) ∧
          (a ≠ [] → Arithmetic.Fits (2*R) (q:ℝ))) :=
      ih _ _ _ _ _ (fun _ => hd _) (fun _ => hv _) (insert_ok hz _ _)
    obtain ⟨body,small⟩ := line s w u _ _ (hz j)
    rw [compute,Procedure.compute,cache_eq]
    constructor
    · rw [Code.eval,row_eval (t := y) (fun k => (child k).1)]
      exact body.1
    · rw [Code.size]
      refine (Nat.add_le_add (row_size (t := y) fun k => (child k).2) body.2).trans ?_
      change κ*(D+1)+1+R^84 ≤ _
      rw [List.length_cons,pow_succ',calls]
      unfold D; exact le_of_eq (by ring)
    · exact bind_shared (t := y) (fun k => (child k).1) (fun k => (child k).3)
        (fun k => (child k).4.1) body.3
    · exact ⟨small.up (by unfold bankBits; omega),fun _ => small⟩

theorem grid_ok [NeZero b] (line : OnLine R p l) (h : GridRoom R κ b m)
    (r : Grid p b m) (d : Addresses b κ → Code) (v : Addresses b κ → ℚ)
    (hd : ∀ j, Good s R 8 (d j) (v j)) (hv : ∀ j, Arithmetic.Fits (bankBits R) (v j:ℝ))
    {z : Fin n → Code} {x : Word n}
    (hz : Stable s R z x) :
    Good s R 93 (grid p l r d z) (p.grid r v x) ∧
      Arithmetic.Fits (averageBits R) (p.grid r v x:ℝ) := by
  have nodes : Traversal.Size R 2 (calls κ (List.finRange b)) := by
    refine le_trans (calculation_count _ h.positive) ?_
    rw [List.length_finRange]
    exact (Traversal.Size.basic h.directions).mul (.basic h.cells)
  have bound : κ^(List.finRange b).length*R^8 + calls κ (List.finRange b)*(κ+1+R^84) ≤
      R^90 := by
    rw [List.length_finRange]
    exact (((Traversal.Size.basic h.cells).mul (show Traversal.Size R 8 (R^8) from le_rfl)).add
      (nodes.mul ((Traversal.Size.basic h.length).inc.add
        (show Traversal.Size R 84 (R^84) from le_rfl)))).widen (by decide)
  have ne : List.finRange b ≠ [] := by
    intro e
    exact NeZero.ne b (by simpa using congrArg List.length e)
  let f := fun j : Fin (m^2) => p.compute _ r.2.1 v (pack r.1 0 (x,fun k => r.2.2 j k.val))
  have term (j : Fin (m^2)) :
      Good s R 90 (compute p l _ r.2.1 d (pad r.1 z (r.2.2 j)))
        (f j) ∧ Arithmetic.Fits (2*R) (f j:ℝ) := by
    have a := compute_ok line _ r.2.1 d v _ _ hd hv (pad_ok r.1 (r.2.2 j) hz)
    exact ⟨⟨a.1,a.2.trans bound,a.3⟩,a.4.2 ne⟩
  exact ⟨(Good.sum (by simpa using h.padding) (fun j => (term j).1)).two .div (Good.num h.padding),
    average_fit h.padding f (fun j => (term j).2)⟩

end DNF.Emit

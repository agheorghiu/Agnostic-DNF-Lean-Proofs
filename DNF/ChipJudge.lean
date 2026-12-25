import DNF.ChipDivide
import DNF.EmitValidation

/-! Count validation mistakes using a binary counter. Compare two
candidates lexicographically by error count and then by index. This
removes all division and rational comparisons from validation. -/
namespace DNF.Hardware
open Chip Restriction
variable {n w k : ℕ}

def increment (w : ℕ) : Chip ((.pin ×ₚ .pin) ×ₚ .digits) .digits :=
  let diff := gate (fun x y _ => xor x y) (left ⋙ᶜ left) (left ⋙ᶜ right) (fixed false)
  fork diff (fork right (lit 0)) ⋙ᶜ plus w

def comparePair (w : ℕ) : Chip (Operands ×ₚ Operands) .pin :=
  let later := left ⋙ᶜ sub w ⋙ᶜ right
  fork later right ⋙ᶜ minus w ⋙ᶜ right ⋙ᶜ invert

def mistake (b : Bool × Bool) : ℕ := (xor b.1 b.2).toNat

theorem increment_ok (b : Bool × Bool) (h : k < 2^w) :
    (increment w).run (b,k) = mistake b + k := by
  simp only [increment,run,run_gate,run_plus _ h (Nat.two_pow_pos _),mistake,add_zero]
  exact add_comm _ _

theorem compare_ok {i j a b : ℕ} (hi : i < 2^w) (hj : j < 2^w)
    (ha : a < 2^w) (hb : b < 2^w) :
    (comparePair w).run ((j,i),b,a) = true ↔ a ≤ b ∧ (a = b → i ≤ j) := by
  simp only [comparePair,invert,run,run_sub hj hi,run_minus _ hb ha,run_gate,Port.Value]
  by_cases h : j < i <;> simp [h] <;> omega

def tally (w : ℕ) (l : List (Bool × Bool)) : ℕ :=
  l.foldr (fun b k => (increment w).run (b,k)) 0

theorem tally_ok (l : List (Bool × Bool)) (h : l.length < 2^w) :
    tally w l = (l.map mistake).sum ∧ tally w l ≤ l.length := by
  induction l with
  | nil => simp [tally]
  | cons b l ih =>
    rw [List.length_cons] at h ⊢
    obtain ⟨e,d⟩ := ih (by omega)
    have t : mistake b ≤ 1 := by unfold mistake; cases xor b.1 b.2 <;> decide
    change (increment w).run (b,tally w l) = _ ∧ (increment w).run (b,tally w l) ≤ _
    rw [increment_ok b (by omega),List.map_cons,List.sum_cons,e]
    exact ⟨rfl,(Nat.add_le_add t (e ▸ d : (l.map mistake).sum ≤ l.length)).trans_eq
      (Nat.add_comm 1 l.length)⟩

theorem size_judge (w : ℕ) :
    (increment w).size + (comparePair w).size ≤ 256*(w+1) := by
  have a := size_add w
  have b := size_sub w
  simp only [increment,comparePair,invert,add,sub,size,size_gate] at a b ⊢
  omega

variable (p : Emit.Pool n)

def mistakes (w : ℕ) (f : Word n → Bool) :=
  tally w (List.ofFn fun j => ((p.sample j).2,f (p.sample j).1))

theorem mistakes_ok (h : p.tests < 2^w) (i : Fin p.count) {f : Word n → Bool}
    (ok : ∀ x, f x = ((p.candidate i).predict x).1) :
    mistakes p w f ≤ p.tests ∧
    p.scores.value i = (mistakes p w f : ℚ) / (p.tests:ℚ) := by
  let l := List.ofFn fun j => ((p.sample j).2,f (p.sample j).1)
  have d : l.length = p.tests := List.length_ofFn
  obtain ⟨e,a⟩ := tally_ok l (d.trans_lt h)
  refine ⟨a.trans_eq d,?_⟩
  have val (x y : Bool) : (1-Run.label x*Run.label y)/2 = (mistake (x,y):ℚ) := by
    cases x <;> cases y <;> norm_num [Run.label,mistake]
  change _ = (tally w l : ℚ) / _
  rw [e]
  simp only [l,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ok,Nat.cast_sum,
    Emit.Pool.scores,Run.Meter.scores,Run.Measured.values,Emit.Pool.run,val]

def selectIndex (w : ℕ) (f : Fin p.count → Word n → Bool) :=
  let v := Run.cache fun i => mistakes p w (f i)
  (Numbered.enumerate (Fin p.count)).foldl (fun i j =>
    if (comparePair w).run ((j.val,i.val),v j,v i) then i else j)
    (Run.firstIndex (Fin p.count))

theorem selectIndex_ok (hc : p.count < 2^w) (h : p.tests < 2^w)
    (f : Fin p.count → Word n → Bool) (ok : ∀ i x, f i x = ((p.candidate i).predict x).1) :
    selectIndex p w f = p.index := by
  let v := fun i => mistakes p w (f i)
  have smaller (i) : v i ≤ p.tests := (mistakes_ok p h i (ok i)).1
  have eq (i j : Fin p.count) :
      (comparePair w).run ((j.val,i.val),v j,v i) = true ↔ Run.earlier p.scores.value i j := by
    rw [compare_ok (i.isLt.trans hc) (j.isLt.trans hc)
      ((smaller i).trans_lt h) ((smaller j).trans_lt h),Run.earlier,
      (mistakes_ok p h i (ok i)).2,(mistakes_ok p h j (ok j)).2]
    change _ ↔ (v i:ℚ)/p.tests ≤ (v j:ℚ)/p.tests ∧
      ((v i:ℚ)/p.tests = (v j:ℚ)/p.tests → i.val ≤ j.val)
    by_cases z : p.tests = 0
    · simp [z,show v i = 0 by have := smaller i; omega,show v j = 0 by have := smaller j; omega]
    have pos : (0:ℚ) < p.tests := by exact_mod_cast Nat.pos_of_ne_zero z
    rw [div_le_div_iff_of_pos_right pos,div_left_inj' pos.ne',Nat.cast_le,Nat.cast_inj]
  simp only [selectIndex,Emit.Pool.index,Run.minimum,Run.cache_eq,Run.scan]
  congr 1
  funext i j
  split_ifs with a b c
  · rfl
  · exact (b ((eq i j).mp a)).elim
  · exact (a ((eq i j).mpr c)).elim
  · rfl

end DNF.Hardware

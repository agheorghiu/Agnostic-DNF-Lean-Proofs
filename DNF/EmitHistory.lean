import DNF.EmitGrid

/-! Chain grids with a shared register bank. Each stage reads the preceding
stored row before replacing it. The continuation only receives code for
evaluating the last grid from that row. -/
namespace DNF.Emit
open Restriction Run Color
variable {n κ b m i L B R : ℕ} [NeZero b] (p : Procedure n κ) (l : Line n p.coins)

abbrev Predict (n : ℕ) := (Fin n → Code) → Code

def history : ∀ {i}, (Fin i → Grid p b m) → (Fin i × Addresses b κ → Code) →
    (Predict n → Code) → Code
  | 0,_,_,k => k (fun _ => .num 0)
  | i+1,t,v,k =>
    history (Fin.tail t) (fun j => v (j.1.succ,j.2)) fun prev =>
      let d := fun j => Code.gate .div
        (.gate .add (.gate .mul (.num i) (prev (flag ∘ p.locate (t 0) j))) (v (0,j))) (.num (i+1))
      .bind .history (row d) (k (grid p l (t 0) (load .history)))

def classify (a : Code) := Code.gate .le (.num 0) a

def rounded (t : Sequence p b m L B) (v : Fin (L^2) × Addresses b κ → Code) :=
  let i := t.1
  let u := fun j : Fin i.val => t.2.1 (j.castLE i.isLt.le)
  let cut := Code.gate .div (.num (t.2.2.val+1)) (.num (2*(L*(B*m^2))))
  history p l u (fun j => v (j.1.castLE i.isLt.le,j.2)) fun f =>
    let score := unary .clip (.gate .div (.gate .mul (.num i.val) (f (load .input))) (.num L))
    classify (.gate .sub (.gate .div (.gate .add (.num 1) score) (.num 2)) cut)

variable {p l} [hr : Fact (4 ≤ R)]

omit [NeZero b] in
theorem Good.classify {s : Memory} {a : Code} {d : ℕ} {v : ℚ} (h : Good s R d a v) :
    Good s R (d+1) (Emit.classify a) (bit (Run.classify v)) := by
  apply ((Good.zero.two .le h).up (by omega)).revalue
  simp [Arithmetic.Op.apply,Run.classify,bit]

def Models (s : Memory) (R : ℕ) (f : Predict n) (w : Word n → ℚ) :=
  ∀ z x, Stable s R z x → Good s R 93 (f z) (w x) ∧
    Arithmetic.Fits (averageBits R) (w x:ℝ)

theorem history_ok (line : OnLine R p l) (h : GridRoom R κ b m)
    (t : Fin i → Grid p b m) (v : Fin i × Addresses b κ → Code)
    (y : Fin i × Addresses b κ → ℚ) (hi : i ≤ R)
    (hv : ∀ s j, Good s R 8 (v j) (y j)) (hy : ∀ j, Arithmetic.Fits (2*R) (y j:ℝ))
    (s : Memory) (k : Predict n → Code)
    (r : ℚ) (c : ℕ)
    (hk : ∀ u : Memory, u .input = s .input → ∀ f, Models u R f (p.history t y) →
      (k f).eval u = r ∧ (k f).size ≤ c ∧ Shared R u (k f)) :
    (history p l t v k).eval s = r ∧ (history p l t v k).size ≤ i*R^98+c ∧
      Shared R s (history p l t v k) := by
  induction i generalizing c k with
  | zero =>
    rw [history,zero_mul,zero_add]
    exact hk s rfl _ (fun _ _ _ => ⟨Good.zero.up (by decide),by
      rw [Procedure.history_zero,Rat.cast_zero]; exact Arithmetic.Fits.zero⟩)
  | succ i ih =>
    rw [history,Nat.succ_mul,add_assoc]
    refine ih (Fin.tail t) (fun j => v (j.1.succ,j.2)) (fun j => y (j.1.succ,j.2))
      (by omega) (fun _ _ => hv _ _) (fun _ => hy _) _ _ ?_
    intro u eq prev hp
    let w := p.history (Fin.tail t) (fun j => y (j.1.succ,j.2))
    let z := fun j => (i * w (p.locate (t 0) j) + y (0,j))/(i+1:ℚ)
    let d := fun j => Code.gate .div
      (.gate .add (.gate .mul (.num i) (prev (flag ∘ p.locate (t 0) j))) (v (0,j))) (.num (i+1))
    have hd (j) : Good u R 96 (d j) (z j) := by
      have g := hp _ (p.locate (t 0) j) (fun _ _ => .const _)
      apply ((((Good.num (Nat.le_of_succ_le hi)).two .mul g.1).two .add (hv u (0,j))).two
        .div (Good.num hi)).revalue
      simp only [Arithmetic.Op.apply,Nat.cast_add,Nat.cast_one,z,w]
    let u' := store u .history z
    let f := grid p l (t 0) (load .history)
    have small (j) : Arithmetic.Fits (bankBits R) (z j:ℝ) :=
      history_fit hi (hp _ (p.locate (t 0) j) (fun _ _ => .const _)).2 (hy (0,j))
    have count : Numbered.size (Addresses b κ) ≤ R := by
      rw [Numbered.count,Color.queries]; exact h.cells
    have valid : Models u' R f (p.history t y) := by
      intro a x ha
      rw [Procedure.history_succ,cache_eq]
      exact grid_ok line h (t 0) _ z
        (fun j => (Good.loaded .history z (count.trans (Nat.le_succ _)) j).up (by decide)) small ha
    have last := hk u' ((store_other (by decide) u z).trans eq) f valid
    change (Code.bind .history (row d) (k f)).eval u = r ∧
      (Code.bind .history (row d) (k f)).size ≤ _ ∧ Shared R u (.bind .history (row d) (k f))
    refine ⟨?_,?_,bind_shared (fun j => (hd j).1) (fun j => (hd j).3) small last.2.2⟩
    · rw [Code.eval,row_eval (fun j => (hd j).1)]
      exact last.1
    · rw [Code.size]
      exact Nat.add_le_add (Good.array hd count) last.2.1

theorem rounded_ok (line : OnLine R p l) (h : GridRoom R κ b m) (hn : n ≤ R)
    (hl : L^2 ≤ R) (hb : 2*(L*(B*m^2)) ≤ R) (t : Sequence p b m L B)
    (v : Fin (L^2) × Addresses b κ → Code) (y : Fin (L^2) × Addresses b κ → ℚ)
    (hv : ∀ s j, Good s R 8 (v j) (y j)) (hy : ∀ j, Arithmetic.Fits (2*R) (y j:ℝ))
    (x : Word n) :
    Good (Input x) R 102 (rounded p l t v) (bit (Run.rounded p t y x)) := by
  have hi := t.1.isLt.le.trans hl
  have hL := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans hl
  let u := fun j : Fin t.1.val => t.2.1 (j.castLE t.1.isLt.le)
  let cut := Code.gate .div (.num (t.2.2.val+1)) (.num (2*(L*(B*m^2))))
  let k := fun f : Predict n =>
    let score := unary .clip (.gate .div (.gate .mul (.num t.1.val) (f (load .input))) (.num L))
    classify (.gate .sub (.gate .div (.gate .add (.num 1) score) (.num 2)) cut)
  have out := history_ok line h u (fun j => v (j.1.castLE t.1.isLt.le,j.2))
    (fun j => y (j.1.castLE t.1.isLt.le,j.2)) hi (fun _ _ => hv _ _) (fun _ => hy _) (Input x) k
    (bit (Run.rounded p t y x)) (R^100)
  have e : (rounded p l t v).eval (Input x) = bit (Run.rounded p t y x) ∧
      (rounded p l t v).size ≤ t.1.val*R^98+R^100 ∧ Shared R (Input x) (rounded p l t v) := by
    apply out
    intro s eq f hf
    have w := hf _ x ((input_ok hn x).move eq)
    have cl := (((Good.num hi).two .mul w.1).two .div (Good.num hL)).uni .clip
    have bnd := (Good.num (m := s) ((Nat.succ_le_of_lt t.2.2.isLt).trans hb)).two
      .div (Good.num hb)
    have prob := (Good.one.two .add cl).two .div (Good.num (by have := hr.out; omega : 2 ≤ R))
    have result := (prob.two .sub bnd).classify
    refine ⟨result.1.trans ?_,result.2,result.3⟩
    norm_num [Arithmetic.Op.apply,Run.rounded,Run.bound,u]
  refine ⟨e.1,e.2.1.trans ?_,e.2.2⟩
  exact (((Traversal.Size.basic hi).mul (show Traversal.Size R 98 (R^98) from le_rfl)).add
    (show Traversal.Size R 100 (R^100) from le_rfl)).widen (by decide)

end DNF.Emit

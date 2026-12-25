import DNF.Emit

/-! An interpreter which signals overflow after every scalar operation,
including the individual additions and multiplications in row reductions.
The height budget accounts for the magnitudes of *both* components of a
reduced rational. The bound starts afresh at a certified sharing boundary. -/
namespace DNF.Emit
open Arithmetic
variable {a b d R cap : ℕ} {x y : ℚ} {m : Memory} {e : Code}

def check (cap : ℕ) (q : ℚ) : Option ℚ :=
  if q.num.natAbs ≤ 2^cap ∧ q.den ≤ 2^cap then some q else none

theorem check_ok (h : Fits d (x:ℝ)) (le : d ≤ cap) : check cap x = some x :=
  if_pos (h.up le).sized

def combine (cap : ℕ) (o : Op) (x y : Option ℚ) : Option ℚ := do
  check cap (o.apply (← x) (← y))

def collect : List (Option ℚ) → Option (List ℚ)
  | [] => some []
  | x::l => do return (← x)::(← collect l)

def Code.checked (cap : ℕ) (m : Memory) : Code → Option ℚ
  | .num i => check cap i
  | .read b i => check cap (m b i)
  | .gate o x y => combine cap o (checked cap m x) (checked cap m y)
  | .mux p x y => do
    if (← checked cap m p) = 1 then checked cap m x else checked cap m y
  | .sum r => (r.map (checked cap m)).foldr (combine cap .add) (some 0)
  | .prod r => (r.map (checked cap m)).foldr (combine cap .mul) (some 1)
  | .bind b r e => do
    let v ← collect (r.map (checked cap m))
    checked cap (put m b v) e

theorem op_fit (o : Op) (h : Fits a (x:ℝ)) (k : Fits b (y:ℝ)) :
    Fits (a+b+1) (o.apply x y:ℝ) := by
  cases o <;> simp only [Op.apply]
  · rw [Rat.cast_add]; exact h.add k
  · rw [Rat.cast_sub,sub_eq_add_neg]; exact h.add k.neg
  · rw [Rat.cast_mul]; exact (h.mul k).up (Nat.le_succ _)
  · rw [Rat.cast_div,div_eq_mul_inv]; exact (h.mul k.inv).up (Nat.le_succ _)
  · split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact Fits.one | exact Fits.zero
  · split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact Fits.one | exact Fits.zero
  · split <;> simp only [Rat.cast_one,Rat.cast_zero] <;> first | exact Fits.one | exact Fits.zero
  · simpa [clip] using h.clip.up (by omega : a ≤ a+b+1)
  · split
    · rw [Rat.cast_one]; exact Fits.one
    · rw [Rat.cast_neg,Rat.cast_one]; exact Fits.one.neg
  · rw [Rat.cast_abs]; exact h.abs.up (by omega)
  · rw [Rat.cast_neg]; exact h.neg.up (by omega)

def Ready (R : ℕ) (m : Memory) := ∀ b i, Fits (bankBits R) (m b i:ℝ)

theorem Ready.put {v : List ℚ} (h : Ready R m) (bank : Bank)
    (hv : ∀ q : ℚ, q ∈ v → Fits (bankBits R) (q:ℝ)) : Ready R (Emit.put m bank v) := by
  intro b i
  by_cases e : b = bank
  · rw [Emit.put,if_pos e]
    by_cases hi : i < v.length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact hv _ (List.getElem_mem _)
    · rw [List.getElem?_eq_none (le_of_not_gt hi),Option.getD_none,Rat.cast_zero]
      exact Fits.zero
  · simpa only [Emit.put,if_neg e] using h b i

def NoOverflow (cap d : ℕ) (m : Memory) (e : Code) :=
  Fits (width d e.size) (e.eval m:ℝ) ∧ e.checked cap m = some (e.eval m)

private theorem reduce_row (r : List Code)
    (le : width d ((r.map Code.size).sum+r.length+1) ≤ cap)
    (ok : ∀ e ∈ r, NoOverflow cap d m e) :
    NoOverflow cap d m (.sum r) ∧ NoOverflow cap d m (.prod r) ∧
    collect (r.map (Code.checked cap m)) = some (r.map (Code.eval m)) := by
  induction r with
  | nil =>
    simp only [NoOverflow,Code.eval,Code.checked,List.map_nil,List.sum_nil,List.prod_nil,
      List.foldr_nil,collect,Rat.cast_zero,Rat.cast_one,and_true]
    exact ⟨Fits.zero,Fits.one⟩
  | cons x r ih =>
    have head := ok x List.mem_cons_self
    have size : (List.map Code.size (x::r)).sum + (x::r).length + 1 =
        x.size + ((r.map Code.size).sum+r.length+1) + 1 := by
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
    rw [size] at le
    obtain ⟨s,p,t⟩ := ih ((width_mono (by omega)).trans le) (fun e h => ok e (by simp [h]))
    have add := head.1.add s.1
    have mul := (head.1.mul p.1).up (Nat.le_add_right _ 1)
    simp only [Code.size,Code.eval,width_join] at add mul
    simp only [NoOverflow,Code.size,Code.eval,Code.checked] at s p ⊢
    rw [size]
    simp only [List.map_cons,List.sum_cons,List.prod_cons,List.foldr_cons,head.2,s.2,p.2,
      collect,t,combine,Option.bind_eq_bind,Option.bind,Op.apply]
    rw [Rat.cast_add,Rat.cast_mul]
    exact ⟨⟨add,check_ok (by rw [Rat.cast_add]; exact add) le⟩,
      ⟨mul,check_ok (by rw [Rat.cast_mul]; exact mul) le⟩,rfl⟩

theorem Shared.checked (h : Shared R m e) (ready : Ready R m)
    (le : width (bankBits R) e.size ≤ cap) : NoOverflow cap (bankBits R) m e := by
  induction h with
  | @num m i =>
    have f : Fits (width (bankBits R) (Code.num i).size) ((i:ℚ):ℝ) := by
      rw [Rat.cast_natCast]
      exact Fits.nat (power_limit (by rw [Code.size,width]; omega))
    rw [NoOverflow,Code.eval,Code.checked]
    exact ⟨f,check_ok f le⟩
  | @read m b i =>
    have f := (ready b i).up (show bankBits R ≤ width (bankBits R) (Code.read b i).size by
      rw [width,mul_add,mul_one]; omega)
    rw [NoOverflow,Code.eval,Code.checked]
    exact ⟨f,check_ok f le⟩
  | @gate _ o _ _ hx hy ih ik =>
    rw [Code.size] at le
    have x := ih ready ((width_mono (by omega)).trans le)
    have y := ik ready ((width_mono (by omega)).trans le)
    rw [NoOverflow,Code.eval,Code.size,Code.checked,x.2,y.2]
    have f := op_fit o x.1 y.1
    rw [width_join] at f
    exact ⟨f,check_ok f le⟩
  | mux hp hx hy ip ih ik =>
    rw [Code.size] at le
    have p := ip ready ((width_mono (by omega)).trans le)
    have x := ih ready ((width_mono (by omega)).trans le)
    have y := ik ready ((width_mono (by omega)).trans le)
    rw [NoOverflow,Code.eval,Code.size,Code.checked,p.2]
    simp only [Option.bind_eq_bind,Option.bind]
    split
    · exact ⟨x.1.up (width_mono (by omega)),x.2⟩
    · exact ⟨y.1.up (width_mono (by omega)),y.2⟩
  | @sum m r _ ih | @prod m r _ ih =>
    rw [Code.size] at le
    have results := reduce_row (m := m) r le fun f hf => ih f hf ready
      ((width_mono (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := Code.size) hf)
                       omega)).trans le)
    first | exact results.1 | exact results.2.1
  | @bind m b r e _ hv _ ih body =>
    rw [Code.size] at le
    have small := (width_mono (Nat.le_add_right _ e.size)).trans le
    have results := reduce_row (m := m) r small fun f hf => ih f hf ready
      ((width_mono (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := Code.size) hf)
                       omega)).trans small)
    have out := body (ready.put b hv) ((width_mono (Nat.le_add_left _ _)).trans le)
    rw [NoOverflow,Code.eval,Code.size,Code.checked,results.2.2]
    exact ⟨out.1.up (width_mono (Nat.le_add_left _ _)),out.2⟩

end DNF.Emit

import DNF.Condition
import DNF.Cartesian

/-! A product cube with padded rows. Coloring bit i with j means only
entry i in row j is read by the lifted target. This lets every row use
the same line tape, even when a color is empty. -/
noncomputable section
open Finset
namespace DNF.Color
open Restriction Cartesian
variable {n b κ : ℕ}
abbrev Paint (n b : ℕ) := Fin n → Fin b
abbrev Rows (n b : ℕ) := Fin b → Word n
abbrev Rest (n : ℕ) (i : Fin b) := {j // j ≠ i} → Word n

def read (c : Paint n b) (v : Rows n b) : Word n := fun k => v (c k) k

def rows (μ : Law (Line (Word n) κ)) (i : Fin b) : Block (Rows n b) κ where
  A := Word n
  Z := Rest n i
  join := (Equiv.prodComm _ _).trans (Equiv.funSplitAt i (Word n)).symm
  tape := μ

theorem partition (μ : Law (Line (Word n) κ)) : Partition (rows μ) (List.finRange b) := by
  constructor
  · exact fun _ _ h => funext fun i => h i (List.mem_finRange _)
  · intro i j h u x
    change (Equiv.funSplitAt j (Word n)).symm (u,fun k => x k.val) i = x i
    simp [Equiv.funSplitAt_symm_apply,h]

def rotate (c : Paint n b) (i : Fin b) (v : Rows n b) : Rows n b :=
  fun j k => v (Equiv.swap i (c k) j) k

theorem rotate_twice (c : Paint n b) (i : Fin b) : Function.Involutive (rotate c i) :=
  fun v => funext fun j => funext fun k => congrArg (fun z => v z k) (Equiv.swap_apply_self i (c k) j)

def pack (c : Paint n b) (i : Fin b) : Word n × Rest n i ≃ Rows n b :=
  (Equiv.funSplitAt i (Word n)).symm.trans ((rotate_twice c i).toPerm _)

theorem unpack (c : Paint n b) (i : Fin b) (x : Word n) (z : Rest n i) :
    read c (pack c i (x,z)) = x := by
  funext k
  change (Equiv.funSplitAt i (Word n)).symm (x,z) (Equiv.swap i (c k) (c k)) k = x k
  simp [Equiv.funSplitAt_symm_apply]

theorem read_uniform (c : Paint n b) (i : Fin b) (f : Word n → ℝ) :
    (uniform (Rows n b)).avg (fun v => f (read c v)) = (uniform (Word n)).avg f := by
  rw [← uniform_equiv (pack c i),uniform_prod]
  simp only [unpack,Law.const]

def mask (i : Fin b) (c : Paint n b) (x : Word n) : Mask n :=
  fun k => if c k = i then none else some (x k)

theorem slice (μ : Law (Line (Word n) κ)) (c : Paint n b) (i : Fin b) (v : Rows n b)
    (f : Word n → ℝ) :
    (rows μ i).slice (f ∘ read c) (((rows μ i).join.symm v).1) =
      f ∘ complete (mask i c (read c v)) := by
  funext x
  apply congrArg f
  funext k
  change (Equiv.funSplitAt i (Word n)).symm (x,fun j => v j.val) (c k) k = _
  by_cases h : c k = i <;> simp [Equiv.funSplitAt_symm_apply,h,complete,mask,read]

variable [NeZero b]
def rate (b : ℕ) [NeZero b] : Rate :=
  ⟨1/b,by positivity,(div_le_one (Nat.cast_pos.mpr (NeZero.pos b) : (0:ℝ) < b)).mpr
    (by exact_mod_cast NeZero.pos b)⟩

private theorem site (i : Fin b) (z : Option Bool) :
    (∑ a : Fin b, ∑ x : Bool, (1/(Fintype.card (Fin b):ℝ)) * (1/Fintype.card Bool) *
      event ((if a = i then none else some x) = z)) = wt (1-(rate b).val) z := by
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← add_sum_erase _ _ (mem_univ i)]
  have e (a : Fin b) (ha : a ∈ univ.erase i) :
      (∑ x : Bool, (1/(Fintype.card (Fin b):ℝ)) * (1/Fintype.card Bool) *
        event ((if a = i then none else some x) = z)) =
      ∑ x : Bool, (1/(Fintype.card (Fin b):ℝ)) * (1/Fintype.card Bool) *
        event (some x = z) := by simp [(mem_erase.mp ha).1]
  rw [sum_congr rfl e,sum_const,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (NeZero.pos b)]
  cases z with
  | none => simp [wt,rate]; ring
  | some y => cases y <;> simp [wt,rate] <;> field_simp

theorem mask_law (i : Fin b) (g : Mask n → ℝ) :
    (uniform (Paint n b)).avg (fun c => (uniform (Word n)).avg (fun x => g (mask i c x))) =
      ((rate b).coin n).avg g := by
  unfold Rate.coin Switch.random
  simp only [uniform_density,density]
  refine (product_map_two (fun _ (_ : Fin b) => 1/(Fintype.card (Fin b):ℝ))
    (fun _ (_ : Bool) => 1/(Fintype.card Bool:ℝ))
    (fun _ a x => if a = i then none else some x) g).trans ?_
  simp_rw [site]

def lineMask (i : Fin b) (c : Paint n b) (z : Rest n i) :=
  mask i c (read c ((Equiv.funSplitAt i (Word n)).symm ((fun _ => false),z)))

omit [NeZero b] in
theorem lineMask_eq (i : Fin b) (c : Paint n b) (v : Rows n b) :
    lineMask i c (fun j => v j.val) = mask i c (read c v) := by
  funext k
  by_cases h : c k = i <;> simp [lineMask,mask,read,h,Equiv.funSplitAt_symm_apply]

theorem lineMask_law (i : Fin b) (g : Mask n → ℝ) :
    (uniform (Paint n b)).avg (fun c => (uniform (Rest n i)).avg
      (fun z => g (lineMask i c z))) = ((rate b).coin n).avg g := by
  rw [← mask_law i]
  apply Law.congr
  intro c
  rw [← read_uniform c i (fun x => g (mask i c x))]
  have k := uniform_equiv (Equiv.funSplitAt i (Word n)) (fun u => g (lineMask i c u.2))
  rw [uniform_prod] at k
  simpa only [Equiv.funSplitAt_apply,lineMask_eq,Law.const] using k.symm

omit [NeZero b] in
theorem slice_eq (μ : Law (Line (Word n) κ)) (i : Fin b) (c : Paint n b) (z : Rest n i)
    (f : Word n → ℝ) :
    (rows μ i).slice (f ∘ read c) z = f ∘ complete (lineMask i c z) := by
  let v := (rows μ i).join (z,fun _ => false)
  have k := slice μ c i v f
  rw [show ((rows μ i).join.symm v).1 = z by simp [v]] at k
  exact k

end DNF.Color

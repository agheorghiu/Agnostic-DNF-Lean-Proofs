import DNF.Arithmetic
import Mathlib.Data.Rat.Lemmas

/-! A rational register machine. The evaluator only uses rationals, natural
indices and a finite instruction set. The real semantics is used in proofs. -/
namespace DNF.Arithmetic
variable {I : Type} {a b : ℕ}

abbrev Wire (I : Type) := I ⊕ ℕ

inductive Op
  | add | sub | mul | div | lt | le | eq | clip | sign | abs | neg
  deriving DecidableEq

def Op.apply : Op → ℚ → ℚ → ℚ
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .lt, x, y => if x < y then 1 else 0
  | .le, x, y => if x ≤ y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0
  | .clip, x, _ => max (-1) (min x 1)
  | .sign, x, _ => if 0 ≤ x then 1 else -1
  | .abs, x, _ => |x|
  | .neg, x, _ => -x

inductive Instruction (I : Type)
  | lit (c : ℚ)
  | gate (op : Op) (x y : Wire I)

def read (v : I → ℚ) (m : List ℚ) : Wire I → ℚ :=
  Sum.elim v (fun i => m[i]?.getD 0)

def runGate (v : I → ℚ) (m : List ℚ) : Instruction I → ℚ
  | .lit c => c
  | .gate op x y => op.apply (read v m x) (read v m y)

def run (v : I → ℚ) (m : List ℚ) (p : List (Instruction I)) :=
  p.foldl (fun s i => runGate v s i :: s) m

structure Program (I : Type) where
  body : List (Instruction I)
  out : Wire I

def Program.eval (p : Program I) (v : I → ℚ) := read v (run v [] p.body) p.out

def Sized (a : ℕ) (v : ℚ) := v.num.natAbs ≤ 2^a ∧ v.den ≤ 2^a

theorem Fits.sized {v : ℚ} (h : Fits a (v:ℝ)) : Sized a v := by
  obtain ⟨n,d,hn,hd,ne,e⟩ := h
  have k : v = Rat.divInt n d := by
    rw [Rat.divInt_eq_div]
    exact_mod_cast e
  obtain ⟨c,rfl,rfl⟩ := Rat.num_den_mk ne k
  have hc : 1 ≤ |c| := by
    have h : c ≠ 0 := left_ne_zero_of_mul ne
    have := abs_pos.mpr h
    omega
  rw [abs_mul] at hn hd
  have p : |v.num| ≤ (2:ℤ)^a := (le_mul_of_one_le_left (abs_nonneg _) hc).trans hn
  have q : |(v.den:ℤ)| ≤ (2:ℤ)^a := (le_mul_of_one_le_left (abs_nonneg _) hc).trans hd
  rw [← Int.natCast_natAbs] at p
  rw [abs_of_nonneg (by positivity)] at q
  exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩

theorem Fits.rational {x : ℝ} (h : Fits a x) : ∃ v : ℚ, (v:ℝ) = x := by
  obtain ⟨n,d,_,_,_,rfl⟩ := h
  exact ⟨(n:ℚ)/d,by push_cast; rfl⟩

theorem Unary.code {op} (o : Unary op) :
    ∃ i : Op, ∀ v : ℚ, (i.apply v v : ℝ) = op v := by
  cases o with
  | clip => exact ⟨.clip,fun v => by simp [Op.apply,DNF.clip]⟩
  | sign => exact ⟨.sign,fun v => by by_cases h : 0 ≤ v <;> simp [Op.apply,sgn,h]⟩
  | abs => exact ⟨.abs,fun v => by simp [Op.apply]⟩
  | neg => exact ⟨.neg,fun v => by simp [Op.apply]⟩

theorem Binary.code {op} (o : Binary op) :
    ∃ i : Op, ∀ v w : ℚ, (i.apply v w : ℝ) = op v w := by
  cases o with
  | add => exact ⟨.add,fun v w => by simp [Op.apply]⟩
  | sub => exact ⟨.sub,fun v w => by simp [Op.apply]⟩
  | mul => exact ⟨.mul,fun v w => by simp [Op.apply]⟩
  | div => exact ⟨.div,fun v w => by simp [Op.apply]⟩
  | lt => exact ⟨.lt,fun v w => by simp [Op.apply,event,apply_ite]⟩
  | le => exact ⟨.le,fun v w => by simp [Op.apply,event,apply_ite]⟩
  | eq => exact ⟨.eq,fun v w => by simp [Op.apply,event,apply_ite]⟩

theorem Unary.fits {op x} (o : Unary op) (h : Fits a x) : Fits a (op x) := by
  cases o with
  | clip => exact h.clip
  | sign => exact Fits.sign (sign_sgn id x)
  | abs => exact h.abs
  | neg => exact h.neg

theorem Binary.fits {op x y} (o : Binary op) (h : Fits a x) (k : Fits b y) :
    Fits (a+b+1) (op x y) := by
  cases o with
  | add => exact h.add k
  | sub => simpa only [sub_eq_add_neg] using h.add k.neg
  | mul => exact (h.mul k).up (Nat.le_succ _)
  | div => simpa only [div_eq_mul_inv] using (h.mul k.inv).up (Nat.le_succ _)
  | lt | le | eq => exact Fits.indicator _

/-- Bit-height budget for the registers of a circuit with `a` gates,
when inputs, constants and shared arrays have height at most `d`. -/
def width (d a : ℕ) := d*(a+1)+a

theorem width_mono {d : ℕ} (le : a ≤ b) : width d a ≤ width d b := by
  unfold width; gcongr

theorem width_join (d a b : ℕ) : width d a + width d b + 1 = width d (a+b+1) := by
  unfold width; ring

end DNF.Arithmetic

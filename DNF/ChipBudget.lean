import DNF.ChipProgram
import DNF.ChipJudge
import DNF.EmitLimits
import Mathlib.Data.Nat.Sqrt

/-! A single bit width and gate budget from the public work allowance.
Successive integer square roots round the 512th root down exactly. We
can thus use one width even if the proof only furnishes a smaller cap
for each transcript. -/
namespace DNF.Hardware
open Restriction Run.Traversal
variable {n t R : ℕ}

def root : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => root j (Nat.sqrt x)

theorem le_root (a j x : ℕ) : a ≤ root j x ↔ a^(2^j) ≤ x := by
  induction j generalizing x with
  | zero => simp [root]
  | succ j ih => rw [root,ih,Nat.le_sqrt',pow_succ 2 j,pow_mul]

def base (t : ℕ) := root 9 t
def width (t : ℕ) := base t ^ 112 + 1
def gates (t : ℕ) := base t ^ 102 * Chip.cost (width t) + 4
def judgeBits (p : Emit.Pool n) := p.count+p.tests+1

/-- One construction per candidate, one validation call per example,
and one final prediction. Each evaluation charges three references per
gate and one for the output. The two counter circuits are charged in full
at each call, even where only one is needed. -/
def work (p : Emit.Pool n) (t : ℕ) :=
  p.calls * (4 * gates t + 1 + ((increment (judgeBits p)).size + (comparePair (judgeBits p)).size))

theorem counts (p : Emit.Pool n) : p.count ≤ p.calls ∧ p.tests ≤ p.calls :=
  ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos p.tests)).trans (Nat.le_succ _),
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (NeZero.pos p.count)).trans (Nat.le_succ _))⟩

set_option exponentiation.threshold 512 in
theorem unit_size (B : ℕ) [hr : Fact (4 ≤ B)] :
    Size B 451 (B^102 * Chip.cost (B^112+1) + 4) := by
  have two : Size B 1 2 := Size.basic (by have := hr.out; omega)
  have a : Size B 112 (B^112) := le_rfl
  have b : Size B 113 (B^112+1+1) := by
    rw [add_assoc]
    exact a.add two
  have cubic : Size B (113*3) ((B^112+1+1)^3) := by
    rw [Size,pow_mul]
    exact Nat.pow_le_pow_left b _
  have c : Size B 9 100000 :=
    le_trans (by decide : 100000 ≤ (4:ℕ)^9) (Nat.pow_le_pow_left hr.out _)
  have d : Size B 102 (B^102) := le_rfl
  exact (d.mul (c.mul cubic)).add (.basic hr.out)

set_option exponentiation.threshold 512 in
theorem work_size (B : ℕ) (p : Emit.Pool n) [hr : Fact (4 ≤ B)] (h : p.calls ≤ B ^ 49) :
    Size B 504 (p.calls * (4 * (B^102 * Chip.cost (B^112+1) + 4) + 1 +
      ((increment (judgeBits p)).size + (comparePair (judgeBits p)).size))) := by
  have c : Size B 49 p.calls := h
  have i : Size B 49 p.count := (counts p).1.trans h
  have j : Size B 49 p.tests := (counts p).2.trans h
  have a : Size B 4 256 := Nat.pow_le_pow_left hr.out 4
  have l : Size B 56 ((increment (judgeBits p)).size + (comparePair (judgeBits p)).size) :=
    (size_judge _).trans (a.mul (i.add j).inc.inc)
  have op := ((Size.basic hr.out).mul (unit_size B)).inc.add l
  exact (c.mul op).widen (by decide)

set_option exponentiation.threshold 512 in
theorem work_le (p : Emit.Pool n) [Fact (4 ≤ base t)] (h : p.calls ≤ base t ^ 49) :
    work p t ≤ t := by
  have b : base t ^ 512 ≤ t := (le_root (base t) 9 t).mp le_rfl
  exact le_trans ((work_size (base t) p h).widen (by decide : 504 ≤ 512)) b

def Safe (p : Emit.Pool n) (t : ℕ) :=
  work p t ≤ t ∧ ∀ i, (p.candidate i).size * Chip.cost (width t) + 4 ≤ gates t ∧
    ∀ x : Word n, ((build n (gates t) (width t) (p.candidate i)).eval x).1 =
      ((p.candidate i).predict x).1

set_option exponentiation.threshold 512 in
theorem safe {p : Emit.Pool n} (h : p.Within t) : Safe p t := by
  obtain ⟨_,cap,_,check,_,R,hr,_,bound,rfl,calls,sz⟩ := h
  have le : R ≤ base t := (le_root R 9 t).mpr bound
  letI : Fact (4 ≤ base t) := ⟨hr.trans le⟩
  refine ⟨work_le p (calls.trans (Nat.pow_le_pow_left le _)),fun i => ?_⟩
  have limit : (p.candidate i).size * Chip.cost (width t) + 4 ≤ gates t :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ ((sz i).trans (Nat.pow_le_pow_left le _))) _
  exact ⟨limit,fun x => build_ok (Nat.lt_succ_of_le (Nat.pow_le_pow_left le _)) limit
    ((check i).2 x)⟩

theorem budget {p : Emit.Pool n} (h : Safe p t) : gates t ≤ t := by
  have a : 0 < p.calls := Nat.succ_pos _
  exact le_trans (by omega : gates t ≤ 4*gates t+1+
    ((increment (judgeBits p)).size+(comparePair (judgeBits p)).size))
    ((Nat.le_mul_of_pos_left _ a).trans h.1)

end DNF.Hardware

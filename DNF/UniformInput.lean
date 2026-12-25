import DNF.UniformLearners
import DNF.UniformParity
import DNF.UniformMachine

/-! Concrete public inputs. Each family has one program, even as the
dimension, depth, accuracy, confidence and size bounds vary. The
input contains no algorithm, time scale, table, or circuit. -/
namespace DNF.Uniform
open Restriction Run Cost Data

inductive Family
  | dnf | width | ac | main | trade | threshold | sparse | parity
  deriving DecidableEq, Repr

structure Public where
  n : ℕ
  s : ℕ
  ε : ℚ
  δ : ℚ
  d : ℕ := 0
  D : ℕ := 0
  W : ℚ := 1
  signed : Bool := false
  deriving Repr

namespace Public
def number (q : ℚ) := pair (num q.num.toNat) (num q.den)
def height (q : ℚ) := max (lg q.num.toNat) (lg q.den)
def input (x : Public) :=
  pair (pair (num x.n) (num x.s)) (pair (pair (num x.d) (num x.D))
    (pair (pair (number x.ε) (number x.δ)) (pair (number x.W) (bit x.signed))))
def size (x : Public) :=
  max (max (max x.n (lg x.s)) (max x.d (lg x.D)))
    (max (max (height x.ε) (height x.δ)) (height x.W))
def m (x : Public) := Circuit.positions x.s (x.d+2)
def u (x : Public) := Schedule.U x.s x.ε
def width (x : Public) := x.s+Schedule.bits (1/x.ε)+2
def wide (x : Public) := Agnostic.wide x.d x.u

structure Valid (f : Family) (x : Public) : Prop where
  pos : 0 < (x.ε:ℝ)
  conf : 0 < (x.δ:ℝ)
  weight : 1 ≤ (x.W:ℝ)
  unit : f ≠ .parity → (x.ε:ℝ) ≤ 1
  args : match f with
    | .dnf | .width => 1 ≤ x.s ∧ x.d = 0 ∧ x.D = 0 ∧ x.W = 1
    | .ac | .main => 1 ≤ x.s ∧ x.D = 0 ∧ x.W = 1
    | .trade | .sparse => 2 ≤ x.D ∧ x.D ≤ Switch.residualDepth x.m
    | .threshold => x.D = 0
    | .parity => x.d = 0 ∧ x.D = 0 ∧ x.W = 1

def plan (x : Public) : Family → Program
  | .dnf => .agnostic 0 (x.u+2) x.ε x.δ
  | .width => .agnostic 0 x.width x.ε x.δ
  | .ac => .agnostic x.d x.wide x.ε x.δ
  | .main => .realizable x.s x.d x.ε x.δ
  | .trade => .trade x.m x.d x.D x.W x.ε x.δ
  | .threshold => .threshold x.m x.d x.W x.ε x.δ
  | .sparse => .sparse x.m x.d x.D x.W x.ε x.δ
  | .parity => .short x.signed x.s x.ε x.δ

def learner (x : Public) (f : Family) := (x.plan f).execute x.n

noncomputable def exponent (x : Public) : Family → ℕ
  | .dnf => agnE 0 (x.u+2) x.ε
  | .width => agnE 0 x.width x.ε
  | .ac => agnE x.d x.wide x.ε
  | .main => mainE x.s x.d x.ε
  | .trade => tradeE x.m x.d x.D x.W x.ε
  | .threshold => fastE x.m x.d x.W x.ε
  | .sparse => sparseE x.m x.d x.D x.W x.ε
  | .parity => 0

noncomputable def budget (x : Public) (f : Family) :=
  if f = .parity then Schedule.properLimit x.n x.s x.ε x.δ
  else allowance x.n (x.exponent f) x.δ

noncomputable def domain (f : Family) : Domain :=
  ⟨Subtype (Valid f),fun x => max x.val.size (x.val.budget f),fun x => x.val.input⟩

variable {f : Family}
theorem small (f : Family) : Poly (domain f) (fun x => x.val.size) :=
  (Poly.scale _).mono fun _ => le_max_left _ _
theorem enough (f : Family) : Poly (domain f) (fun x => x.val.budget f) :=
  (Poly.scale _).mono fun _ => le_max_right _ _

theorem dimension (f : Family) : Count (domain f) (fun x => x.val.n) :=
  ⟨(Fast.input _).fst.fst,(small f).mono fun _ =>
    le_max_of_le_left (le_max_of_le_left (le_max_left ..))⟩
theorem complexity (f : Family) : Num (domain f) (fun x => x.val.s) :=
  ⟨(Fast.input _).fst.snd,(small f).mono fun _ =>
    le_max_of_le_left (le_max_of_le_left (le_max_right ..))⟩
theorem depth (f : Family) : Count (domain f) (fun x => x.val.d) :=
  ⟨(Fast.input _).snd.fst.fst,(small f).mono fun _ =>
    le_max_of_le_left (le_max_of_le_right (le_max_left ..))⟩
theorem cutoff (f : Family) : Num (domain f) (fun x => x.val.D) :=
  ⟨(Fast.input _).snd.fst.snd,(small f).mono fun _ =>
    le_max_of_le_left (le_max_of_le_right (le_max_right ..))⟩
theorem positions (f : Family) : Num (domain f) (fun x => x.val.m) :=
  (complexity f).positions (depth f).succ.succ
theorem sign (f : Family) : Idx (domain f) (fun x => x.val.signed) :=
  .ofBool (.ofBit (Fast.input _).snd.snd.snd.snd)

theorem readRatio {X : Domain} {v : X → ℚ} (h : Fast X (fun x => number (v x)))
    (s : Poly X (fun x => height (v x))) (g : ∀ x, 0 ≤ (v x:ℝ)) : Ratio X v := by
  refine ⟨fun x => (v x).num.toNat,fun x => (v x).den,
    ⟨h.fst,s.mono fun _ => le_max_left ..⟩,⟨h.snd,s.mono fun _ => le_max_right ..⟩,
    fun _ => Rat.den_pos _,fun x => ?_⟩
  have t := Rat.num_nonneg.mpr (show 0 ≤ v x by exact_mod_cast g x)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg t,Rat.num_div_den]
theorem err (f : Family) : Ratio (domain f) (fun x => x.val.ε) :=
  readRatio (Fast.input _).snd.snd.fst.fst ((small f).mono fun _ =>
    le_max_of_le_right (le_max_of_le_left (le_max_left ..)))
    fun x => x.property.pos.le
theorem conf (f : Family) : Ratio (domain f) (fun x => x.val.δ) :=
  readRatio (Fast.input _).snd.snd.fst.snd ((small f).mono fun _ =>
    le_max_of_le_right (le_max_of_le_left (le_max_right ..)))
    fun x => x.property.conf.le
theorem weight (f : Family) : Ratio (domain f) (fun x => x.val.W) :=
  readRatio (Fast.input _).snd.snd.snd.fst ((small f).mono fun _ =>
    le_max_of_le_right (le_max_right ..))
    fun x => le_trans zero_le_one x.property.weight
theorem rates (f : Family) (h : f ≠ .parity) :
    Rates (domain f) (fun x => x.val.ε) (fun x => x.val.δ) :=
  ⟨err f,conf f,fun x => x.property.pos,fun x => x.property.unit h,fun x => x.property.conf⟩
theorem amt (f : Family) : Count (domain f) (fun x => x.val.u) :=
  (complexity f).U (err f)
theorem limit (f : Family) (h : f ≠ .parity) :
    Poly (domain f) (fun x => allowance x.val.n (x.val.exponent f) x.val.δ) :=
  (enough f).mono fun _ => by rw [budget,if_neg h]

set_option maxHeartbeats 1000000 in
theorem training (f : Family) : Trains (domain f) (fun x => x.val.learner f) := by
  cases f <;> simp only [learner,plan]
  · exact Uniform.agnostic (dimension .dnf) (.const 0) (amt .dnf).succ.succ.big
      (fun _ => Nat.le_add_left ..) (rates .dnf (by decide)) (limit .dnf (by decide))
  · have v := (complexity .width).add (((Ratio.const 1).div (err .width)).bits.big)
    exact Uniform.agnostic (dimension .width) (.const 0) v.succ.succ
      (fun _ => Nat.le_add_left ..) (rates .width (by decide)) (limit .width (by decide))
  · exact Uniform.agnostic (dimension .ac) (depth .ac) ((depth .ac).wide (amt .ac)).big
      (fun x => (by omega : 2 ≤ 3+x.val.u).trans (Agnostic.wide_room _ _))
      (rates .ac (by decide)) (limit .ac (by decide))
  · exact Uniform.realizable (dimension .main) (complexity .main) (depth .main)
      (rates .main (by decide)) (limit .main (by decide))
  · have g := (cutoff .trade).count ((positions .trade).depth.bound.mono fun x => x.property.args.2)
    exact Uniform.trade (dimension .trade) (positions .trade) (depth .trade) g (fun x => x.property.args.1)
      (weight .trade) (fun x => x.property.weight) (rates .trade (by decide)) (limit .trade (by decide))
  · exact Uniform.threshold (dimension .threshold) (positions .threshold) (depth .threshold)
      (weight .threshold) (fun x => x.property.weight) (rates .threshold (by decide))
      (limit .threshold (by decide))
  · have g := (cutoff .sparse).count ((positions .sparse).depth.bound.mono fun x => x.property.args.2)
    exact Uniform.sparse (dimension .sparse) (positions .sparse) (depth .sparse) g (fun x => x.property.args.1)
      (weight .sparse) (fun x => x.property.weight) (rates .sparse (by decide)) (limit .sparse (by decide))
  · have p := enough .parity
    simp only [budget,if_true] at p
    simp only [Program.execute]
    exact Uniform.parity (dimension .parity) (complexity .parity) (err .parity) (conf .parity)
      (fun x => x.property.pos) (fun x => x.property.conf) (sign .parity) p

theorem uniform (f : Family) : ∃ M : Machine, ∃ k : ℕ, ∀ x : Public, Valid f x →
    M.Implements x.input (x.learner f) ((max x.size (x.budget f) + 2)^k) := by
  obtain ⟨M,k,h⟩ := (training f).uniform
  exact ⟨M,k,fun x hx => h ⟨x,hx⟩⟩
end Public
end DNF.Uniform

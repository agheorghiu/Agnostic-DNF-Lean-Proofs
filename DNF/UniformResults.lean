import DNF.UniformBounds
import DNF.UniformLength
import DNF.UniformIO

/-! The uniform machine and the statistical guarantees refer to the
same experiment. The oracle is called at each position of the emitted
batch. The success event tests the deterministic function represented by
the actual returned data. -/
noncomputable section
namespace DNF.Uniform
open Restriction Circuit

abbrev Distribution (n : ℕ) := Score (Word n) → Law (Hyp (Word n))

def Success {n : ℕ} (f : Family) (s d : ℕ) (signed : Bool) (W ε δ : ℝ)
    (μ : Distribution n) : Prop :=
  match f with
  | .dnf => Results.Competitive (Agnostic.Size s) ε δ μ
  | .width => Results.Competitive (Simple s) ε δ μ
  | .ac => Results.Competitive (Computes s (d+2)) ε δ μ
  | .main => ∀ Y : Hyp (Word n), (∃ g, Computes s (d+3) g ∧ Y = Agnostic.sign g) →
      (μ (Threshold.label Y)).prob (fun h => ε < risk Y.val h.val) ≤ δ
  | .trade | .threshold | .sparse => ∀ Y : Hyp (Word n), Nonempty (MarginCircuit Y s (d+2) W) →
      (μ (Threshold.label Y)).prob (fun h => ε < risk Y.val h.val) ≤ δ
  | .parity => ∀ y, (μ y).Supports (Parity.output signed s) ∧
      (μ y).prob (fun h => ∃ t b, (Bucket.support t).card ≤ s ∧
        risk y.val (Parity.parity signed b t).val + ε < risk y.val h.val) ≤ δ

namespace Public
variable {x : Public} {f : Family}

def Exact {n : ℕ} (d : Run.Learner n) (q : ℕ) :=
  d.queries = q ∧ ∀ i g, (DNF.uniform _).avg (fun z => g ((d.prepare z).1 i)) =
    (DNF.uniform _).avg g

theorem exact_access {n t q : ℕ} {p : Run.Program} {Y : Type} {l : Y → Score (Word n)}
    (h : Verified.Access p q t l) : Exact (p.execute n) q :=
  ⟨h.2.2.1,h.2.2.2.1⟩

theorem Valid.spec (h : Valid f x) : Exact (x.learner f) (x.calls f) ∧
    Success f x.s x.d x.signed x.W x.ε x.δ (x.learner f).train := by
  cases f <;> simp only [learner,plan,calls,Success]
  · have a := Verified.dnf x.n h.args.1 h.pos (h.unit (by decide)) h.conf
    simp only [u,Schedule.U_eq] at a ⊢
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.width x.n h.args.1 h.pos (h.unit (by decide)) h.conf
    simp only [width,Schedule.bits_eq,Rat.cast_div,Rat.cast_one] at a ⊢
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.agnostic_ac x.n x.d h.args.1 h.pos (h.unit (by decide)) h.conf
    simp only [wide,u,Schedule.U_eq] at a ⊢
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.main x.n x.d h.args.1 h.pos (h.unit (by decide)) h.conf
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.trade x.n x.s x.d h.args.1 h.args.2 h.weight h.pos (h.unit (by decide)) h.conf
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.threshold x.n x.s x.d h.weight h.pos (h.unit (by decide)) h.conf
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.sparse x.n x.s x.d h.args.1 h.args.2 h.weight h.pos (h.unit (by decide)) h.conf
    exact ⟨exact_access a.1,a.2⟩
  · have a := Verified.parity x.n x.s x.signed h.pos h.conf
    exact ⟨exact_access a.1,a.2⟩

def distribution (x : Public) (f : Family) (M : Machine) : Distribution x.n :=
  fun y => (M.output x.input (x.learner f).coins (x.learner f).queries y).map (M.model x.n)

theorem input_volume (x : Public) : volume x.input ≤ 20*x.size+55 := by
  generalize h : x.size = B
  have b : x.size ≤ B := h.le
  simp only [size,height,max_le_iff] at b
  have d := Cost.lg_le x.d
  have n := Cost.lg_le x.n
  have s := (Cost.lg_le x.signed.toNat).trans (show x.signed.toNat ≤ 1 by
    cases x.signed <;> decide)
  simp only [input,number,Data.bit,volume]
  omega

structure Guarantee (M : Machine) (f : Family) (x : Public) (T : ℕ) : Prop where
  program : M.Implements x.input (x.learner f) T
  total : ∀ (z : Word (x.learner f).coins) (r : Word (x.learner f).queries) (v : Word x.n),
    M.total x.input z r v ≤ T
  exactCount : (x.learner f).queries = x.calls f
  queries : (x.learner f).queries ≤ x.queryLimit f
  marginal : ∀ (i : Fin (x.learner f).queries) (g : Word x.n → ℝ),
    (DNF.uniform (Word (x.learner f).coins)).avg (fun z =>
      g (M.sites x.input x.n (x.learner f).queries z i)) = (DNF.uniform _).avg g
  law : x.distribution f M = (x.learner f).train
  ok : Success f x.s x.d x.signed x.W x.ε x.δ (x.distribution f M)

theorem Guarantee.more {M : Machine} {t u : ℕ} (g : Guarantee M f x t) (e : t ≤ u) :
    Guarantee M f x u :=
  ⟨g.program.more e,fun z r v => (g.total z r v).trans e,g.exactCount,g.queries,
    g.marginal,g.law,g.ok⟩

theorem Valid.guarantee (h : Valid f x) {M : Machine} {B k : ℕ}
    (p : M.Implements x.input (x.learner f) ((B+2)^k)) (s : x.size ≤ B) :
    Guarantee M f x ((B+2)^(k+18)) := by
  obtain ⟨⟨e,a⟩,c⟩ := h.spec
  have law : x.distribution f M = (x.learner f).train := funext p.law
  have b : (B+2)^k ≤ (B+2)^(k+18) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨p.more b,?_,e,e.le.trans h.queries,?_,law,law.symm ▸ c⟩
  · intro z r v
    apply (p.total_le z r v).trans
    have i := x.input_volume
    have u : B+2 ≤ (B+2)^(k+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have w : (B+2)^k ≤ (B+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show k+18 = k+1+17 by omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ B+2) 17))
    omega
  intro i g
  simp only [p.address]
  exact a i g

theorem allInputs (f : Family) : ∃ M : Machine, ∃ k : ℕ, ∀ x : Public, Valid f x →
    Guarantee M f x ((max x.digits (x.budget f)+2)^k) := by
  obtain ⟨M,k,u⟩ := uniform f
  refine ⟨M,k+18,fun x hx => ?_⟩
  rw [← hx.scale]
  exact hx.guarantee (u x hx) (le_max_left ..)

/-- One finite machine and one polynomial degree per family, chosen
before any public data, random bits, oracle replies or prediction inputs. -/
theorem endToEnd (f : Family) : ∃ M : Machine, ∃ k : ℕ, ∀ x : Public, Valid f x →
    x.Compact → Guarantee M f x ((x.budget f+2)^k) := by
  obtain ⟨M,k,u⟩ := allInputs f
  refine ⟨M,k,fun x hx hc => ?_⟩
  have p := u x hx
  rw [max_eq_right (hc.fits hx)] at p
  exact p
end Public
end DNF.Uniform

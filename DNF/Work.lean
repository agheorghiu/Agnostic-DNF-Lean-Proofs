import DNF.Devices
import DNF.ParityDevice

/-! Total size of the public device. Count all coin and response bits,
one evaluation of every address circuit, two substitutions (coins and
responses), and one evaluation of the resulting predictor. A pass over
a netlist visits three references per gate and one output reference. -/
namespace DNF
open Restriction Boolean
variable {n q a g : ℕ}

def work (n q a g : ℕ) := a+q+(q*n+3)*(3*g+1)

def Device.visits (d : Device n q a g) (z : Word a) (r : Word q) :=
  a+q+((∑ i, ∑ j, (3*(d.address i j).body.length+1)) +
    (3*d.predict.body.length+1) + (3*(d.prepare z).2.body.length+1) +
    (3*(deliver (d.prepare z).2 r).body.length+1))

theorem Device.passes (d : Device n q a g) (z : Word a) (r : Word q) :
    d.visits z r ≤ work n q a g := by
  have addr : ∑ i, ∑ j, (3*(d.address i j).body.length+1) ≤ q*n*(3*g+1) := by
    refine le_trans (b := ∑ _ : Fin q, ∑ _ : Fin n, (3*g+1)) ?_ ?_
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (d.address i j).reads.1
    · simp [mul_assoc]
  have p := d.predict.reads.1
  have s := (d.prepare z).2.reads.1
  have t := (deliver (d.prepare z).2 r).reads.1
  unfold Device.visits work
  rw [add_mul]
  omega

noncomputable section
namespace Cost
open Arithmetic
variable {h R E : ℕ} {δ ε : ℝ}

theorem work_bound (hr : R ≤ 2^h) (hq : q ≤ R) (hn : n ≤ R) :
    work n q (R^17) (Dynamic.gates n q R) ≤ 2^(512*h+64) := by
  have s := hq.trans hr
  have t := hn.trans hr
  have x := power hr 108
  have y := times (times (by decide : 16 ≤ 2^4) hr) (more x)
  have w : Arithmetic.width (16*R) (R^108) ≤ 2^(109*h+6) :=
    grow (plus y (grow x (by omega))) (by omega)
  have a := power hr 17
  have ports := plus (grow a (show _ ≤ 17*h+1 by omega)) (grow (plus s t) (by omega))
  have p := times ports (times (by decide : 3 ≤ 2^2) (more w))
  have u := times x (times (by decide : 2048 ≤ 2^11) (power (more (more w)) 3))
  have gate : Dynamic.gates n q R ≤ 2^(435*h+36) :=
    grow (plus (grow p (by omega : _ ≤ 435*h+35)) (grow u (by omega))) (by omega)
  have lines := plus (grow (times s t) (by omega : _ ≤ 2*h+2)) (grow (by decide : 3 ≤ 2^2) (by omega))
  have tasks := times lines (more (times (by decide : 3 ≤ 2^2) gate))
  have inputs := plus a (grow s (by omega))
  exact grow (plus (grow inputs (by omega : _ ≤ 512*h+63)) (grow tasks (by omega))) (by omega)

def RunsWithin {Y : Type} (q limit : ℕ) (label : Y → Score (Word n)) (μ : Y → Law (Hyp (Word n))) :=
  ∃ a g, work n q a g ≤ limit ∧ ∃ d : Device n q a g, d.Runs label μ

theorem devices {Y : Type} {label : Y → Score (Word n)} {μ : Y → Law (Hyp (Word n))}
    (h : Dynamic.Compiles (bound n E δ) q label μ) (hq : q ≤ bound n E δ) :
    RunsWithin q (allowance n E δ) label μ :=
  ⟨_,_,(work_bound (le_refl (2^(240*E+16*dim n+conf δ))) hq (room n E δ).1).trans
    (envelope _ _ _),h⟩

private theorem factor_bound {x y : ℕ} (h : 2^x ≤ y) (k : ℕ) :
    2^(k*x+64) ≤ 2^64*y^k := by
  rw [pow_add,mul_comm _ (2^64),mul_comm k,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

theorem parity_work (n r : ℕ) (signed : Bool) (he : 0 < ε) (hd : 0 < δ) :
    let q := Parity.batchSize n r ε δ
    let μ := fun y : Score (Word n) =>
      Parity.train signed y r ε (Parity.repeats ε) (Threshold.trials δ) (Parity.tests n r ε δ)
    q ≤ (parityFactor r (2*(dim n+1)) ε δ)^50 ∧
    RunsWithin q (2^64*(parityFactor r (8*(n+2)) ε δ)^30720) id μ ∧
    ∀ y, (μ y).Supports (Parity.output signed r) ∧
      (μ y).prob (fun h => ∃ s b, (Bucket.support s).card ≤ r ∧
        risk y.val (Parity.parity signed b s).val + ε < risk y.val h.val) ≤ δ := by
  let u := lg r + Params.bits (1/ε) + dim n + conf δ + 10
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have q : Parity.batchSize n r ε δ ≤ 2^(60*u) :=
    grow (Parity.query_bound n r he hd) (by unfold u; omega)
  have w := work_bound (le_refl (2^(60*u))) q (Parity.budget n r he hd).dimension
  refine ⟨(parity_size n r he hd).1,⟨_,_,w.trans ?_,Parity.device n r signed he hd⟩,
    (Parity.agnostic_parities n r signed he hd).2.2⟩
  have lim := factor_bound (parity_factor r (expand n) ε δ) 30720
  rw [show 512*(60*u) = 30720*u by omega]
  exact lim

end Cost
end
end DNF

import DNF.BitLearner
import DNF.Results

/-! Put the seed, access and size guarantees in the same statement. An
arbitrary oracle is supplied only after the query and prediction rules.
Random bits below are the learner's own coins; oracle noise is separate. -/
noncomputable section
namespace DNF
open Restriction
namespace Arithmetic.Plan
variable {n J N R : ℕ} (P : Plan n)

abbrev Random (J N : ℕ) := (Fin J → P.Seed) × (Fin N → Word n)
def random (J N : ℕ) : Law (P.Random J N) :=
  (P.draw.iid J).bind fun t => ((uniform (Word n)).iid N).map (Prod.mk t)

def after [NeZero J] (y : Score (Word n)) (r : P.Random J N) :=
  (Law.sequence (P.sample y) r.1).bind fun v =>
    (Law.sequence (labelAt y) r.2).map (DNF.select v)

def Works [NeZero J] (R : ℕ) (r : P.Random J N) :=
  P.Joint R r.1 r.2 ∧
  Boolean.Makes (Boolean.sources (P.ports (N := N) r.1))
    (Boolean.size (P.calls J N+n) (16*R) (R^106))
    (fun T => Boolean.Bit T (fun x => (P.result r.1 r.2 x.1 x.2.1).val x.2.2 = 1))

def bits (n R : ℕ) := R*RandomBits.seedBudget n R + R*n

theorem coins [NeZero J] (h : P.Certified R J N)
    (c : P.draw.Coins (RandomBits.seedBudget n R)) :
    ∃ f : Word (bits n R) → P.Random J N, (uniform _).map f = P.random J N ∧
      ∀ z, P.Works R (f z) := by
  have t : (P.random J N).Coins (bits n R) :=
    ((c.iid J).up (Nat.mul_le_mul_right _ h.trials)).bind fun _ =>
      (((Law.Coins.word n).iid N).up (Nat.mul_le_mul_right _ h.validation)).map _
  apply t.supported
  intro f g e
  simp only [random,Law.avg_bind,Law.avg_map]
  apply together (P.joint h) (P.boolean h)
  intro t ht
  exact Law.congr _ fun u => e _ ⟨ht.1 u,ht.2 u⟩

def Uniform {a : ℕ} (f : Word a → P.Random J N) :=
  (∀ i j (k : Fin P.K) (g : Word n → ℝ),
    (uniform _).avg (fun z => g ((fun _ : Fin P.K => P.addr ((f z).1 i) j) k)) =
      (uniform _).avg g) ∧
  (∀ i (g : Word n → ℝ), (uniform _).avg (fun z => g ((f z).2 i)) = (uniform _).avg g)

theorem fair {a : ℕ} {f : Word a → P.Random J N} (law : (uniform _).map f = P.random J N) :
    P.Uniform f := by
  constructor
  · intro i j k g
    change ((uniform _).map f).avg (fun r => g (P.addr (r.1 i) j)) = _
    rw [law]; simp only [random,Law.avg_bind,Law.avg_map,Law.const]
    exact P.uniform_training i j k g
  · intro i g
    change ((uniform _).map f).avg (fun r => g (r.2 i)) = _
    rw [law]; simp only [random,Law.avg_bind,Law.avg_map,Law.const]
    exact uniform_validation i g

theorem sampled [NeZero J] {a : ℕ} {f : Word a → P.Random J N}
    (law : (uniform _).map f = P.random J N) (y : Score (Word n)) :
    (uniform _).bind (P.after y ∘ f) = validate (P.run y) y J N := by
  change ((uniform _).map f).bind (P.after y) = _
  rw [law,P.batch]; rfl

end Arithmetic.Plan

namespace Arithmetic
variable {Y : Type} {n q R : ℕ} {label : Y → Score (Word n)}
  {μ : Y → Law (Hyp (Word n))}

theorem Realizes.protocol (h : Realizes R q label μ) :
    ∃ (P : Plan n) (J N : ℕ) (_ : NeZero J) (f : Word (Plan.bits n R) → P.Random J N),
      P.calls J N = q ∧ P.Uniform f ∧ (∀ z, P.Works R (f z)) ∧
      (∀ y, (uniform _).bind (P.after (label y) ∘ f) = μ y) ∧
      (∀ y, (μ y).Supports (Boolean.Predictor R)) := by
  have pred := h.predictor
  obtain ⟨P,J,N,inst,h,eq,c,dist⟩ := h
  obtain ⟨f,hf,ok⟩ := P.coins h c
  exact ⟨P,J,N,inst,f,eq,P.fair hf,ok,fun y => (P.sampled hf _).trans (dist y),pred⟩

end Arithmetic

namespace Parity
open Cost
variable {n r : ℕ} {ε δ : ℝ}

theorem coins (n r : ℕ) (ε δ : ℝ) :
    let J := Threshold.trials δ
    let N := tests n r ε δ
    (((uniform (Tapes n r ε)).iid J).bind fun t =>
      ((uniform (Word n)).iid N).map (Prod.mk t)).Coins (batchSize n r ε δ*(2*n)) := by
  let J := Threshold.trials δ
  let N := tests n r ε δ
  let k := Bucket.repetitions (ε/4) (1/8)
  have a := (RandomBits.bucket n r k (ε/4)).iid J
  have w := (Law.Coins.word n).iid N
  refine (a.bind (fun t => w.map (Prod.mk t))).up ?_
  rw [batchSize,add_mul,← mul_assoc]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos (repeats ε)) 2))
  · exact Nat.mul_le_mul_left _ (by omega)

theorem agnostic_parities (n r : ℕ) (signed : Bool) (he : 0 < ε) (hd : 0 < δ) :
    let J := Threshold.trials δ
    let N := tests n r ε δ
    let m := repeats ε
    let R := base n r ε δ
    batchSize n r ε δ ≤ 2^(50*(lg r+Params.bits (1/ε)+over n+conf δ+10)) ∧
    (∀ (t : Fin J → Tapes n r ε) (u : Fin N → Word n),
      Boolean.Makes (Boolean.sources (fun x : Data t m N => load x))
        (Boolean.size (batchSize n r ε δ+n) (16*R) (R^70))
        (fun T => Boolean.Bit T (fun x => (result signed t u x).val x.2.2 = 1))) ∧
    ∀ y : Score (Word n), (train signed y r ε m J N).Supports (output signed r) ∧
      (train signed y r ε m J N).prob (fun h => ∃ s b, (Bucket.support s).card ≤ r ∧
        risk y.val (parity signed b s).val+ε < risk y.val h.val) ≤ δ :=
  ⟨query_bound n r he hd,boolean signed he hd,fun y =>
    ⟨always_proper _ _ _ _ _ _ _,proper_opt signed y r he hd⟩⟩

end Parity
end DNF

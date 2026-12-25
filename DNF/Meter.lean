import DNF.MeterBatch
import DNF.MeterGrid

/-! Specialize the instrumented evaluator to the three public program
forms. All correctness and resource bounds hold before averaging over
any of the coins, oracle responses or prediction inputs. -/
namespace DNF.Run
open Restriction Color LineMeter
variable {n b m L B J N r a k u c : ℕ} {p : Procedure n k} {e : Engine}

namespace Meter

def resize {D : Learner n} (h : Meter D c) (eq : c = u) : Meter D u := eq ▸ h

def gridTest [NeZero b] (h : LineMeter p c) (t : Grid p b m)
    (d : Addresses b k → ℚ) (x : Word n) : Measured Bool :=
  let v := h.grid t d x
  ⟨classify v.value,v.visits+1⟩

def cost (n b m k c G : ℕ) :=
  let g := gridCost n b m k c
  G*(k^b*(addrCost n b k+g+1))+g+1

theorem plan_eq (e : Engine) (n b m J N G K : ℕ) :
    let k := (e.lines n).width
    let c := Traversal.line n e.slots (e.plan n)
    Traversal.library n e.slots + Traversal.batch n (J*(G*k^b*K)+N) J (G*k^b) N J
      (addrCost n b k) (cost n b m k c G) = Traversal.grids n b m J N G K e := by
  dsimp only
  rw [← e.length]
  rfl

def one (n : ℕ) [NeZero b] [NeZero J] (e : Engine) (m N : ℕ) :
    Meter (single (e.lines n) b m J N) (Traversal.grids n b m J N 1 1 e) := by
  rw [single,positive_eq,positive_eq]
  let p := (e.lines n).run
  let h := e.meter n
  let k := (e.lines n).width
  let c := Traversal.line n e.slots (e.plan n)
  let a := p.locate (b := b) (m := m)
  let v := fun (t : Fin J → Grid p b m) (d : Fin J → Addresses b k → ℚ)
    (i : Fin J) => gridTest h (t i) (d i)
  refine (assemble a v 1 N (Traversal.library n e.slots) (addrCost n b k)
    (cost n b m k c 1) (fun t d i => classify ∘ p.grid (t i) (d i)) ?_ ?_).resize ?_
  · intro t d i x; exact congrArg classify (h.grid_eq ..)
  · intro t d i x
    exact Nat.succ_le_succ ((h.grid_le ..).trans (Nat.le_add_left _ _))
  · rw [Color.queries,Fintype.card_fin]
    simpa only [one_mul] using plan_eq e n b m J N 1 1

def several (n : ℕ) [NeZero b] [NeZero m] [NeZero L] [NeZero B] [NeZero J]
    (e : Engine) (N : ℕ) :
    Meter (multi (e.lines n) b m L B J N) (Traversal.grids n b m J N (L^2) (L^2) e) := by
  rw [multi,positive_eq,positive_eq,positive_eq,positive_eq,positive_eq]
  let p := (e.lines n).run
  let h := e.meter n
  let k := (e.lines n).width
  let c := Traversal.line n e.slots (e.plan n)
  let a := pointsAt (b := b) (m := m) (L := L) (B := B) p
  refine (assemble a (fun t d (i : Fin J) => h.round (t i) (d i)) (L^2) N
    (Traversal.library n e.slots) (addrCost n b k) (cost n b m k c (L^2))
    (fun t d i => rounded p (t i) (d i))
    (fun _ _ _ _ => h.round_eq ..) (fun _ _ _ _ => h.round_le ..)).resize ?_
  rw [Fintype.card_prod,Fintype.card_fin,Color.queries,Fintype.card_fin]
  exact plan_eq e n b m J N (L^2) (L^2)

def parityTest (P : Bucket.Plan n) (signed : Bool) (r : ℕ)
    (t : Fin J → Fin a → Bucket.Tape P) (d : Fin J → Fin a × Bucket.Position P → ℚ)
    (i : Option (Keys J a P.l) × Bool) (x : Word n) : Measured Bool :=
  let v := supports P t d
  let slots := Numbered.size (Keys J a P.l)
  let width := Numbered.size (Fin a × Bucket.Position P)
  let w := slots*Traversal.recover n width
  let u := match i.1 with
    | none => (neighbor v (minimum (reject r v)),(slots*n+1)*(n+slots*n+1))
    | some j => (v j,0)
  let s := if (Bucket.support u.1).card ≤ r then u.1 else fun _ => false
  ⟨parityBit signed i.2 s x,w+u.2+n+n⟩

def proper (P : Bucket.Plan n) (signed : Bool) (r a m J N : ℕ) :
    Meter (properBatch P signed r a m J N)
      (Traversal.short n J (a*(Bucket.M P*2^P.l)) (m^2) N (J*(a*2^P.l))) := by
  let cells := Numbered.size (Fin a × Bucket.Position P)
  let slots := Numbered.size (Keys J a P.l)
  let f := slots*Traversal.recover n cells + (slots*n+1)*(n+slots*n+1) + n+n
  refine (assemble (parities P a).addr (parityTest P signed r) (m^2) N 0
    (Traversal.location n cells) f (fun t d (i : Option (Keys J a P.l) × Bool) =>
      parityBit signed i.2 (candidate r (supports P t d) i.1)) ?_ ?_).resize ?_
  · rintro t d ⟨_|j,i⟩ x <;> rfl
  · rintro t d ⟨_|j,i⟩ x
    · exact le_rfl
    · exact Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.zero_le _) _) _) _
  · have eq : slots = J*(a*2^P.l) := by
      simp [slots,Numbered.count,Keys,Word,Fintype.card_fun]
    have eq' : cells = a*(Bucket.M P*2^P.l) := (Numbered.count _).trans (Bucket.queries P a)
    rw [zero_add,Bucket.queries,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
      ← Numbered.count (Keys J a P.l)]
    simp only [f,eq',eq,Traversal.short,slots] at *

end Meter

namespace Program

def Valid : Program → Prop
  | .one _ b _ J _ => NeZero b ∧ NeZero J
  | .several _ b m L B J _ => NeZero b ∧ NeZero m ∧ NeZero L ∧ NeZero B ∧ NeZero J
  | .short .. => True

def meter (n : ℕ) (p : Program) (h : p.Valid) : Meter (p.execute n) (p.visits n) := by
  cases p with
  | one e b m J N =>
    obtain ⟨hb,hj⟩ := h
    exact Meter.one n e m N
  | several e b m L B J N =>
    obtain ⟨hb,hm,hl,hd,hj⟩ := h
    exact Meter.several n e N
  | short signed r ε δ =>
    exact Meter.proper (plan n r (ε/4)) signed r (Schedule.searches (ε/4) (1/8))
      (Schedule.up (32/ε)) (Schedule.trials δ) _

theorem valid_agnostic (d w : ℕ) (ε δ : ℚ) : (agnostic d w ε δ).Valid := by
  simp only [agnostic,Valid,Schedule.blocks_eq,Schedule.scale_eq,Schedule.repeats_eq]
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem valid_trade (m d D : ℕ) (W ε δ : ℚ) : (trade m d D W ε δ).Valid := by
  simp only [trade,margin,Valid,Schedule.count_eq,Schedule.trials_eq]
  exact ⟨inferInstance,inferInstance⟩

theorem valid_sparse (m d D : ℕ) (W ε δ : ℚ) : (sparse m d D W ε δ).Valid := by
  simp only [sparse,margin,Valid,Schedule.count_eq,Schedule.trials_eq]
  exact ⟨inferInstance,inferInstance⟩

theorem valid_threshold (m d : ℕ) (W ε δ : ℚ) : (threshold m d W ε δ).Valid := by
  simp only [threshold,margin,Valid,Schedule.beta_eq,Schedule.trials_eq]
  exact ⟨inferInstance,inferInstance⟩

theorem valid_realizable (s d : ℕ) (ε δ : ℚ) : (realizable s d ε δ).Valid := by
  simp only [realizable]
  split
  · exact valid_trade ..
  · exact valid_threshold ..

theorem measured_bound {p : Program} {E : ℕ} {δ : ℝ}
    (ok : p.Valid) (size : Budget n (Arithmetic.bound n E δ) p) :
    let a := p.meter n ok
    ∀ z r x, (p.execute n).coins + ((a.prepare z).visits + ((a.prepare z).value.2 r).visits +
      (((a.prepare z).value.2 r).value x).visits) ≤ Cost.allowance n E δ :=
  fun z r x => (Nat.add_le_add_left ((p.meter n ok).limit z r x) _).trans size.allowance

end Program
end DNF.Run

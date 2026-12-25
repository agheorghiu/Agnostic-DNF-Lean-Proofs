import DNF.RunBatch
import DNF.Public

/-! Proper parity learning. Decoding, testing a one-bit extension of
each returned support, and selecting a signed or unsigned parity are
all performed on finite arrays. -/
namespace DNF.Run
open Restriction Bucket
variable {I : Type} {n r J m N : ℕ} {ε : ℝ}

def neighbor (v : I → Word n) : Option (I × Fin n) → Word n
  | none => fun _ => false
  | some (i,j) => Function.update (v i) j true

def reject [Fintype I] (r : ℕ) (v : I → Word n) (e : Option (I × Fin n)) : ℚ :=
  let u := neighbor v e
  if (support u).card ≤ r ∧ ¬∃ i, v i = u then 0 else 1

def candidate [Fintype I] [Numbered I] (r : ℕ) (v : I → Word n) (i : Option I) :=
  let s := i.elim (neighbor v (minimum (reject r v))) v
  if (support s).card ≤ r then s else fun _ => false

theorem neighbor_eq (v : Fin J → Parity.Round n r ε) :
    neighbor (Parity.raw v) = Parity.neighbor v := by
  funext e; cases e <;> rfl

theorem candidate_eq (v : Fin J → Parity.Round n r ε) (i : Option (Parity.Slot n r J ε)) :
    candidate r (Parity.raw v) i = Parity.entry v i := by
  have eq : rational (reject r (Parity.raw v)) = Parity.skip v := by
    funext e
    simp only [rational,reject,neighbor_eq,Parity.skip]
    split
    · rename_i h; rw [event_false (not_not.mpr h),Rat.cast_zero]
    · rename_i h; rw [event_true h,Rat.cast_one]
  rw [candidate,minimum_eq,eq,neighbor_eq]; rfl

def parityBit (signed b : Bool) (s x : Word n) :=
  classify (if signed && b then -character s x else character s x)

theorem parityBit_eq (signed b : Bool) (s x : Word n) :
    signOf (parityBit signed b s x) = (Parity.parity signed b s).val x := by
  rw [parityBit,classify_eq,Parity.parity]
  split <;> rcases (Walsh.cube n).sign s x with h | h <;> norm_num [sgn,h]

abbrev Keys (J a l : ℕ) := Fin J × Fin a × Word l

@[macro_inline] def supports (P : Plan n) {a : ℕ} (t : Fin J → Fin a → Tape P)
    (d : Fin J → Fin a × Position P → ℚ) :=
  cache fun i : Keys J a P.l =>
    recover P.addr (t i.1 i.2.1).1 (fun j z => d i.1 (i.2.1,j,z)) i.2.2

def properBatch (P : Plan n) (signed : Bool) (r a m J N : ℕ) : Learner n :=
  assemble J (m^2) N (parities P a).addr
    (fun t d (i : Option (Keys J a P.l) × Bool) =>
      parityBit signed i.2 (candidate r (supports P t d) i.1))

def proper (n r : ℕ) (signed : Bool) (ε δ : ℚ) :=
  let p := plan n r (ε/4)
  let a := Schedule.searches (ε/4) (1/8)
  let j := Schedule.trials δ
  let m := Schedule.up (32/ε)
  properBatch p signed r a m j (Schedule.validate ε δ (2*(j*(a*2^p.l)+1)))

abbrev Tapes (n r : ℕ) (ε : ℝ) := Parity.Tapes n r ε
abbrev PositionAt (n r : ℕ) (ε : ℝ) :=
  Fin (repetitions (ε/4) (1/8)) × Position (Bucket.plan n r (ε/4))

theorem supports_eq [NeZero m] (t : Fin J → Tapes n r ε)
    (w : Fin J → Fin (m^2) → Hyp (PositionAt n r ε)) :
    let p := Bucket.plan n r (ε/4)
    supports p t (fun j => table (sites p (t j)) (fun k i => decide ((w j k).val i = 1))) =
      Parity.raw (fun j => Parity.observe (m := m) (t j)
        (Oracle.dedup (sites p) (t j) (w j))) := by
  let p := Bucket.plan n r (ε/4)
  have val (j : Fin J) (i : PositionAt n r ε) :
      (table (sites p (t j)) (fun k i => decide ((w j k).val i = 1)) i : ℝ) =
        (Parity.observe (m := m) (t j) (Oracle.dedup (sites p) (t j) (w j))).1.val
          (sites p (t j) i) := by
    have mem : sites p (t j) i ∈ Parity.touched (t j) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [Parity.observe,Oracle.fill,dif_pos mem,uniform,Fintype.card_fin]
    exact table_eq (sites p) (t j) (w j) i mem
  dsimp only
  rw [supports,cache_eq]
  funext i
  rw [recover_eq,Parity.raw]
  apply congrArg (fun d => attempt _ _ d i.2.2)
  exact funext fun k => funext fun z => val i.1 (i.2.1,k,z)

theorem properBatch_eq [NeZero m] (signed : Bool) (n r J N : ℕ) (ε : ℝ) :
    let p := Bucket.plan n r (ε/4)
    let a := repetitions (ε/4) (1/8)
    (properBatch p signed r a m J N).Correct (J*(Fintype.card (PositionAt n r ε)*m^2)+N)
      id (fun y => Parity.train signed y r ε m J N) := by
  let p := Bucket.plan n r (ε/4)
  let a := repetitions (ε/4) (1/8)
  have power : Dyadic (Fintype.card (Tapes n r ε)) := by
    obtain ⟨u,e,_⟩ := RandomBits.tape n r (ε/4)
    rw [Fintype.card_fun]; exact (show Dyadic _ from ⟨u,e⟩).pow _
  have addr : (parities p a).addr = sites p := (parities_eq p a).addr
  simp_rw [Parity.nonadaptive]
  dsimp only [properBatch]
  rw [addr]
  apply assemble_eq _ _ _ _ _ (uniform (Tapes n r ε)) id (sites p)
    (Parity.observe (m := m)) (Parity.choice signed) power rfl (sites_uniform p)
    (fun _ => rfl) _ id
  intro t w i x
  dsimp only [id,p]
  rw [supports_eq t w,candidate_eq,parityBit_eq]
  rfl

theorem proper_eq (n r : ℕ) (signed : Bool) (ε δ : ℚ) :
    (proper n r signed ε δ).Correct (Parity.batchSize n r ε δ) id (fun y =>
      Parity.train signed y r ε (Parity.repeats ε) (Threshold.trials δ) (Parity.tests n r ε δ)) := by
  simp only [proper,plan_eq,Schedule.searches_eq,Schedule.trials_eq,Schedule.validate_eq,
    Schedule.up_eq,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact properBatch_eq (m := Parity.repeats ε) signed _ _ _ _ _

end DNF.Run

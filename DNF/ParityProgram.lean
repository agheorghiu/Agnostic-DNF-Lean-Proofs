import DNF.Prediction
import DNF.ProperCost

/-! Proper parity learning, including extraction of the actual support.
The joint program takes all the labels and the input bits. The support
and sign can also be obtained by evaluating it at zero and the unit words. -/
noncomputable section
open Finset
namespace DNF.Parity
open Arithmetic Restriction
variable {n r J m N R : ℕ} {ε δ : ℝ}

abbrev Ports (t : Fin J → Tapes n r ε) (m N : ℕ) :=
  (Σ i : Fin J, Fin (m^2) × touched (t i)) ⊕ Fin N ⊕ Fin n

abbrev Data (t : Fin J → Tapes n r ε) (m N : ℕ) :=
  (∀ i, Response m (t i)) × (Fin N → Bool) × Word n

def load {t : Fin J → Tapes n r ε} (x : Data t m N) : Ports t m N → ℝ :=
  Sum.elim (fun i => (x.1 i.1 i.2.1).val i.2.2)
    (Sum.elim (fun j => signOf (x.2.1 j)) (inputs x.2.2))

def result [NeZero m] (signed : Bool) (t : Fin J → Tapes n r ε)
    (u : Fin N → Word n) (x : Data t m N) :=
  select (choice signed (fun j => observe (t j) (x.1 j))) (fun j => (u j,x.2.1 j))

theorem joint [NeZero m] (h : Room n r J N m R ε) (signed : Bool)
    (t : Fin J → Tapes n r ε) (u : Fin N → Word n) :
    Compiled (fun x : Data t m N => fun i => encode (load x i)) (16*R) (R^70)
      (fun x => (result signed t u x).val x.2.2) := by
  let S := Set.range fun i (x : Data t m N) => load x i
  have c := circuit h signed t u (X := Data t m N) (S := S) Prod.fst
    (fun x => x.2.1) (fun x => x.2.2)
    (fun i j k => Small.source ⟨.inl ⟨i,j,k⟩,rfl⟩)
    (fun j => Small.source ⟨.inr (.inl j),rfl⟩)
    (fun j => Small.source ⟨.inr (.inr j),rfl⟩)
  refine digit_program load ?_ c
  rintro x (⟨i,j,k⟩|j|j)
  · exact .inr ((x.1 i j).property k)
  · change Digit (signOf (x.2.1 j)); cases x.2.1 j <;> simp [Digit,signOf]
  · exact input_digit _ _

def unit (i : Fin n) : Word n := fun j => decide (j = i)
def recover (h : Hyp (Word n)) : Word n :=
  fun i => decide (h.val (unit i) ≠ h.val (fun _ => false))
def negative (h : Hyp (Word n)) := decide (h.val (fun _ => false) < 0)

theorem extract (signed b : Bool) (s : Word n) :
    recover (parity signed b s) = s ∧ negative (parity signed b s) = (signed && b) := by
  have zero : Bucket.χ s (fun _ => false) = 1 := by
    change (∏ i, Walsh.bit.χ (s i) false) = 1
    exact prod_eq_one fun i _ => by cases s i <;> simp [Walsh.bit]
  have one (i) : Bucket.χ s (unit i) = if s i then -1 else 1 := by
    change (∏ j, Walsh.bit.χ (s j) (unit i j)) = _
    rw [prod_eq_single i]
    · cases s i <;> simp [Walsh.bit,unit]
    · intro j _ h; cases s j <;> simp [Walsh.bit,unit,h]
    · simp
  constructor
  · funext i
    cases signed <;> cases b <;> cases e : s i <;>
      norm_num [recover,parity,one,zero,e]
  · cases signed <;> cases b <;> norm_num [negative,parity,zero]

def output (signed : Bool) (r : ℕ) (h : Hyp (Word n)) :=
  (Bucket.support (recover h)).card ≤ r ∧ h = parity signed (negative h) (recover h)

theorem always_proper (signed : Bool) (y : Score (Word n)) (r : ℕ) (ε : ℝ)
    (m J N : ℕ) [NeZero m] : (train signed y r ε m J N).Supports (output signed r) := by
  intro f g e
  simp only [train,Law.avg_bind,Law.avg_map]
  apply Law.congr; intro v
  apply Law.congr; intro z
  apply e
  obtain ⟨s,b,short,eq⟩ := proper signed v z
  rw [eq,output,(extract signed b s).1,(extract signed b s).2]
  exact ⟨short,by cases signed <;> cases b <;> rfl⟩

theorem ports (t : Fin (Threshold.trials δ) → Tapes n r ε) :
    Fintype.card (Ports t (repeats ε) (tests n r ε δ)) ≤ batchSize n r ε δ+n := by
  simp only [Ports,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,batchSize,add_assoc]
  refine Nat.add_le_add_right ?_ _
  have h (i) : repeats ε^2 * (touched (t i)).card ≤
      Fintype.card (Fin (Bucket.repetitions (ε/4) (1/8)) ×
        Bucket.Position (Bucket.plan n r (ε/4))) * repeats ε^2 := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (card_univ.le))
  simpa using sum_le_card_nsmul univ (fun i => repeats ε^2*(touched (t i)).card)
    _ (fun i _ => h i)

end DNF.Parity

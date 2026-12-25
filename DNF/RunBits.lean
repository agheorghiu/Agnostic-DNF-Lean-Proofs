import DNF.RunLearners
import DNF.RunProper

/-! Randomness of the executable procedures. A bound on the entropy of
the output law would not suffice here: we count the bits consumed by the
actual mixed-radix decoder, including the unused rows of the padding. -/
namespace DNF.Run
open Restriction Update Cost RandomBits
variable {S I P : Type} {n k l t r b m R κ J K N L B : ℕ}

theorem bits_le (S : Type) [Numbered S] [Fintype S] {a : ℕ}
    (h : Fintype.card S ≤ 2^a) : bits S ≤ a := by
  rw [bits,Numbered.count]; exact c2 h

theorem copies {S : Type} [Fintype S] {a : ℕ}
    (h : Fintype.card S ≤ 2^a) (n : ℕ) :
    Fintype.card (Fin n → S) ≤ 2^(n*a) := by
  rw [Fintype.card_fun,Fintype.card_fin,mul_comm n a,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem words (n : ℕ) : Fintype.card (Word n) ≤ 2^n := by
  simp [Word,Fintype.card_fun]

theorem tapes_le (n t r : ℕ) (θ : ℝ) :
    let p := Bucket.plan n t θ
    Fintype.card (Fin r → Bucket.Tape p) ≤
      2^(Fintype.card (Fin r × Bucket.Position p)*(2*n)) := by
  obtain ⟨a,e,h⟩ := RandomBits.tape n t θ
  dsimp only
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc]
  exact copies (grow e.le h) _

theorem masks_le (n k l r : ℕ) :
    let p := Local.settings n k l
    Fintype.card (Fin r → Local.Trial p (Local.colors k)) ≤
      2^(Fintype.card (Fin r × Bucket.Position p)*((k+4)*n)) := by
  let p := Local.settings n k l
  obtain ⟨a,e,h⟩ := RandomBits.tape n (Local.batch k l) (Local.cutoff l)
  have c : Fintype.card (Fin (Local.colors k)) ≤ 2^(lg k+1) := by
    rw [Fintype.card_fin,pow_succ']; exact le_rfl
  have z : Fintype.card (Local.Trial p (Local.colors k)) ≤ 2^(n*(lg k+1)+(n+a)) := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact times (copies c _) (times (words _) e.le)
  have g : 1 ≤ Fintype.card (Bucket.Position p) := Fintype.card_pos
  change a ≤ Fintype.card (Bucket.Position p)*(2*n) at h
  dsimp only
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc]
  apply copies
  exact grow z (by nlinarith [Nat.mul_le_mul_right n (lg_le k),
    Nat.le_mul_of_pos_left ((k+2)*n) g])

theorem Finder.bits_bound [Numbered S] [Nonempty S] [Numbered I] [Nonempty I]
    [Numbered P] [Fintype P] [Fintype S] (f : Finder n S P I) (γ η : ℚ)
    (h : Fintype.card S ≤ 2^(Fintype.card P*m)) (hn : n ≤ m) :
    (f.build γ η).run.coins ≤ (f.build γ η).width*m := by
  let N := Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)
  let T := Schedule.rounds γ
  change bits (Roll S n N T) ≤ Search.width P N T*m
  rw [Search.width_eq,mul_assoc,add_mul]
  apply bits_le
  apply copies
  unfold Search.Stage
  rw [Fintype.card_prod]
  exact times h (copies (grow (words n) hn) N)

theorem local_bits (n k l : ℕ) :
    (localLine n k l).run.coins ≤ (localLine n k l).width*((k+4)*n) := by
  rw [localLine,plan_eq,Schedule.cut_eq]
  unfold descriptionLoop
  exact Finder.bits_bound (descriptions (Local.settings n k l) (Local.colors k) k
    (Local.batch k l) (Schedule.tries k l) (Local.denom l)) (Schedule.step l) (Schedule.tol l)
    (masks_le n k l (Schedule.tries k l)) (Nat.le_mul_of_pos_left n (by omega))

theorem parity_bits (n t l : ℕ) :
    (parity n t l).run.coins ≤ (parity n t l).width*(2*n) := by
  unfold parity
  dsimp only
  rw [plan_eq]
  unfold parityLoop
  let γ := Schedule.tol l/2
  let r := Schedule.searches γ (Schedule.slack γ (Schedule.tol l))
  exact Finder.bits_bound (parities (Bucket.plan n t γ) r) γ (Schedule.tol l)
    (tapes_le n t r γ) (by omega)

theorem grid_bits (p : Procedure n κ) (h : p.coins ≤ lineBudget n R)
    (hb : b ≤ R) (hm : m^2 ≤ R) :
    Fintype.card (Grid p b m) ≤ 2^gridBudget n R := by
  have f : Fintype.card (Fin b) ≤ 2^R := by
    rw [Fintype.card_fin]; exact hb.trans Nat.lt_two_pow_self.le
  simp only [Grid,Procedure.Random,Fintype.card_prod]
  refine times (grow (copies f n) (mul_comm n R).le) (times ?_ ?_)
  · exact grow (copies (words p.coins) _) (by rw [List.length_finRange]; gcongr)
  · exact grow (copies (copies (words n) b) (m^2))
      (Nat.mul_le_mul hm ((Nat.mul_le_mul_right n hb).trans_eq (mul_comm _ _)))

theorem sequence_bits (p : Procedure n κ)
    (h : Fintype.card (Grid p b m) ≤ 2^gridBudget n R)
    (hl : L^2 ≤ R) (hd : 2*(L*(B*m^2)) ≤ R) :
    Fintype.card (Sequence p b m L B) ≤ 2^seedBudget n R := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact times (hl.trans Nat.lt_two_pow_self.le)
    (times (grow (copies h _) (Nat.mul_le_mul_right _ hl))
      (grow (hd.trans Nat.lt_two_pow_self.le) (by omega)))

theorem seed_bits [Numbered S] [Fintype S] (h : Fintype.card S ≤ 2^seedBudget n R)
    (hj : J ≤ R) (hv : N ≤ R) :
    bits (Seed S n J N) ≤ Arithmetic.Plan.bits n R := by
  apply bits_le
  rw [Fintype.card_prod]
  exact times (grow (copies h J) (Nat.mul_le_mul_right _ hj))
    (grow (copies (words n) N) (Nat.mul_le_mul_right _ hv))

theorem lines_width {p : Lines n} {A : Algorithm n} (h : p.Models A) : p.width = A.κ := by
  obtain ⟨_,rfl,_⟩ := h; rfl

end DNF.Run

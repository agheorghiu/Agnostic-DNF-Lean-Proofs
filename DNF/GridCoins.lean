import DNF.Coins

/-! Fair-bit sampling of the random partition, all the line algorithms
and the independent auxiliary sections. -/
noncomputable section
namespace DNF.RandomBits
open Color Cartesian Restriction
variable {n b m R κ k : ℕ} {μ : Law (Line (Word n) κ)}

def lineBudget (n R : ℕ) := R*((R+4)*n)
def gridBudget (n R : ℕ) := R*n + (R*lineBudget n R + R*(n*R))
def seedBudget (n R : ℕ) := R + (R*gridBudget n R + (1+R+4*R+n))

theorem rows_draw (s : List (Fin b)) (h : μ.Coins k) :
    (draw (rows μ) s).Coins (s.length*k) := by
  induction s with
  | nil => exact Law.Coins.point _ _
  | cons j s ih =>
    rw [List.length_cons,Nat.succ_mul,draw]
    exact ih.bind fun _ => h.map _

theorem grid [NeZero b] (h : μ.Coins (lineBudget n R)) (power : Dyadic b)
    (hb : b ≤ R) (hm : m^2 ≤ R) : (tapes μ b m).Coins (gridBudget n R) := by
  obtain ⟨i,e⟩ := power
  have c : (uniform (Paint n b)).Coins (R*n) := by
    have hi := Nat.lt_two_pow_self (n := i)
    exact (Law.Coins.finite (a := i*n)
      (by simp only [Paint,Fintype.card_fun,Fintype.card_fin,e,pow_mul])).up
      (Nat.mul_le_mul_right _ (by omega))
  have w := rows_draw (List.finRange b) h
  rw [List.length_finRange] at w
  let I := {j : Fin b // j ≠ 0}
  have p : (uniform (Rest n (0 : Fin b))).Coins (n*R) := by
    have count : Fintype.card I ≤ b :=
      (Fintype.card_le_of_injective (@Subtype.val (Fin b) (fun j => j ≠ 0))
        Subtype.val_injective).trans_eq (Fintype.card_fin _)
    exact (Law.Coins.finite (a := n*Fintype.card I)
      (by simp [Rest,I,Word,Fintype.card_fun,pow_mul])).up
      (Nat.mul_le_mul_left _ (count.trans hb))
  exact c.bind fun _ => (w.up (Nat.mul_le_mul_right _ hb)).bind fun _ =>
    ((p.iid _).up (Nat.mul_le_mul_right _ hm)).map _

theorem grid_le (n : ℕ) (h : 1 ≤ R) : gridBudget n R ≤ seedBudget n R :=
  (Nat.le_mul_of_pos_left _ h).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))

theorem rounded (x : ℝ) : Dyadic (Params.up x) := ⟨_,rfl⟩

theorem beta (m d : ℕ) : Dyadic (Threshold.beta m d) :=
  (rounded _).mul ((rounded _).pow _)

theorem agn (d w : ℕ) : Dyadic (Agnostic.blocks d w) :=
  ((rounded _).pow d).mul (rounded _)

theorem trade (m d D : ℕ) : Dyadic (Threshold.blocks m d D) :=
  (beta m d).mul (rounded _)

end DNF.RandomBits

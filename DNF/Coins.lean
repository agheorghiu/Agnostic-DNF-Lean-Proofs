import DNF.Independent
import DNF.Arrays

/-! An exact budget of independent fair bits, allowing unused suffixes.
This is a bound on randomness, independent of the cost of decoding a seed. -/
noncomputable section
namespace DNF
open Restriction
variable {X Y : Type} {a b c n m k l : ℕ}

def Dyadic (k : ℕ) := ∃ a : ℕ, k = 2^a

theorem Dyadic.mul (h : Dyadic a) (k : Dyadic b) : Dyadic (a*b) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,(pow_add _ _ _).symm⟩

theorem Dyadic.pow (h : Dyadic a) (k : ℕ) : Dyadic (a^k) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i*k,(pow_mul _ _ _).symm⟩

namespace Law
variable {μ : Law X}

def Coins (μ : Law X) (a : ℕ) := ∃ f : Word a → X, (uniform _).map f = μ

namespace Coins
theorem point (x : X) (a : ℕ) : Coins (Law.point x) a :=
  ⟨fun _ => x,Law.same fun f => (uniform (Word a)).const (f x)⟩

theorem map (h : μ.Coins a) (f : X → Y) : (μ.map f).Coins a :=
  let ⟨g,e⟩ := h
  ⟨f ∘ g, by rw [← e]; rfl⟩

theorem finite [Fintype X] [Nonempty X] (card : Fintype.card X = 2^a) :
    (uniform X).Coins a := by
  let e : Word a ≃ X := Fintype.equivOfCardEq (by simp [card,Word,Fintype.card_fun])
  exact ⟨e,Law.same fun _ => uniform_equiv e _⟩

theorem word (a : ℕ) : (uniform (Word a)).Coins a := ⟨id,rfl⟩

theorem bind {k : X → Law Y} (h : μ.Coins a) (t : ∀ x, (k x).Coins b) :
    (μ.bind k).Coins (a+b) := by
  obtain ⟨f,rfl⟩ := h
  choose g eg using t
  have w : (uniform (Word a × Word b)).Coins (a+b) :=
    finite (by simp [Word,Fintype.card_fun,pow_add])
  convert w.map (fun z => g (f z.1) z.2) using 1
  apply Law.same; intro v
  rw [avg_bind,avg_map,avg_map,uniform_prod]
  apply Law.congr; intro x
  rw [← eg]; rfl

theorem up (h : μ.Coins a) (le : a ≤ b) : μ.Coins b := by
  have u : μ.bind Law.point = μ := rfl
  rw [← Nat.add_sub_of_le le,← u]
  exact h.bind fun _ => point _ _

theorem iid (h : μ.Coins a) (k : ℕ) : (μ.iid k).Coins (k*a) := by
  induction k with
  | zero => exact point _ _
  | succ k ih =>
    rw [Law.iid,Nat.succ_mul,add_comm (k*a)]
    exact h.bind fun _ => ih.map _

theorem fin [NeZero m] (h : Dyadic m) (le : m ≤ 2^a) :
    (uniform (Fin m)).Coins a := by
  obtain ⟨j,e⟩ := h
  exact (finite (a := j) (by rw [Fintype.card_fin,e])).up
    (le_of_not_gt fun k => (not_le_of_gt (Nat.pow_lt_pow_right (by decide) k)) (e ▸ le))

theorem supported {p : X → Prop} (h : μ.Coins a) (ok : μ.Supports p) :
    ∃ f : Word a → X, (uniform _).map f = μ ∧ ∀ z, p (f z) := by
  classical
  obtain ⟨f,rfl⟩ := h
  refine ⟨f,rfl,fun z => ?_⟩
  by_contra bad
  have e := ok (fun x => event (¬ p x)) (fun _ => 0) (fun x hx => event_false (not_not.mpr hx))
  rw [avg_map,Law.const,uniform,div_eq_zero_iff] at e
  have t : 0 < ∑ x, event (¬p (f x)) :=
    Finset.sum_pos' (fun _ _ => event_nonneg _) ⟨z,Finset.mem_univ _,by rw [event_true bad]; norm_num⟩
  exact e.elim (ne_of_gt t) (by positivity)

end Coins
end Law

namespace RandomBits
open Bucket Update
variable {r L : ℕ} {θ : ℝ} {P I U : Type} [Fintype P] [Fintype I] [Nonempty I]

theorem tape (n L : ℕ) (θ : ℝ) :
    let P := plan n L θ
    ∃ a, Fintype.card (Tape P) = 2^a ∧ a ≤ Fintype.card (Position P)*(2*n) := by
  let P := plan n L θ
  let j := Nat.clog 2 (16*L^2+1)
  have q : P.q = 2^j := rfl
  have t : Fintype.card (Position P) = M P*2^P.l := by
    simpa using (queries P 1)
  have w : 1 ≤ M P := Nat.succ_pos _
  have u : j ≤ M P := (Nat.lt_two_pow_self.le.trans_eq q.symm).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos P.d)).trans (Nat.le_succ _))
  refine ⟨j*n + (n*P.l + n),?_,?_⟩
  · change Fintype.card (Tape P) = _
    simp only [Tape,Bins,Seed,Bucket.Matrix,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,pow_add,pow_mul,q]
  · change _ ≤ Fintype.card (Position P)*(2*n)
    rw [t]
    have b := Nat.le_mul_of_pos_right (M P) (Nat.two_pow_pos P.l)
    have c : P.l+1 ≤ M P*2^P.l := Nat.lt_two_pow_self.trans_le
      (Nat.le_mul_of_pos_left _ w)
    nlinarith [Nat.mul_le_mul_right n (u.trans b),Nat.mul_le_mul_right n c]

theorem bucket (n L r : ℕ) (θ : ℝ) :
    let P := plan n L θ
    (uniform (Fin r → Tape P)).Coins (Fintype.card (Fin r × Position P)*(2*n)) := by
  obtain ⟨a,e,le⟩ := tape n L θ
  refine (Law.Coins.finite (a := a*r) (by rw [Fintype.card_fun,Fintype.card_fin,e,pow_mul])).up ?_
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc,mul_comm a]
  exact Nat.mul_le_mul_left _ le

theorem local_trials (n k l r : ℕ) :
    let P := Local.settings n k l
    (uniform (Fin r → Local.Trial P (Local.colors k))).Coins
      (Fintype.card (Fin r × Position P)*((k+4)*n)) := by
  let P := Local.settings n k l
  have h := tape n (Local.batch k l) (Local.cutoff l)
  obtain ⟨a,e,le⟩ := h
  have q : Local.colors k = 2^(Cost.lg k+1) := (pow_succ' _ _).symm
  have z : Fintype.card (Local.Trial P (Local.colors k)) =
      2^((Cost.lg k+1)*n + (n+a)) := by
    change Fintype.card (Local.Paint n (Local.colors k) × Word n × Tape P) = _
    simp only [Local.Paint,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,q,pow_add,pow_mul,show Fintype.card (Tape P) = 2^a from e]
  refine (Law.Coins.finite (a := ((Cost.lg k+1)*n + (n+a))*r)
    (by rw [Fintype.card_fun,Fintype.card_fin,z,pow_mul])).up ?_
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc,mul_comm _ r]
  apply Nat.mul_le_mul_left
  change _ ≤ Fintype.card (Position P)*((k+4)*n)
  have g : 1 ≤ Fintype.card (Position P) := Fintype.card_pos
  have t : a ≤ Fintype.card (Position P)*(2*n) := le
  nlinarith [Nat.mul_le_mul_right n (Cost.lg_le k),Nat.le_mul_of_pos_left ((k+2)*n) g]

theorem line [Numbered I] [Numbered P] (A : Search (Word n) U P I) (γ η : ℝ)
    (h : A.draw.Coins (Fintype.card P * m)) (le : n ≤ m) :
    (A.solve γ η).Coins (Search.length P I γ η * m) := by
  let N := checks γ (allowance γ η) (Fintype.card I)
  have s : (A.sample N).Coins ((Fintype.card P + N)*m) := by
    rw [add_mul]
    exact h.bind fun _ => (((Law.Coins.word n).iid N).up (Nat.mul_le_mul_left N le)).map _
  have e : Search.length P I γ η * m = rounds γ * ((Fintype.card P + N)*m) := by
    rw [Search.length,Search.width_eq,mul_assoc]
  rw [e]
  exact (s.iid _).map _

theorem local_line (n k l : ℕ) :
    (Reduction.line n k l).tape.Coins ((Reduction.line n k l).κ * ((k+4)*n)) :=
  line (Local.engine (Naming.all n k) n l) _ _ (local_trials n k l _)
    (Nat.le_mul_of_pos_left _ (by omega))

theorem parity_line (n t : ℕ) (η : ℝ) :
    (Parity.line n t η).Coins (Search.length
      (Parity.Addresses (plan n t (η/2)) (repetitions (η/2) (allowance (η/2) η)))
      (Parity.Candidates (plan n t (η/2)) (repetitions (η/2) (allowance (η/2) η)))
      (η/2) η * (2*n)) :=
  line (Parity.engine n t η) _ _ (bucket _ _ _ _) (by omega)

end RandomBits
end DNF

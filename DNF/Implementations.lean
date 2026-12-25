import DNF.KernelBounds

/-! Circuit and query guarantees for the same distributions as in
`Learning.lean`. The arithmetic size and evaluation bound is `R^106`
where R is the bound on the largest arrays. -/
noncomputable section
namespace DNF.Arithmetic
open Restriction Cost Oracle Params Threshold Circuit Switch
variable {n s b m d D w R B : ℕ} {ε δ W : ℝ}

theorem validated [NeZero b] [NeZero m] [Fact (4 ≤ R)]
    {A : Algorithm n} (h : Ready A b m R) (power : Dyadic b)
    (q : marginBatch ε δ (A.queries b) ≤ R) :
    Realizes R (marginBatch ε δ (A.queries b)) label (fun Y => train (A.reconstruct b m) Y ε δ) := by
  have j : trials δ ≤ R := (Nat.le_mul_of_pos_right _ (show 0 < A.queries b from
    one_le_pow₀ h.positive)).trans ((Nat.le_add_right _ _).trans q)
  refine ⟨single A b m h.comm,trials δ,validation ε δ (trials δ),inferInstance,
    single_cert A h.comm h.cost h.size j ((Nat.le_add_left _ _).trans q),?_,
    (h.coins power).up (RandomBits.grid_le _ (le_trans (NeZero.pos (trials δ)) j)),?_⟩
  · change trials δ*(Fintype.card (Color.Addresses b A.κ)*1)+_ = _
    rw [A.addresses,mul_one]; rfl
  · intro Y; rw [single_eq]; rfl

theorem validated_agnostic [NeZero b] [NeZero m] [NeZero B] [Fact (4 ≤ R)]
    {A : Algorithm n} (h : Ready A b m R) (power : Dyadic b) (ht : Dyadic (B*m^2))
    (hp : Precise B A) (hb : B*m^2 ≤ 2^(4*R))
    (q : agnosticBatch ε δ (A.queries b) ≤ R) :
    let L := Agnostic.scale ε
    let J := Agnostic.trials ε δ
    Realizes R (agnosticBatch ε δ (A.queries b)) id
      (fun y => validate (Quadratic.learn (fun _ => A.reconstruct b m) L y) y J (validation (ε/2) δ J)) := by
  let L := Agnostic.scale ε
  let J := Agnostic.trials ε δ
  have p : 0 < A.queries b := one_le_pow₀ h.positive
  have lp : 0 < L := NeZero.pos _
  have a : J * (L^2 * A.queries b * L^2) ≤ R := (Nat.le_add_right _ _).trans q
  have j : J ≤ R := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^2*A.queries b*L^2)).trans a
  have l : L^2 ≤ R := (Nat.le_mul_of_pos_left _ (by positivity : 0 < L^2*A.queries b)).trans
    ((Nat.le_mul_of_pos_left _ (NeZero.pos J)).trans a)
  refine ⟨agn A b m L B h.comm,J,validation (ε/2) δ J,inferInstance,
    agn_cert A h.comm h.cost hp hb h.size l j ((Nat.le_add_left _ _).trans q),?_,
    pre_coins A (h.coins power) l (RandomBits.rounded _) ht hb,?_⟩
  · change J*(Fintype.card (Fin (L^2) × Color.Addresses b A.κ)*L^2)+_ = _
    rw [Fintype.card_prod,Fintype.card_fin,A.addresses]; rfl
  · intro y; rw [agn_eq _ _ hp]; rfl

theorem agnostic (n d : ℕ) (hw : 2 ≤ w) (he : 0 < ε) (hd : 0 < δ) :
    Realizes (bound n (agnE d w ε) δ) (agnQ n d w ε δ) id
      (fun y : Score (Word n) => Agnostic.algorithm d w y ε δ) := by
  have h := local_grid n δ (width_range hw).1 (show 64*width w ≤ Agnostic.amt d w ε from
    le_max_left _ _) (Cost.budget d w ε).1
  refine validated_agnostic (ε := ε) (δ := δ) h (RandomBits.agn _ _) ⟨_,dyadic _⟩
    (local_precision _ _ _) ?_
    (Cost.agnostic n d hw he hd).1
  rw [dyadic]
  have hu : Agnostic.amt d w ε ≤ agnE d w ε :=
    (Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (Nat.le_add_right _ _)
  have e := (Nat.lt_two_pow_self (n := 240*agnE d w ε+16*dim n+conf δ))
  dsimp only [bound,agnE] at e hu ⊢
  exact pow2 (by have : 1 ≤ dim n := Nat.succ_pos _; omega)

theorem trade (n m d : ℕ) (hD : 2 ≤ D) (hw : 1 ≤ W)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    Realizes (bound n (tradeE m d D W ε) δ) (tradeQ n m d D W ε δ) label
      (fun Y => train (reconstruction n m d D W ε) Y ε δ) := by
  let b := blocks m d D
  let u := amt m d D W ε
  have h : (b:ℝ)*(256*M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp (le_max_right _ _)
  have p := (margin_room hw he hu (NeZero.pos b) _ (by linarith [weight hw m d]) h).1
  have k : 64*D ≤ u := le_max_left _ _
  have q : tradeQ n m d D W ε δ ≤ bound n (tradeE m d D W ε) δ :=
    grow (Cost.trade n m d hD hw he hu hd).1 (by dsimp only [tradeE,Cost.charge]; omega)
  exact validated (ε := ε) (δ := δ) (local_grid n δ hD k p) (RandomBits.trade _ _ _) q

theorem threshold (n m d : ℕ) (hw : 1 ≤ W)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let b := beta m (d+1)
    Realizes (bound n (b*precision b d W ε) δ) (fastQ n b d W ε δ) label
      (fun Y => train (fast n m d W ε) Y ε δ) := by
  let b := beta m (d+1)
  have h : (b:ℝ)*(128*K d*W)/ε ≤ 2^precision b d W ε := by
    rw [← mul_assoc,← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp le_rfl
  obtain ⟨p,_,z⟩ := margin_room hw he hu (NeZero.pos b) _ (by nlinarith [K_ge d]) h
  exact validated (ε := ε) (δ := δ) (fast_grid n δ z p) (RandomBits.beta _ _)
    (Cost.threshold n d (NeZero.pos b) hw he hu hd).1

theorem main (n s d : ℕ) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let c := Realizable.costs s d ε
    Realizes (bound n (min c.1 c.2) δ) (mainQ n s d ε δ) label
      (fun Y : Hyp (Word n) => Realizable.algorithm s d Y ε δ) := by
  have hw : (1:ℝ) ≤ 2*s+3 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  unfold mainQ Realizable.algorithm
  dsimp only
  split
  · rename_i h
    rw [min_eq_left h]
    exact trade n _ d (width_range (wide_enough s (d+2))).1 hw he hu hd
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact threshold n _ d hw he hu hd

theorem arithmetic_size (n E : ℕ) (δ : ℝ) :
    bound n E δ^106 ≤ 2^(25440*E)*((8*(n+2))^16*(2*(Params.bits (1/δ)+2)))^106 := by
  have h := Nat.pow_le_pow_left (polynomial n (240*E) δ) 106
  rw [mul_assoc (2^(240*E)),mul_pow,← pow_mul 2 (240*E),show 240*E*106 = 25440*E by omega] at h
  exact h

end DNF.Arithmetic

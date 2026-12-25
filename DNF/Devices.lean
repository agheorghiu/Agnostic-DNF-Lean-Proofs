import DNF.Assembly
import DNF.DrawBounds

/-! End-to-end implementations with a single circuit for all coin
strings. The parameter bounds do not depend on the labels. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Cost Oracle Params Threshold Circuit Switch
variable {n s b m d D w R B : ℕ} {ε δ W : ℝ}

theorem marginDevice [NeZero b] [NeZero m] [hr : Fact (4 ≤ R)]
    {A : Algorithm n} (h : Prepared A b m R) (q : marginBatch ε δ (A.queries b) ≤ R) :
    Compiles R (marginBatch ε δ (A.queries b)) label (fun Y => train (A.reconstruct b m) Y ε δ) := by
  have j : trials δ ≤ R := (Nat.le_mul_of_pos_right _ (show 0 < A.queries b from
    one_le_pow₀ h.positive)).trans ((Nat.le_add_right _ _).trans q)
  have base := hr.out
  have c := plan (single A b m h.comm) ((singleDraw A h.comm h.size h.sampling).up
    (Nat.pow_le_pow_right (by omega) (by decide))) h.dimension (show 1 ≤ R by omega) j
    (show validation ε δ (trials δ) ≤ R from (Nat.le_add_left _ _).trans q)
    ((A.addresses b).le.trans h.size) label
  simp_rw [single_eq] at c
  have e : (single A b m h.comm).calls (trials δ) (validation ε δ (trials δ)) =
      marginBatch ε δ (A.queries b) := by
    change trials δ*(Fintype.card (Color.Addresses b A.κ)*1)+_ = _
    rw [A.addresses,mul_one]; rfl
  rw [e] at c
  exact c

theorem multiDevice [NeZero b] [NeZero m] [NeZero B] [Fact (4 ≤ R)]
    {A : Algorithm n} (h : Prepared A b m R) (ht : Dyadic (B*m^2)) (hp : Precise B A)
    (hb : 2*(Agnostic.scale ε*(B*m^2)) ≤ R) (q : agnosticBatch ε δ (A.queries b) ≤ R) :
    let L := Agnostic.scale ε
    let J := Agnostic.trials ε δ
    Compiles R (agnosticBatch ε δ (A.queries b)) id
      (fun y => validate (Quadratic.learn (fun _ => A.reconstruct b m) L y) y J (validation (ε/2) δ J)) := by
  let L := Agnostic.scale ε
  let J := Agnostic.trials ε δ
  let N := validation (ε/2) δ J
  have p : 0 < A.queries b := one_le_pow₀ h.positive
  have lp : 0 < L := NeZero.pos _
  have a : J * (L^2 * A.queries b * L^2) ≤ R := (Nat.le_add_right _ _).trans q
  have j : J ≤ R := (Nat.le_mul_of_pos_right _ (by positivity : 0 < L^2*A.queries b*L^2)).trans a
  have r := (Nat.le_mul_of_pos_left _ (NeZero.pos J)).trans a
  have l : L^2 ≤ R := (Nat.le_mul_of_pos_left _ (by positivity : 0 < L^2*A.queries b)).trans r
  have pos : Fintype.card (Fin (L^2) × Color.Addresses b A.κ) = L^2 * A.queries b := by
    rw [Fintype.card_prod,Fintype.card_fin,A.addresses]
  have sz := pos.le.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < L^2)).trans r)
  have c := plan (full A b m L B h.comm) (fullDraw A h.comm h.size h.sampling hp
    (RandomBits.rounded _) ht l hb) h.dimension l j
    (show N ≤ R from (Nat.le_add_left _ _).trans q) sz id
  simp_rw [full_eq _ _ hp] at c
  have e : (full A b m L B h.comm).calls J N = agnosticBatch ε δ (A.queries b) := by
    change J*(Fintype.card (Fin (L^2) × Color.Addresses b A.κ)*L^2)+_ = _
    rw [pos]; rfl
  rw [e] at c
  exact c

theorem agnostic (n d : ℕ) (hw : 2 ≤ w) (he : 0 < ε) (hd : 0 < δ) :
    Compiles (bound n (agnE d w ε) δ) (agnQ n d w ε δ) id
      (fun y : Score (Word n) => Agnostic.algorithm d w y ε δ) := by
  obtain ⟨p,q⟩ := Cost.budget d w ε
  have h := localGrid n δ (width_range hw).1
    (show 64*Params.width w ≤ Agnostic.amt d w ε from le_max_left _ _) p (RandomBits.agn _ _)
  refine multiDevice (ε := ε) (δ := δ) h ⟨_,dyadic _⟩ (local_precision _ _ _) ?_
    (Cost.agnostic n d hw he hd).1
  rw [dyadic]
  have hu : Agnostic.amt d w ε ≤ agnE d w ε :=
    (Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (Nat.le_add_right _ _)
  have : 1 ≤ dim n := Nat.succ_pos _
  exact Cost.grow (times (by decide : 2 ≤ 2^1) (times q le_rfl))
    (by omega)

theorem trade (n m d : ℕ) (hD : 2 ≤ D) (hw : 1 ≤ W)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    Compiles (bound n (tradeE m d D W ε) δ) (tradeQ n m d D W ε δ) label
      (fun Y => train (reconstruction n m d D W ε) Y ε δ) := by
  let b := blocks m d D
  let u := amt m d D W ε
  have h : (b:ℝ)*(256*M m d W)/ε ≤ 2^u := by
    rw [← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp (le_max_right _ _)
  have p := (margin_room hw he hu (NeZero.pos b) _ (by linarith [weight hw m d]) h).1
  have k : 64*D ≤ u := le_max_left _ _
  have q : tradeQ n m d D W ε δ ≤ bound n (tradeE m d D W ε) δ :=
    Cost.grow (Cost.trade n m d hD hw he hu hd).1 (by dsimp only [tradeE,Cost.charge]; omega)
  exact marginDevice (ε := ε) (δ := δ) (localGrid n δ hD k p (RandomBits.trade _ _ _)) q

theorem threshold (n m d : ℕ) (hw : 1 ≤ W)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let b := beta m (d+1)
    Compiles (bound n (b*precision b d W ε) δ) (fastQ n b d W ε δ) label
      (fun Y => train (fast n m d W ε) Y ε δ) := by
  let b := beta m (d+1)
  have h : (b:ℝ)*(128*K d*W)/ε ≤ 2^precision b d W ε := by
    rw [← mul_assoc,← mul_assoc,mul_comm (b:ℝ)]; exact bits_le.mp le_rfl
  obtain ⟨p,_,z⟩ := margin_room hw he hu (NeZero.pos b) _ (by nlinarith [K_ge d]) h
  exact marginDevice (ε := ε) (δ := δ) (fastGrid n δ z p (RandomBits.beta _ _))
    (Cost.threshold n d (NeZero.pos b) hw he hu hd).1

theorem main (n s d : ℕ) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    let c := Realizable.costs s d ε
    Compiles (bound n (min c.1 c.2) δ) (mainQ n s d ε δ) label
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

end DNF.Dynamic

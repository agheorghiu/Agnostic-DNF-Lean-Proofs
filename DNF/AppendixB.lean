import DNF.Coordinates
import DNF.Consequences
import DNF.Tails

/-! The same monotone read-once DNF on the ordinary cube witnesses
the approximation, concentration, regression and large-coefficient
statements. A sparse threshold score classifies it exactly. -/
noncomputable section
open Finset Real
namespace DNF.Tribes
open Restriction Circuit
variable {n : ℕ} {ε τ : ℝ}

def scale (n : ℕ) (ε : ℝ) := (n:ℝ)^(logb 2 (1/ε)/64)

structure Witness (n : ℕ) (ε : ℝ) where
  f : Pred n
  small : Agnostic.Size n f
  positive : Monotone f
  once : ReadOnce f
  Y : Hyp (Word n)
  good : 4*ε ≤ corr (signed f) Y.val
  cap : ℝ
  pos : 0 < cap
  low : ∀ i, |(Walsh.cube n).hat Y.val i| ≤ cap
  bound : cap * scale n ε ≤ ε
  threshold : ∃ p : Word n → ℝ, (∀ x, sgn (p x) = signed f x) ∧
    ((Walsh.cube n).supp p).card ≤ 1+n^2

theorem witnesses (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    Nonempty (Witness n ε) := by
  obtain ⟨N,h⟩ := parameters a
  refine ⟨N,fun n hn ε he hu => ?_⟩
  obtain ⟨w,t,hw,sz,ht,lim⟩ := h n hn ε he hu
  obtain ⟨m,hm,hq,hq',bal⟩ := balance hw
  have dim : t*m*w ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans sz
  have le := (Nat.le_mul_of_pos_right (t*m) hw).trans dim
  let r := n-t*m*w
  have d : t*m*w+r = n := by unfold r; omega
  let e := coordinates d
  let F := formula e (fun _ => true)
  let y : Word n → ℝ := labels ∘ (flat e).symm
  have yf : y ∘ flat e = labels := by funext; simp [y]
  refine ⟨⟨F,size e _ le,monotone e,⟨_,inferInstance,block e,by simpa using le,read_once e,
    fun _ => Iff.rfl⟩,⟨y,fun _ => labels_sign _⟩,?_,(2*p w)^t,by unfold p; positivity,?_,lim,?_⟩⟩
  · change 4*ε ≤ corr (signed F) y
    have eq : corr (signed F) y = corr (signed F ∘ flat e) (y ∘ flat e) :=
      (uniform_equiv (flat e) (fun x => signed F x * y x)).symm
    rw [eq,yf,sign_flat e,labels_corr]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hq t,
      pow_le_pow_left₀ (by linarith : 0 ≤ 2*q w m-1) (by linarith : 2*q w m-1 ≤ q w m) t]
  · intro i
    obtain ⟨s,rfl⟩ := (flat e).surjective i
    change |(Walsh.cube n).hat y (flat e s)| ≤ _
    rw [← flat_hat e,yf]
    exact labels_hat bal _
  · obtain ⟨p,hp,hc⟩ := classification d hw sz
    refine ⟨p ∘ (flat e).symm,?_,?_⟩
    · intro x
      obtain ⟨z,rfl⟩ := (flat e).surjective x
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,hp] using
        (congrFun (sign_flat e) z).symm
    · rw [← (flat_spectrum e _).2,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
      exact hc

namespace Witness
variable (W : Witness n ε)

theorem regression (he : 0 < ε) (g : Word n → ℝ)
    (h : l1 (signed W.f-g) ≤ 2*ε ∨ l1 (W.Y.val-g) ≤ l1 (W.Y.val-signed W.f)+2*ε) :
    2*scale n ε ≤ (Walsh.cube n).mass g ∧ scale n ε ≤ ((Walsh.cube n).supp g).card :=
  (Walsh.cube n).support_lower he W.Y.property (is_sign W.f) W.good W.pos W.low W.bound g
    (h.elim (approximation_fit _ _ _) id)

theorem hard (he : 0 < ε) : Hard n ε W.f :=
  fun g hg => W.regression he g (.inl hg)

theorem concentration (he : 0 < ε) (S : Finset (Word n)) {ζ : ℝ}
    (hz : ζ ≤ 4*ε^2) (tail : ∑ i ∈ Sᶜ, (Walsh.cube n).hat (signed W.f) i ^ 2 ≤ ζ) :
    (2*scale n ε)^2 ≤ S.card := by
  obtain ⟨_,_,hl,hm⟩ := (Walsh.cube n).concentration (is_sign W.f).bounded S tail
  have e := hl.trans ((sqrt_le_iff).mpr ⟨by positivity,by linarith⟩ : √ζ ≤ 2*ε)
  have h := (W.regression he _ (.inl e)).1.trans hm
  exact (sq_le_sq₀ (by unfold scale; positivity) (by positivity)).mpr h |>.trans_eq
    (sq_sqrt (by positivity))

def translated (z : Word n) := fun x => (Walsh.Shift.cubeShift n).add x z

theorem shift_once (z : Word n) : ∃ (I : Type) (_ : Fintype I) (B : I → Finset (Fin n)),
    Fintype.card I ≤ n ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ x, W.f (translated z x) ↔ ∃ i, ∀ a ∈ B i, x a = !(z a) := by
  obtain ⟨I,fi,B,sz,disj,h⟩ := W.once
  refine ⟨I,fi,B,sz,disj,fun x => (h _).trans ?_⟩
  apply exists_congr
  intro i
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  change xor (x a) (z a) = true ↔ x a = !(z a)
  cases x a <;> cases z a <;> decide

theorem shift_size (z : Word n) : Agnostic.Size n (W.f ∘ translated z) := by
  obtain ⟨u,C,sz,h⟩ := W.small
  let T (t : Pattern n) : Pattern n := ⟨t.vars,translated z t.val⟩
  have eq (t : Pattern n) (x) : (T t).holds x ↔ t.holds (translated z x) := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    change x i = xor (t.val i) (z i) ↔ xor (x i) (z i) = t.val i
    cases x i <;> cases t.val i <;> cases z i <;> decide
  refine ⟨u,C.map T,by simpa using sz,fun x => ?_⟩
  simpa only [Function.comp_apply,Description.satisfies,List.forall_mem_map,eq] using h (translated z x)

def report (τ : ℝ) (g : Word n → ℝ) (i : Word n) : Option ℝ :=
  if τ ≤ |(Walsh.cube n).hat g i| then some ((Walsh.cube n).hat g i) else none

theorem empty_report (ht : W.cap < τ) (z : Word n) :
    report τ (W.Y.val ∘ translated z) = fun _ => none := by
  funext i
  apply if_neg
  change ¬τ ≤ |(Walsh.cube n).hat (fun x => W.Y.val ((Walsh.Shift.cubeShift n).add x z)) i|
  rw [(Walsh.Shift.cubeShift n).hat_add,abs_mul,Walsh.unit,mul_one]
  exact not_le.mpr ((W.low i).trans_lt ht)

theorem blind (he : 0 < ε) (ht : W.cap < τ)
    (learner : (Word n → Option ℝ) → Law (Hyp (Word n))) :
    (uniform _).avg (fun z : Word n =>
      let y := W.Y.val ∘ translated z
      (learner (report τ y)).prob (fun h => ∀ f, Agnostic.Size n f →
        risk y h.val ≤ risk y (signed f) + ε)) ≤ W.cap^2/(4*ε^2) := by
  refine le_trans ?_ ((Walsh.Shift.cubeShift n).hidden he W.low W.good (learner (fun _ => none)))
  apply Law.mono
  intro z
  dsimp only
  rw [W.empty_report ht]
  exact Law.prob_mono _ fun _ h => h _ (W.shift_size z)

/-- A bound uniform in the unknown translate, accuracy range, reporting
threshold and learner, after averaging over the translate. -/
theorem blind_limit (hn : 1 ≤ n) (he : 0 < ε) (hu : ε ≤ 1/8) (ht : W.cap < τ)
    (learner : (Word n → Option ℝ) → Law (Hyp (Word n))) :
    (uniform _).avg (fun z : Word n =>
      let y := W.Y.val ∘ translated z
      (learner (report τ y)).prob (fun h => ∀ f, Agnostic.Size n f →
        risk y h.val ≤ risk y (signed f) + ε)) ≤ chance n := by
  refine (W.blind he ht learner).trans ?_
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have a : 1 ≤ logb 2 (1/ε) := by
    conv_lhs => rw [← logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have t : W.cap ≤ ε * chance n := by
    rw [chance,rpow_neg pos.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one
      (show (1:ℝ)/64 ≤ logb 2 (1/ε)/64 by linarith)) W.pos.le).trans W.bound
  have l : 0 ≤ chance n := by unfold chance; positivity
  have u : chance n ≤ 1 := rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ W.pos.le t 2).trans ?_
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show chance n^2 ≤ 4*chance n by nlinarith) (sq_nonneg ε)]

end Witness
end DNF.Tribes

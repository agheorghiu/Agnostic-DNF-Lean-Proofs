import DNF.Circuits
import DNF.Representations

/-! One margin witness works for both threshold learners. Its index
type and coefficients are used in the analysis alone. -/
noncomputable section
open Finset
namespace DNF
open Circuit Restriction

structure Separator {n : ℕ} (Y : Hyp (Word n)) (m d : ℕ) (W : ℝ) where
  I : Type
  [finite : Fintype I]
  a : I → ℝ
  g : I → Pred n
  child : ∀ i, Layered m 1 (d+1) (g i)
  bound : budget a ≤ W
  margin : ∀ x, 1 ≤ Y.val x * linear a (fun i => bit (g i)) x
attribute [instance] Separator.finite

variable {n s d m : ℕ} {W : ℝ} {f : Pred n}
namespace Separator
variable {Y : Hyp (Word n)} (H : Separator Y m d W)

def score := linear H.a (fun i => bit (H.g i))

theorem bounded (x) : |H.score x| ≤ W := by
  refine (linear_bound H.a (fun i => bit (H.g i)) (H := 1) (fun i y => ?_) x).trans ?_
  · exact (abs_of_nonneg (event_nonneg _)).le.trans (event_le _)
  · rw [mul_one]; exact H.bound

include H in
theorem one_le : 1 ≤ W := by
  let x : Word n := fun _ => false
  have h : 1 ≤ Y.val x * H.score x := H.margin x
  have b := H.bounded x
  rcases Y.property x with e|e <;> rw [e] at h <;> linarith [abs_le.mp b]

end Separator

namespace Circuit
def copy (i : Fin m) := Gate.mk true {i}
def pad (i : Fin m) : (d : ℕ) → Network m d
  | 0 => .out i
  | d+1 => .layer copy (pad i d)

theorem pad_eval (i : Fin m) (d : ℕ) (v : Fin m → Prop) : (pad i d).eval v ↔ v i := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => rw [pad,Network.eval,ih]; simp [copy,Gate.eval]

theorem static (hm : 0 < m) (hf : Simple 1 f) : Layered m 1 d f :=
  package (fun x _ => f x) (fun _ => hf) (pad ⟨0,hm⟩ d)
    (fun x => (pad_eval ⟨0,hm⟩ d (fun _ => f x)).symm)

theorem const_layer (hm : 0 < m) (b : Bool) : Layered m 1 d (fun _ : Word n => b = true) :=
  static hm ⟨b,[],by simp,by simp [Description.satisfies]⟩

theorem group_layer (hm : 0 < m) (g : Group n) : Layered m 1 d (fun x => ¬holds g x) := by
  have e : output g false = fun x => ¬holds g x := by funext x; simp [output]
  rw [← e]; exact static hm (output_simple _ _)

def polarity (a : Bool) : ℝ := if a then 1 else -1

theorem count_margin {I : Type} [Fintype I] [DecidableEq I] (a : Bool) (S : Finset I)
    (q : I → Prop) (y : Prop) (e : y ↔ ((∀ i ∈ S, ¬q i) ↔ a = true)) :
    1 ≤ (2*event y-1) * (polarity a +
      ∑ i, (if i ∈ S then -2*polarity a else 0) * event (q i)) := by
  classical
  have eq : (∑ i, (if i ∈ S then -2*polarity a else 0) * event (q i)) =
      -2*polarity a * ∑ i ∈ S, event (q i) := by
    rw [mul_sum]
    simp [ite_mul,← sum_filter]
  rw [eq]
  by_cases h : ∀ i ∈ S, ¬q i
  · rw [sum_eq_zero fun i hi => event_false (h i hi)]
    rw [e,iff_true_intro h]
    cases a <;> norm_num [polarity]
  · have hh := h
    push_neg at hh
    obtain ⟨i,hi,hq⟩ := hh
    have k := single_le_sum (s := S) (fun j _ => event_nonneg (q j)) hi
    rw [event_true hq] at k
    cases a <;> norm_num [e,h,polarity] <;> linarith

theorem top (hf : Computes s (d+3) f) (hm : 2*s ≤ m) :
    Nonempty (Separator (⟨signed f,is_sign f⟩ : Hyp _) m d (2*s+3)) := by
  classical
  obtain ⟨G,v,i,hv,hi,rfl⟩ := hf
  have hm' : 0 < m := by have := i.isLt; omega
  let b := (G.gate i).isAnd
  let S := insert (none : Option (Fin s)) ((G.gate i).src.image some)
  let active := fun (j : Fin s) x => ¬(v j x ↔ b = true)
  let q : Option (Fin s) → Pred n
    | none => fun x => ¬holds (G.direct i) x
    | some j => if j ∈ (G.gate i).src then active j else fun _ => False
  have child (j) : Layered m 1 (d+1) (q j) := by
    cases j with
    | none => exact group_layer hm' _
    | some j =>
      by_cases h : j ∈ (G.gate i).src
      · have hj : G.rank j < d+2 := by have := G.earlier i j h; omega
        simp only [q,if_pos h]
        apply layered (s := s) _ hm
        cases e : b
        · exact ⟨G,v,j,hv,hj,by simp [active,e]⟩
        · exact ⟨G.dual,fun l x => ¬v l x,j,G.negate hv,hj,by simp [active,e]⟩
      · simpa [q,h] using const_layer (n := n) (d := d+1) hm' false
  let a : Option (Option (Fin s)) → ℝ
    | none => polarity b
    | some j => if j ∈ S then -2*polarity b else 0
  let g : Option (Option (Fin s)) → Pred n
    | none => fun _ => True
    | some j => q j
  refine ⟨⟨_,a,g,?_,?_,?_⟩⟩
  · rintro (_|j)
    · simpa [g] using const_layer (n := n) (d := d+1) hm' true
    · exact child j
  · rw [budget,Fintype.sum_option]
    have h₀ : |a none| = 1 := by cases e : b <;> norm_num [a,polarity,e]
    have le (j) : |a (some j)| ≤ 2 := by
      cases e : b <;> by_cases h : j ∈ S <;> norm_num [a,polarity,e,h]
    rw [h₀]
    have k := sum_le_card_nsmul univ (fun j => |a (some j)|) 2 (fun j _ => le j)
    simp only [card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one] at k
    linarith
  · intro x
    have e : v i x ↔ ((∀ j ∈ S, ¬q j x) ↔ b = true) := by
      rw [hv i x]
      simp only [S,forall_mem_insert,forall_mem_image,q,not_not,active]
      apply iff_congr _ Iff.rfl
      refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
      simp [hj,b]
    rw [linear,Fintype.sum_option]
    simpa only [signed,bit,a,g,event_true,mul_one] using count_margin b S (fun j => q j x)
      (v i x) e

end Circuit
end DNF

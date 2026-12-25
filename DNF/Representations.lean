import DNF.Many

/-! Add, restrict, and concatenate weighted representations, using one
random mask for an entire linear combination. -/
noncomputable section
open Finset
namespace DNF
open Restriction
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]

def linear (a : I → ℝ) (f : I → X → ℝ) (x : X) := ∑ i, a i * f i x
def budget (a : I → ℝ) := ∑ i, |a i|

omit [Fintype X] [Nonempty X] in
theorem linear_bound (a : I → ℝ) (f : I → X → ℝ) {H : ℝ}
    (h : ∀ i x, |f i x| ≤ H) (x : X) : |linear a f x| ≤ budget a * H := by
  rw [budget,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i x) (abs_nonneg _)

namespace Rep
variable {Q R : (X → ℝ) → Prop} {f : X → ℝ}

omit [Fintype X] [Nonempty X] in
def combine (a : I → ℝ) (g : I → X → ℝ) (err : X → ℝ)
    (eq : ∀ x, f x = linear a g x + err x) (r : ∀ i, Rep Q (g i)) : Rep Q f :=
  let J := Σ i, Fin (r i).n
  let e := (Fintype.equivFin J).symm
  ⟨_,fun j => a (e j).1 * (r (e j).1).c (e j).2,
    fun j => (r (e j).1).test (e j).2,
    fun j => (r (e j).1).allowed (e j).2,
    fun x => linear a (fun i => (r i).err) x + err x,by
      intro x
      rw [eq,← add_assoc, e.sum_comp (fun j : J => a j.1 * (r j.1).c j.2 *
        (r j.1).test j.2 x),Fintype.sum_sigma]
      unfold linear
      rw [← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by rw [(r i).decomp,mul_add,mul_sum]
                                        simp only [mul_assoc]⟩

variable (a : I → ℝ) (g : I → X → ℝ) (e : X → ℝ)
    (eq : ∀ x, f x = linear a g x + e x) (r : ∀ i, Rep Q (g i))

omit [Fintype X] [Nonempty X] in
theorem weight_combine : (combine a g e eq r).weight = ∑ i, |a i| * (r i).weight := by
  let J := Σ i, Fin (r i).n
  let u := (Fintype.equivFin J).symm
  have h := u.sum_comp (fun j : J => |a j.1 * (r j.1).c j.2|)
  rw [Fintype.sum_sigma] at h
  exact h.trans (by simp only [abs_mul,weight,mul_sum])

theorem error_combine : l1 (combine a g e eq r).err ≤
    (∑ i, |a i| * l1 (r i).err) + l1 e := by
  simp only [l1,← Law.scale,← Law.sum,← Law.add]
  apply Law.mono
  intro x
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)

end Rep

variable {n : ℕ} {Q R : (Word n → ℝ) → Prop} {M ξ A E : ℝ}

def Approx (p : Rate) (Q : (Word n → ℝ) → Prop) (f : Word n → ℝ) (M ξ : ℝ) :=
  ∃ r : ∀ s, Rep Q (f ∘ complete s),
    (p.coin n).avg (fun s => (r s).weight) ≤ M ∧
    (p.coin n).avg (fun s => l1 (r s).err) ≤ ξ

def OnLines (p : Rate) (Q : (Word n → ℝ) → Prop) (f : Word n → ℝ) (M ξ : ℝ) :=
  ∃ μ : ∀ s, Law (Rep Q (f ∘ complete s)),
    (p.coin n).avg (fun s => (μ s).avg Rep.weight) ≤ M ∧
    (p.coin n).avg (fun s => (μ s).avg fun r => l1 r.err) ≤ ξ

variable {p : Rate} {f : Word n → ℝ}

theorem Approx.lines (h : Approx p Q f M ξ) : OnLines p Q f M ξ := by
  obtain ⟨r,hw,he⟩ := h
  exact ⟨fun s => Law.point (r s),hw,he⟩

theorem approx_sum (a : I → ℝ) (g : I → Word n → ℝ) (e : Word n → ℝ)
    (eq : ∀ x, f x = linear a g x + e x) (h : ∀ i, Approx p Q (g i) A E) :
    Approx p Q f (budget a * A) (budget a * E + l1 e) := by
  unfold Approx at h
  choose r hw he using h
  let R := fun s => Rep.combine a (fun i => g i ∘ complete s) (e ∘ complete s)
    (f := f ∘ complete s) (fun x => eq _) (fun i => r i s)
  refine ⟨R,?_,?_⟩
  · simp only [R,Rep.weight_combine,Law.sum,Law.scale,budget,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  · refine ((p.coin n).mono (fun s => Rep.error_combine a
      (fun i => g i ∘ complete s) (e ∘ complete s) (f := f ∘ complete s)
      (fun x => eq _) (fun i => r i s))).trans ?_
    rw [Law.add,p.l1_fill,Law.sum,budget,sum_mul]
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro i _
    rw [Law.scale]; exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem approx_linear (a : I → ℝ) (g : I → Word n → ℝ)
    (h : ∀ i, Approx p Q (g i) A 0) : Approx p Q (linear a g) (budget a * A) 0 := by
  simpa [l1,Law.const] using approx_sum (f := linear a g) a g 0 (by simp) h

theorem Rep.refine_on {Q R : (Word n → ℝ) → Prop} (r : Rep Q f)
    (h : ∀ g, Q g → Approx p R g A E) :
    Approx p R f (r.weight * A) (r.weight * E + l1 r.err) :=
  approx_sum r.c r.test r.err r.decomp (fun i => h _ (r.allowed i))

end DNF

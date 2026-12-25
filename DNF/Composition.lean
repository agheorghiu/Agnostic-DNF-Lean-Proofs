import DNF.Switching

/-! Independent successive restrictions and averaging over completions.
Unused bits remain in the domain, so every restriction acts on one cube. -/
noncomputable section
open Finset
namespace DNF

theorem product_map_two {I X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [Fintype Y] [Fintype Z] (u : I → X → ℝ) (v : I → Y → ℝ)
    (T : I → X → Y → Z) (g : (I → Z) → ℝ) :
    (∑ x : I → X, (∏ i, u i (x i)) *
      ∑ y : I → Y, (∏ i, v i (y i)) * g (fun i => T i (x i) (y i))) =
    ∑ z : I → Z, (∏ i, ∑ a, ∑ b, u i a * v i b * event (T i a b = z i)) * g z := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Y)
  have h := product_map (fun i (p : X × Y) => u i p.1 * v i p.2)
    (fun i p => T i p.1 p.2) g
  rw [← e.symm.sum_comp] at h
  simpa only [Fintype.sum_prod_type,e,Equiv.arrowProdEquivProdArrow_symm_apply,
    prod_mul_distrib,mul_sum,mul_assoc] using h

theorem uniform_density {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    (g : (I → X) → ℝ) :
    (uniform (I → X)).avg g =
      ∑ x, (∏ _i : I, (1:ℝ)/Fintype.card X)*g x := by
  simp only [uniform,Fintype.card_fun,prod_const,card_univ,← mul_sum,div_eq_mul_inv,
    one_mul,inv_pow,Nat.cast_pow]
  exact mul_comm _ _

namespace Switch
open Restriction
variable {n : ℕ}

theorem complete_overlay (r s : Mask n) (x : Word n) :
    complete (overlay r s) x = complete r (complete s x) := by
  funext i
  cases h : r i <;> simp [complete,overlay,h]

theorem complete_put {r : Mask n} {i : Fin n} (h : r i = none) (x : Word n) :
    complete (put r i (x i)) x = complete r x := by
  funext j
  by_cases e : j = i
  · simp [complete,e,h]
  · simp [complete,put_other _ _ e]

end Switch

structure Rate where
  val : ℝ
  lo : 0 ≤ val
  hi : val ≤ 1

namespace Rate
open Restriction Switch
variable {n : ℕ}
def coin (p : Rate) (n : ℕ) := random n p.lo p.hi
def all : Rate := ⟨1,zero_le_one,le_rfl⟩
def times (p q : Rate) : Rate :=
  ⟨p.val*q.val,mul_nonneg p.lo q.lo,(mul_le_of_le_one_left q.lo p.hi).trans q.hi⟩
def power (p : Rate) (d : ℕ) : Rate :=
  ⟨p.val^d,pow_nonneg p.lo _,pow_le_one₀ p.lo p.hi⟩

theorem power_succ (p : Rate) (d : ℕ) : p.power (d+1) = p.times (p.power d) := by
  unfold power times; simp only [pow_succ']

theorem unchanged (g : Mask n → ℝ) : (all.coin n).avg g = g blank := by
  unfold coin random
  rw [density, sum_eq_single_of_mem blank (mem_univ _)]
  · simp [blank,wt,all]
  · intro r _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [prod_eq_zero (mem_univ i),zero_mul]
    cases e : r i
    · exact (hi e).elim
    · simp [wt,all]

theorem combine (p q : Rate) (g : Mask n → ℝ) :
    ((p.times q).coin n).avg g =
      (p.coin n).avg (fun r => (q.coin n).avg (fun s => g (overlay r s))) := by
  have site (z : Option Bool) :
      (∑ a, ∑ b, wt (1-p.val) a * wt (1-q.val) b * event (a.or b = z)) =
        wt (1-(p.times q).val) z := by
    cases z with
    | none => simp [wt,times,event]
    | some b => cases b <;> simp [wt,times,event] <;> ring
  unfold coin random
  simp only [density,overlay]
  refine Eq.trans ?_ (product_map_two (fun _ => wt (1-p.val)) (fun _ => wt (1-q.val))
    (fun _ => Option.or) g).symm
  simp_rw [site]

theorem uniform_fill (p : Rate) (g : Word n → ℝ) :
    (p.coin n).avg (fun r => (uniform _).avg (fun x => g (complete r x))) =
      (uniform _).avg g := by
  have site (z : Bool) :
      (∑ a, ∑ b : Bool, wt (1-p.val) a * (1/(Fintype.card Bool:ℝ)) *
        event (a.getD b = z)) = (1:ℝ)/Fintype.card Bool := by
    cases z <;> simp [wt,event] <;> ring
  unfold coin random
  simp only [density,uniform_density,complete]
  refine (product_map_two (fun _ => wt (1-p.val)) (fun _ (_ : Bool) => (1:ℝ)/Fintype.card Bool)
    (fun _ => Option.getD) g).trans ?_
  simp_rw [site]

theorem l1_fill (p : Rate) (g : Word n → ℝ) :
    (p.coin n).avg (fun r => l1 (g ∘ complete r)) = l1 g :=
  p.uniform_fill (fun x => |g x|)

/-- Resampling a single coordinate of a product restriction preserves its law. -/
theorem refresh (p : Rate) (i : Fin n) (g : Mask n → ℝ) :
    (p.coin n).avg g = (p.coin n).avg (fun r => ∑ b, wt (1-p.val) b *
      g (Function.update r i b)) := by
  let w := wt (1-p.val)
  unfold coin random
  rw [density, density]
  have e (r : Mask n) (b : Option Bool) :
      (∏ j, w (r j)) * (w b * g (Function.update r i b)) =
      ((∏ j, w ((Function.update r i b) j)) * g (Function.update r i b)) * w (r i) := by
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
      (fun j => w ((Function.update r i b) j)) (mem_univ i)]
    have h : (∏ j ∈ univ.erase i, w (Function.update r i b j)) =
        ∏ j ∈ univ.erase i, w (r j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h,Function.update_self]
    ring
  let swap := fun z : Mask n × Option Bool => (Function.update z.1 i z.2, z.1 i)
  have inv : Function.Involutive swap := by rintro ⟨r,b⟩; simp [swap]
  let F := fun z : Mask n × Option Bool => ((∏ j, w (z.1 j))*g z.1)*w z.2
  have H := Equiv.sum_comp (inv.toPerm swap) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type F] at H
  have he (z) : (inv.toPerm swap) z = swap z := rfl
  simp only [he,swap,F,← e] at H
  simp only [mul_sum]
  refine Eq.trans ?_ H.symm
  simp only [← mul_sum,w,wt_sum,mul_one]

end Rate
end DNF

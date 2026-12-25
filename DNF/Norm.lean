import DNF.Many
import DNF.Matching

/-! The weighted Fourier norm. Multiplying by a literal costs at most
5/2; conditioning on the last random mask improves this to (1+4q)/2. -/
noncomputable section
open Finset
namespace DNF.Spectrum
open Restriction Switch Walsh Bucket Circuit
variable {n : ℕ}

def weight (s : Word n) := (4:ℝ)^(support s).card
def norm (f : Word n → ℝ) := ∑ s, weight s * |(cube n).hat f s|
def size (f : Pred n) := norm (Circuit.bit f)

theorem nonneg (f : Word n → ℝ) : 0 ≤ norm f :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold weight; positivity) (abs_nonneg _)

theorem const (a : ℝ) : norm (fun _ : Word n => a) = |a| := by
  have k (s) : (cube n).hat (fun _ => a) s =
      a * (if (cube n).dc = s then 1 else 0) := by
    rw [← Walsh.hat_one]
    simp [hat,corr,Law.scale]
  unfold norm
  rw [sum_eq_single_of_mem (cube n).dc (mem_univ _)]
  · rw [k]; simp [weight,support,cube,Walsh.power,Walsh.bit]
  · intro s _ ne; rw [k,if_neg (Ne.symm ne)]; simp

theorem add (f g : Word n → ℝ) : norm (fun x => f x + g x) ≤ norm f + norm g := by
  rw [norm,norm,norm,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  simp only [hat,corr,add_mul,Law.add,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by unfold weight; positivity)

def toggle (i : Fin n) (s : Word n) : Word n := fun j => if j = i then !(s j) else s j

theorem toggle_twice (i : Fin n) : Function.Involutive (toggle i) := by
  intro s; funext j; by_cases e : j = i <;> simp [toggle,e]

theorem toggle_weight (i : Fin n) (s : Word n) : weight (toggle i s) ≤ 4*weight s := by
  have h : support (toggle i s) ⊆ insert i (support s) := by
    intro j hj
    by_cases e : j = i
    · simp [e]
    · exact mem_insert_of_mem (by simpa [support,toggle,e] using hj)
  rw [weight,weight,← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card h).trans (card_insert_le _ _))

theorem toggle_char (i : Fin n) (s x : Word n) :
    χ (toggle i s) x = χ s x * Walsh.bit.χ true (x i) := by
  change (∏ j, Walsh.bit.χ (toggle i s j) (x j)) =
    (∏ j, Walsh.bit.χ (s j) (x j)) * _
  rw [← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul univ (fun j => Walsh.bit.χ (s j) (x j)) (mem_univ i),mul_assoc]
  congr 1
  · exact prod_congr rfl fun j h => by simp [toggle,(mem_erase.mp h).1]
  · cases e : s i <;> cases h : x i <;> norm_num [toggle,Walsh.bit,e,h]

theorem literal_hat (f : Word n → ℝ) (i : Fin n) (b : Bool) (s : Word n) :
    |(cube n).hat (fun x => event (x i = b)*f x) s| ≤
      (|(cube n).hat f s| + |(cube n).hat f (toggle i s)|)/2 := by
  let a := Walsh.bit.χ true b
  have he (x) : event (x i = b)*f x*χ s x =
      (f x*χ s x + a*(f x*χ (toggle i s) x))/2 := by
    rw [toggle_char]
    cases b <;> cases hx : x i <;> norm_num [a,Walsh.bit,hx]
  have ha : |a| = 1 := Walsh.bit.unit _ _
  change |(uniform _).avg (fun x => event (x i = b)*f x*χ s x)| ≤ _
  simp_rw [he,Law.div,Law.add,Law.scale]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,ha,one_mul]; rfl)

theorem literal_cost (f : Word n → ℝ) (i : Fin n) (b : Bool) :
    norm (fun x => event (x i = b)*f x) ≤ 5/2 * norm f := by
  let g := fun s => weight s * |(cube n).hat f s|
  have h : ∑ s, g (toggle i s) = norm f := Equiv.sum_comp ((toggle_twice i).toPerm _) g
  calc
    _ ≤ ∑ s, (1/2*g s + 2*g (toggle i s)) := by
      apply sum_le_sum
      intro s _
      have k := mul_le_mul_of_nonneg_right (toggle_weight i (toggle i s))
        (abs_nonneg ((cube n).hat f (toggle i s)))
      rw [toggle_twice i s] at k
      unfold g
      linarith [mul_le_mul_of_nonneg_left (literal_hat f i b s)
        (by unfold weight; positivity : 0 ≤ weight s)]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,h]
      change 1/2*norm f + 2*norm f = _
      ring

theorem literal_expected (p : Rate) (i : Fin n) (b : Bool) (g : Mask n → Word n → ℝ)
    (indep : ∀ s a, g (Function.update s i a) = g s) :
    (p.coin n).avg (fun s => norm fun x => literal s i b x * g s x) ≤
      (1+4*p.val)/2 * (p.coin n).avg (fun s => norm (g s)) := by
  rw [p.refresh i,← Law.scale]
  apply Law.mono
  intro s
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [indep,literal,complete,Function.update_self,Option.getD_some,Option.getD_none,
    wt,sub_sub_cancel]
  have h := mul_le_mul_of_nonneg_left (literal_cost (g s) i b) p.lo
  cases b <;> simp only [event_true,event_false (by decide : false ≠ true),
    event_false (by decide : true ≠ false),
    one_mul,zero_mul,const,abs_zero,mul_zero] <;> linarith

theorem future_indep (r : Mask n) (i : Fin n) (b : Bool) (f : Pred n) (s : Mask n)
    (a : Option Bool) :
    Circuit.bit (f ∘ complete (put r i b) ∘ complete (Function.update s i a)) =
      Circuit.bit (f ∘ complete (put r i b) ∘ complete s) := by
  have e (x) : complete (put r i b) (complete (Function.update s i a) x) =
      complete (put r i b) (complete s x) := by
    funext j
    by_cases hj : j = i <;> simp [complete,hj]
  funext x; simp [Circuit.bit,e]

theorem branch (p : Rate) : Branch (after (size (n := n)) p) (1+4*p.val) := by
  intro f r i hi
  let g := fun b s => Circuit.bit (f ∘ complete (put r i b) ∘ complete s)
  have h (b) := literal_expected p i b (g b) (future_indep r i b f)
  rw [mul_add]
  refine le_trans ?_ (add_le_add (h true) (h false))
  rw [← Law.add]
  apply Law.mono
  intro s
  have e : Circuit.bit ((f ∘ complete r) ∘ complete s) =
      fun x => literal s i true x * g true s x + literal s i false x * g false s x :=
    funext (split_value f hi s)
  rw [size,e]
  exact add _ _

end DNF.Spectrum

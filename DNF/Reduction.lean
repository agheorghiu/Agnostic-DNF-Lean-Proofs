import DNF.Condition
import DNF.ReverseCount

/-! The representation on the final random line. Each narrow CNF is
replaced by its disjoint subfamily of short tests. -/
noncomputable section
open Finset
namespace DNF.Reduction
open Restriction Description
variable {n D u w : ℕ} {p q : Rate} {M ξ : ℝ} {f : Word n → ℝ}

def dictionary (O : Order n D) (k : ℕ) (g : Word n → ℝ) :=
  ∃ F, Test O k F ∧ g = fun x => event (F x)

theorem describe (O : Order n D) (hd : 1 ≤ D) (hu : 16*D ≤ u) (hf : Narrow D f) :
    ∃ r : Rep (dictionary O (lengthBound D u)) f, r.weight ≤ 2^u ∧ l1 r.err ≤ 1/2^u := by
  obtain ⟨C,hw,rfl⟩ := hf
  obtain ⟨m,Q,hm,hq,_,he,hl⟩ := disjoint_descriptions O hd hu C (fun T ht => (hw T ht).le)
  let e := fun x => cnf C x - ∑ i, event (Q i x)
  refine ⟨⟨m,fun _ => 1,fun i x => event (Q i x),fun i => ⟨Q i,hq i,rfl⟩,
    e,fun x => by simp [e]⟩,?_,?_⟩
  · change (∑ _i : Fin m, |(1:ℝ)|) ≤ _
    simp only [abs_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast hm
  · change l1 e ≤ _
    have pos (x) : 0 ≤ e x := sub_nonneg.mpr (he x)
    simpa only [l1,abs_of_nonneg (pos _)] using
      (show (uniform _).avg (fun x => e x) ≤ 1/2^u from hl)

/- Both disjoint descriptions and explicit sparse CNFs can be used at
this point. Only the coefficient and error bounds enter the composition. -/
def Substitution (D u : ℕ) (Q : (Word n → ℝ) → Prop) :=
  ∀ g, Narrow D g → ∃ r : Rep Q g, r.weight ≤ 2^u ∧ l1 r.err ≤ 1/2^u

variable {Q : (Word n → ℝ) → Prop}

theorem compress (hd : 1 ≤ D) (sub : Substitution D u Q)
    (L : List (Reverse.Atom n D)) (e : Reverse.value L = f) :
    ∃ r : Rep Q f,
      r.weight ≤ L.length * (2:ℝ)^u ∧ l1 r.err ≤ L.length * ((1:ℝ)/2^u) := by
  have ex : ∃ r : Rep (Narrow D) f, r.weight = (L.length:ℝ) ∧ r.err = 0 := by
    cases D with
    | zero => omega
    | succ d => exact Circuit.exact_rep L e
  obtain ⟨r,hw,he⟩ := ex
  choose s sw se using fun i => sub _ (r.allowed i)
  refine ⟨Rep.combine r.c r.test r.err (f := f) r.decomp s,?_,?_⟩
  · rw [Rep.weight_combine,← hw,Rep.weight,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sw i) (abs_nonneg _)
  · refine (Rep.error_combine r.c r.test r.err (f := f) r.decomp s).trans ?_
    rw [he,show l1 (0 : Word n → ℝ) = 0 by simp [l1,Law.const],add_zero,
      ← hw,Rep.weight,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (se i) (abs_nonneg _)

theorem final_step (hd : 2 ≤ D) (sub : Substitution D u Q)
    (hw : D ≤ w) (hq : 0 < q.val) (limit : 64*q.val*w ≤ D) (hf : Narrow (w+1) f) :
    Approx q Q f (2*2^u) (2*(1/2^u)) := by
  obtain ⟨C,hC,rfl⟩ := hf
  have hq' : q.val ≤ 1/2 := by
    have wd : (D:ℝ) ≤ w := by exact_mod_cast hw
    by_contra! big
    nlinarith [mul_lt_mul_of_pos_right big (show (0:ℝ) < w by
      exact_mod_cast (show 0 < w by omega))]
  obtain ⟨hv,_,_,hn⟩ := Reverse.reverse_expansion (w := w) hd C hq hq'
    (fun T ht => Nat.le_of_lt_succ (hC T ht))
  have mass : (q.coin n).avg (fun r => ((Reverse.expand hd C r).length:ℝ)) ≤ 2 :=
    hn limit
  choose r h1 h2 using fun s => compress (f := cnf C ∘ complete s) (by omega) sub
    (Reverse.expand hd C s) (funext (hv s))
  refine ⟨r,((q.coin n).mono h1).trans ?_,((q.coin n).mono h2).trans ?_⟩ <;>
    rw [Law.mul] <;> exact mul_le_mul_of_nonneg_right mass (by positivity)

theorem on_lines (hd : 2 ≤ D) (sub : Substitution D u Q)
    (hw : D ≤ w) (hq : 0 < q.val) (limit : 64*q.val*w ≤ D)
    (h : OnLines p (Narrow (w+1)) f M ξ) :
    OnLines (p.times q) Q f (2*M*2^u) (ξ+2*M/2^u) := by
  convert h.compose (fun _ hf => final_step hd sub hw hq limit hf)
    (by positivity) (by positivity) using 1 <;> ring

def tolerance (u : ℕ) := (1:ℝ)/2^(3*u)
def rho (b u : ℕ) (M ξ H : ℝ) :=
  b*(2*M/2^(2*u)+4*M/2^u+2*ξ+(2*H+3)*tolerance u)

theorem grid_error {b : ℕ} (u : ℕ) (M ξ H : ℝ) :
    b*(tolerance u*(2*M*2^u)+2*(ξ+2*M/2^u)+2*H*tolerance u) ≤ rho b u M ξ H := by
  have e : tolerance u * (2*M*2^u) = 2*M/2^(2*u) := by
    unfold tolerance
    rw [show 3*u=2*u+u by omega,pow_add]
    field_simp; ring
  unfold rho
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : 0 ≤ tolerance u := by unfold tolerance; positivity
  simp only [div_eq_mul_inv]
  linarith

theorem potential_error {b : ℕ} (u : ℕ) {H : ℝ} (hm : 0 ≤ M) (hx : 0 ≤ ξ)
    (hh : 0 ≤ H) : 3*(b:ℝ)*tolerance u ≤ rho b u M ξ H := by
  unfold rho tolerance
  rw [mul_comm (3:ℝ) b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_left (by positivity))

theorem agnostic_error (b : ℕ) (hu : 2 ≤ u) (hx : ξ ≤ 1/2^u) :
    rho b u 3 ξ 1 ≤ 16*b/2^u := by
  have h : (4:ℝ) ≤ 2^u := (by norm_num : (4:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) hu)
  unfold rho tolerance
  rw [mul_comm 2 u,mul_comm 3 u,pow_mul,pow_mul,mul_comm (16:ℝ) b,mul_div_assoc (b:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hx (by norm_num))) le_rfl) ?_
  set x := (2:ℝ)^u
  have hx' : 0 < x := by linarith
  simp only [div_eq_mul_inv,← inv_pow]
  have h0 : 0 ≤ x⁻¹ := by positivity
  have h1 : x⁻¹ ≤ 1/4 := by rw [← one_div,div_le_div_iff₀ hx' (by norm_num)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x⁻¹)]

theorem realizable_error (b : ℕ) (hu : 1 ≤ u) {H : ℝ} (hh : 1 ≤ H) (hm : H ≤ M) :
    rho b u M 0 H ≤ 8*b*M/2^u := by
  have h : (2:ℝ) ≤ 2^u := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu
  unfold rho tolerance
  rw [mul_comm 2 u,mul_comm 3 u,pow_mul,pow_mul,mul_comm (8:ℝ) b,mul_assoc (b:ℝ),mul_div_assoc (b:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  set x := (2:ℝ)^u
  have hx' : 0 < x := by linarith
  simp only [div_eq_mul_inv,← inv_pow]
  have h0 : 0 ≤ x⁻¹ := by positivity
  have h1 : x⁻¹ ≤ 1/2 := by rw [← one_div,div_le_div_iff₀ hx' (by norm_num)]; linarith
  have k : 2*(x⁻¹)^2 + 5*(x⁻¹)^3 ≤ 4*x⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x⁻¹)]
  linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ M by linarith),
    mul_le_mul_of_nonneg_right (by linarith : 2*H+3 ≤ 5*M) (pow_nonneg h0 3)]

end DNF.Reduction

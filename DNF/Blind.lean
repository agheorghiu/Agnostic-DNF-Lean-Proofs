import DNF.WideTerms

/-! The test is allowed to see up to k entire terms in *each* group,
as well as the parity of any set of bits. Fix the observed terms, then
resample all the other ones. -/
noncomputable section
open Finset
namespace DNF.Obstruction
open Tribes
variable {w m t r k b : ℕ} {a : ℝ}

def blend (S : Finset (Fin m)) (y x : GroupBits m w) : GroupBits m w :=
  fun i => if i ∈ S then y i else x i
def chars (m w : ℕ) := (Walsh.cube w).power (Fin m)

def cond (j : Fin b) (a : ℝ) (z : Batch b m w) (s : GroupBits m w)
    (S : Finset (Fin m)) (y : GroupBits m w) :=
  (uniform _).avg fun x => center j a z (blend S y x) *
    (chars m w).χ s (blend S y x)

theorem external (j : Fin b) (ha : 0 ≤ a) (z : Batch b m w) (s : GroupBits m w)
    (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) (ne : s i ≠ (Walsh.cube w).dc)
    (y : GroupBits m w) : |cond j a z s S y| ≤ a := by
  let c := fun l (u : Bits w) => (Walsh.cube w).χ (s l) (if l ∈ S then y l else u)
  let d := fun l (u : Bits w) => (1-wide j a (z l) (if l ∈ S then y l else u)) * c l u
  have e : (uniform _).avg (c i) = 0 := by
    have h := (Walsh.cube w).hat_one (s i)
    simpa [Walsh.hat,corr,c,hi,Ne.symm ne] using h
  have v (l u) : |c l u| = 1 := (Walsh.cube w).unit _ _
  have bound (l) : |(uniform _).avg (d l)| ≤ 1 := by
    refine (Law.abs_avg _ _).trans (Law.le _ fun u => ?_)
    unfold d
    rw [abs_mul,v,mul_one]
    have r := wide_range j a (z l) (if l ∈ S then y l else u)
    exact abs_le.mpr ⟨by linarith [r.2.trans (event_le _)],by linarith [r.1]⟩
  have small : |(uniform _).avg (d i)| ≤ a := by
    have h (u) : d i u = c i u - wide j a (z i) u * c i u := by simp [d,hi,sub_mul]
    rw [funext h,Law.sub,e,zero_sub,abs_neg]
    refine (Law.abs_avg _ _).trans (le_trans ?_ (prob_le j ha (z i)))
    exact Law.mono _ fun x => by rw [abs_mul,v,mul_one,abs_of_nonneg (wide_range _ _ _ _).1]
  have eq : cond j a z s S y =
      (∏ l, (uniform _).avg (d l)) -
      (uniform _).avg (keep j a z) * ∏ l, (uniform _).avg (c l) := by
    rw [← uniform_pi d,← uniform_pi c,← Law.scale,← Law.sub]
    exact Law.congr _ fun x => by
      rw [center,sub_mul]
      simp only [keep,chars,Walsh.power,blend,d,c,prod_mul_distrib]
  have zero : ∏ l, (uniform _).avg (c l) = 0 := prod_eq_zero (mem_univ i) e
  rw [eq,zero,mul_zero,sub_zero,abs_prod,
    ← mul_prod_erase _ _ (mem_univ i)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one (fun _ _ => abs_nonneg _)
    (fun l _ => bound l))).trans small

theorem swap_mean {X : Type} [Fintype X] [Nonempty X] (mix : X → X → X)
    (inv : Function.Involutive (fun p : X × X => (mix p.1 p.2,mix p.2 p.1)))
    (f : X → ℝ) :
    (uniform X).avg (fun y => (uniform X).avg fun x => f (mix y x)) = (uniform X).avg f := by
  have h := uniform_equiv (inv.toPerm _) (fun z => f z.1)
  rw [uniform_prod,uniform_prod] at h
  exact h.trans (by simp [Law.const])

theorem blend_mean (S : Finset (Fin m)) (f : GroupBits m w → ℝ) :
    (uniform _).avg (fun y => (uniform _).avg fun x => f (blend S y x)) = (uniform _).avg f := by
  apply swap_mean
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [blend,hi]

theorem variation (j : Fin b) (ha : 0 ≤ a) (z : Batch b m w) (S : Finset (Fin m)) :
    (uniform _).avg (fun y => (uniform _).avg fun x =>
      |keep j a z (blend S y x)-keep j a z x|) ≤ 2*S.card*a := by
  let bad := fun x : GroupBits m w => ∑ i ∈ S, wide j a (z i) (x i)
  have bn (x) : 0 ≤ bad x := sum_nonneg fun _ _ => (wide_range _ _ _ _).1
  have bl (x) (i) (hi : i ∈ S) : wide j a (z i) (x i) ≤ bad x :=
    single_le_sum (fun _ _ => (wide_range _ _ _ _).1) hi
  have eq (x) (i) (hi : i ∈ S) (hx : bad x < 1) : wide j a (z i) (x i) = 0 := by
    have h := (bl x i hi).trans_lt hx
    unfold wide success event at h ⊢
    split_ifs at h ⊢ <;> first | rfl | linarith
  have point (x y) : |keep j a z (blend S y x)-keep j a z x| ≤ bad (blend S y x)+bad x := by
    by_cases h : bad (blend S y x)+bad x < 1
    · have e : keep j a z (blend S y x) = keep j a z x := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · rw [eq _ i hi (by linarith [bn x] : bad (blend S y x) < 1),
            eq x i hi (by linarith [bn (blend S y x)])]
        · simp [blend,hi]
      rw [e,sub_self,abs_zero]; exact add_nonneg (bn _) (bn _)
    · have b := keep_range j a z (blend S y x)
      have c := keep_range j a z x
      rw [abs_le]; constructor <;> linarith
  have avg : (uniform _).avg bad ≤ S.card*a := by
    unfold bad
    rw [Law.sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S
      (fun i => (uniform (GroupBits m w)).avg fun x => wide j a (z i) (x i)) a
      (fun i _ => (uniform_coord i (wide j a (z i))).le.trans (prob_le _ ha _))
  refine (Law.mono _ fun y => Law.mono _ fun x => point x y).trans ?_
  simp only [Law.add,Law.const,blend_mean]
  linarith

theorem local_bound (j : Fin b) (ha : 0 ≤ a) (z : Batch b m w) (s : GroupBits m w)
    (S : Finset (Fin m)) (hs : S.card ≤ k) :
    (uniform _).avg (fun y => |cond j a z s S y|) ≤ (1+2*k)*a := by
  by_cases h : ∃ i ∉ S, s i ≠ (Walsh.cube w).dc
  · obtain ⟨i,hi,ne⟩ := h
    exact (Law.le _ (external j ha z s S i hi ne)).trans
      (le_mul_of_one_le_left ha (by simp))
  push_neg at h
  have e (x y) : (chars m w).χ s (blend S y x) = (chars m w).χ s y := by
    simp only [chars,Walsh.power]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [blend,hi]
    · simp [h i hi,Walsh.one]
  have point (y) : |cond j a z s S y| ≤ (uniform _).avg fun x =>
      |keep j a z (blend S y x)-keep j a z x| := by
    have eq : cond j a z s S y = (uniform _).avg
        (fun x => keep j a z (blend S y x)-keep j a z x) * (chars m w).χ s y := by
      simp only [cond,e,center,Law.mul,Law.sub,Law.const]
    rw [eq,abs_mul,Walsh.unit,mul_one]
    exact Law.abs_avg _ _
  refine (Law.mono _ point).trans ((variation j ha z S).trans ?_)
  have h : (S.card:ℝ) ≤ k := by exact_mod_cast hs
  exact mul_le_mul_of_nonneg_right (by linarith) ha

abbrev Domain (t m w : ℕ) := Fin t → GroupBits m w
abbrev Seen (t m : ℕ) := Fin t → Finset (Fin m)
def mix (S : Seen t m) (y x : Domain t m w) : Domain t m w :=
  fun l => blend (S l) (y l) (x l)
def allowed (k : ℕ) (f : Input t m w r → ℝ) :=
  ∃ (S : Seen t m) (s : Domain t m w) (q : Input t m w r → ℝ), Bounded q ∧
    (∀ i, (S i).card ≤ k) ∧ (∀ x y u, q (mix S y x,u) = q (y,u)) ∧
    ∀ x, f x = q x * ∏ i, (chars m w).χ (s i) (x.1 i)

def witness (j : Fin b) (a : ℝ) (z : Toss b t m w) (x : Input t m w r) :=
  ∏ i, center j a (z i) (x.1 i)

theorem witness_bound (j : Fin b) (a : ℝ) (z : Toss b t m w) :
    Bounded (witness (r := r) j a z) := by
  intro x
  rw [witness,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => center_bound _ _ _ _

theorem blind (j : Fin b) (ha : 0 ≤ a) (z : Toss b t m w) {f : Input t m w r → ℝ}
    (hf : allowed k f) : |corr f (witness j a z)| ≤ ((1+2*k)*a)^t := by
  obtain ⟨S,s,q,hq,hk,h,e⟩ := hf
  have inv : Function.Involutive (fun p : Domain t m w × Domain t m w =>
      (mix S p.1 p.2,mix S p.2 p.1)) := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext l i <;> by_cases hi : i ∈ S l <;> simp [mix,blend,hi]
  have fixed (u : Bits r) : |(uniform _).avg (fun x =>
      f (x,u)*witness j a z (x,u))| ≤ ((1+2*k)*a)^t := by
    rw [← swap_mean (mix S) inv]
    let d := fun i => cond j a (z i) (s i) (S i)
    have eq (y : Domain t m w) : (uniform _).avg (fun x =>
        f (mix S y x,u)*witness j a z (mix S y x,u)) =
        q (y,u)*∏ i, d i (y i) := by
      unfold d cond
      rw [← uniform_pi (fun i (x : GroupBits m w) => center j a (z i) (blend (S i) (y i) x) *
        (chars m w).χ (s i) (blend (S i) (y i) x)),← Law.scale]
      apply Law.congr
      intro x
      rw [e,h,witness,prod_mul_distrib]
      simp only [mix]; ring
    refine (Law.abs_avg _ _).trans ?_
    simp_rw [eq,abs_mul,abs_prod]
    refine (Law.mono _ fun y => mul_le_of_le_one_left
      (prod_nonneg fun _ _ => abs_nonneg _) (hq (y,u))).trans ?_
    rw [uniform_pi (fun i y => |d i y|)]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := univ) (f := fun i => (uniform _).avg (fun y => |d i y|))
        (g := fun _ => (1+2*k)*a) (fun _ _ => Law.ge _ fun _ => abs_nonneg _)
        (fun i _ => local_bound j ha _ _ _ (hk i))
  rw [corr,uniform_prod,uniform_comm]
  exact (Law.abs_avg _ _).trans (Law.le _ fixed)

end DNF.Obstruction

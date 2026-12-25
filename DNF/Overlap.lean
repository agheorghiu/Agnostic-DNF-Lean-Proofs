import DNF.Packing

/-! The local charges control both ordinary incidence and exponentially
weighted intersection counts. -/
noncomputable section
open Finset Real
namespace DNF.Sparse
open Restriction
variable {n D : ℕ} {F : Family n} {H T : Clause n}

def vars (T : Clause n) := T.image Prod.fst
def shadow (T : Clause n) : Clause n := vars T ×ˢ (univ : Finset Bool)
def near (T : Clause n) (F : Family n) :=
  F.filter fun H => ¬Disjoint H (shadow T)
def far (T : Clause n) (F : Family n) :=
  F.filter fun H => Disjoint H (shadow T)

theorem in_shadow (a : Lit n) : a ∈ shadow T ↔ a.1 ∈ vars T := by simp [shadow]
theorem subset_shadow (T : Clause n) : T ⊆ shadow T :=
  fun a ha => (in_shadow a).mpr (mem_image_of_mem _ ha)
theorem shadow_le (T : Clause n) : (shadow T).card ≤ 2*T.card := by
  rw [shadow,card_product,card_univ,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left _ card_image_le

theorem geom {k : ℕ} (hd : 1 ≤ D) (hk : k ≤ 4*D) :
    base D * ((1+1/base D)^k-1) ≤ (4/3:ℝ)*k := by
  have p := pos hd
  have h : (k:ℝ) ≤ 4*D := by exact_mod_cast hk
  have q : (k:ℝ)/base D ≤ 1/4 := (div_le_iff₀ p).mpr (by linarith [big hd])
  have e : (1+1/base D)^k ≤ 1/(1-k/base D) := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+1/base D ≤ exp (1/base D) by
      rw [add_comm]; exact add_one_le_exp _) k).trans ?_
    rw [← exp_nat_mul,← mul_div_assoc,mul_one]
    exact exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have a := (le_div_iff₀ (by linarith : 0 < 1-(k:ℝ)/base D)).mp e
  have e' := mul_le_mul_of_nonneg_right a p.le
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ p.ne'] at e'
  have ke : 1 ≤ (1+1/base D)^k := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  nlinarith [mul_nonneg (sub_nonneg.mpr ke) (show 0 ≤ base D - 4*k by linarith [big hd])]

def sub (T : Clause n) := T.powerset.erase ∅

theorem sum_sub (hd : 1 ≤ D) (ht : T.card ≤ 4*D) :
    ∑ H ∈ sub T, z D H.card ≤ 4/3*T.card := by
  have he := prod_one_add (f := fun _ : Lit n => (1:ℝ)/base D) T
  simp only [prod_const] at he
  rw [sub,sum_erase_eq_sub (by simp)]
  simp only [z,← mul_sum,← he,card_empty,pow_zero,mul_one,← mul_sub_one]
  exact geom hd ht

theorem cap_sum (h : Good D F) (hd : 1 ≤ D) (ht : T.card ≤ 4*D) :
    ∑ H ∈ sub T, mass D (star F H) ≤ 2*T.card := by
  have le := sum_le_sum (s := sub T) fun H hh =>
    star_bound (H := H) h hd (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hh).1))
  rw [← mul_sum] at le
  exact le.trans (by linarith [sum_sub hd ht,Nat.cast_nonneg (α := ℝ) T.card])

theorem incidence (h : Good D F) (hd : 1 ≤ D) (ht : T.card ≤ 2*D) :
    ∑ H ∈ near T F, z D H.card ≤ 8*D := by
  have hx : (shadow T).card ≤ 4*D := by have := shadow_le T; omega
  have e : near T F ⊆ (sub (shadow T)).biUnion (star F) := by
    intro H hh
    obtain ⟨hf,hn⟩ := mem_filter.mp hh
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨{a},mem_erase.mpr ⟨by simp,mem_powerset.mpr (singleton_subset_iff.mpr hb)⟩,
      mem_filter.mpr ⟨hf,singleton_subset_iff.mpr ha⟩⟩
  refine (mass_mono hd e).trans ((bi_mass hd _ _).trans ((cap_sum h hd hx).trans ?_))
  exact_mod_cast (show 2*(shadow T).card ≤ 8*D by omega)

theorem intersection (h : Good D F) (hd : 1 ≤ D) (ht : T.card ≤ D) :
    ∑ H ∈ near T F, z D H.card * 2^(T ∩ H).card ≤ 8*D := by
  let S := shadow T
  have hx : S.card ≤ 2*D := (shadow_le T).trans (by omega)
  have a (H : Clause n) (hh : H ∈ near T F) :
      z D H.card * 2^(T ∩ H).card ≤
        2*∑ A ∈ sub S, if A ⊆ H then z D H.card else 0 := by
    have e : (sub S).filter (fun A => A ⊆ H) = sub (S ∩ H) := by
      ext A
      simp [sub,subset_inter_iff,and_assoc]
    obtain ⟨x,h1,h2⟩ := not_disjoint_iff.mp (mem_filter.mp hh).2
    have k := card_pos.mpr (show (S ∩ H).Nonempty from ⟨x,mem_inter.mpr ⟨h2,h1⟩⟩)
    have le : 2^(T ∩ H).card ≤ 2*(sub (S ∩ H)).card := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card
        (inter_subset_inter (subset_shadow T) (Subset.refl H)))).trans ?_
      rw [sub,card_erase_of_mem (by simp),card_powerset]
      have : 2 ≤ 2^(S ∩ H).card := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) k
      change 2^(S ∩ H).card ≤ _
      omega
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,← mul_assoc,mul_comm _ (z D _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (zp hd _).le
  refine (sum_le_sum a).trans ?_
  rw [← mul_sum,sum_comm]
  have hs (A) : (∑ H ∈ near T F, if A ⊆ H then z D H.card else 0) ≤ mass D (star F A) := by
    rw [← sum_filter]
    exact mass_mono hd (filter_subset_filter _ (filter_subset _ _))
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum (fun A _ => hs A)).trans
    (cap_sum h hd (show S.card ≤ 4*D by omega))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact_mod_cast (show 2*(2*S.card) ≤ 8*D by omega)

end DNF.Sparse

import DNF.Projection

/-! Recovering enough variables. The recovered set consists of at most
`k/t` entire list entries. The proof does not require recovery of every
coordinate of the unknown test. -/
noncomputable section
open Finset
namespace DNF.Local
open Restriction Description Bucket Walsh
variable {n k t : ℕ} {T R : Names n} {f q : Word n → ℝ} {ν τ γ : ℝ}

theorem slots {α : Type} {S : Finset α} (h : S.card ≤ k) :
    ∃ e : Fin k → Option α, ∀ i, i ∈ S ↔ ∃ j, e j = some i := by
  classical
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using h : Fintype.card S ≤ Fintype.card (Fin k))
  refine ⟨fun j => (Function.partialInv u j).map Subtype.val, fun i => ⟨fun hi =>
    ⟨u ⟨i,hi⟩,by simp [Function.partialInv_left u.injective]⟩,?_⟩⟩
  rintro ⟨j,hj⟩
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hj
  exact a.property

def small (T : Names n) (t : ℕ) := T.powerset.filter (fun R => R.card ≤ t)

@[simp] theorem mem_small : R ∈ small T t ↔ R ⊆ T ∧ R.card ≤ t := by simp [small]

theorem small_count (h : T.card ≤ k) (t : ℕ) : (small T t).card ≤ (k+1)^t := by
  let decode := fun (v : Fin t → Option T) =>
    T.filter (fun i => ∃ j, (v j).map Subtype.val = some i)
  have sub : small T t ⊆ univ.image decode := by
    intro R hR
    obtain ⟨hr,hc⟩ := mem_small.mp hR
    obtain ⟨a,ha⟩ := slots hc
    let v : Fin t → Option T := fun j => (a j).pmap (fun i hi => ⟨i,hi⟩)
      (fun i hi => hr ((ha i).mpr ⟨j,hi⟩))
    have e (j) : (v j).map Subtype.val = a j := by
      unfold v; generalize_proofs p; revert p; cases a j <;> intro <;> rfl
    refine mem_image.mpr ⟨v,mem_univ _,?_⟩
    ext i
    simp only [decode,mem_filter,e,← ha]
    exact and_iff_right_of_imp (fun hi => hr hi)
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp only [card_univ,Fintype.card_fun,Fintype.card_option,Fintype.card_coe,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _

def terms (T R : Names n) :=
  univ.filter fun s : Word n => support s ⊆ T ∧ R ⊆ support s
def mass (T R : Names n) (f : Word n → ℝ) :=
  ∑ s ∈ terms T R, (cube n).hat f s ^ 2

def Covers (L : Finset (Names n)) (T : Names n) (t : ℕ) (f : Word n → ℝ) (ν : ℝ) :=
  ∀ R ∈ small T t, ν ≤ mass T R f → R ∈ L

def Pieces (L : Finset (Names n)) (k t : ℕ) (I : Names n) :=
  ∃ U ⊆ L, U.card ≤ k/t ∧ I = U.biUnion id

theorem maximal (L : Finset (Names n)) (ht : 0 < t) (h : T.card ≤ k) :
    ∃ I ⊆ T, Pieces L k t I ∧ ∀ R ∈ L, R ⊆ T → R.card = t → ¬Disjoint R I := by
  let A := L.powerset.filter fun U => U.biUnion id ⊆ T ∧ U.card*t ≤ (U.biUnion id).card
  obtain ⟨U,hu,maxU⟩ := exists_max_image A card ⟨∅,by simp [A]⟩
  obtain ⟨hl,hs,hc⟩ := (show U ⊆ L ∧ U.biUnion id ⊆ T ∧ U.card*t ≤ (U.biUnion id).card by
    simpa [A] using hu)
  refine ⟨_,hs,⟨U,hl,(Nat.le_div_iff_mul_le ht).mpr (hc.trans ((card_le_card hs).trans h)),rfl⟩,?_⟩
  intro R hr hs' he hd
  have hn : R ∉ U := by
    intro hm
    obtain ⟨i,hi⟩ := card_pos.mp (he ▸ ht : 0 < R.card)
    exact disjoint_left.mp hd hi (mem_biUnion.mpr ⟨R,hm,hi⟩)
  have hm : insert R U ∈ A := by
    simp only [A,mem_filter,mem_powerset,biUnion_insert,id_eq,card_insert_of_not_mem hn,
      card_union_of_disjoint hd,he,Nat.add_mul]
    exact ⟨insert_subset hr hl,union_subset hs' hs,by omega⟩
  have m := maxU _ hm
  rw [card_insert_of_not_mem hn] at m
  omega

def kept (I L : Names n) (A : Finset (Names n)) :=
  univ.filter fun s : Word n => support s ⊆ L ∧ remainder I s ∈ A

theorem lost {L : Finset (Names n)} {I : Names n}
    (maxI : ∀ R ∈ L, R ⊆ T → R.card = t → ¬Disjoint R I)
    (cov : Covers L T t f ν) (hn : 0 ≤ ν) :
    ∑ s ∈ ((univ.filter fun s : Word n => support s ⊆ T) \
      kept I T (small T t ∩ L)), (cube n).hat f s ^ 2 ≤ (small T t).card * ν := by
  let A := small T t \ L
  have bound (R) (hR : R ∈ A) : mass T R f ≤ ν :=
    le_of_not_ge fun h => (mem_sdiff.mp hR).2 (cov R (mem_sdiff.mp hR).1 h)
  have h := sum_le_card_nsmul A (fun R => mass T R f) ν bound
  rw [nsmul_eq_mul] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card sdiff_subset)) hn))
  unfold mass
  simp_rw [terms,sum_filter]
  rw [sum_comm]
  let B := (univ.filter fun s : Word n => support s ⊆ T) \ kept I T (small T t ∩ L)
  have e : B = univ.filter (· ∈ B) := by ext; simp
  change (∑ s ∈ B, (cube n).hat f s ^ 2) ≤ _
  rw [e,sum_filter]
  apply sum_le_sum
  intro s _
  split
  · rename_i hs
    have st := (mem_filter.mp (mem_sdiff.mp hs).1).2
    have sub : remainder I s ⊆ support s := sdiff_subset
    have ex : ∃ R ∈ A, R ⊆ support s := by
      by_cases large : t ≤ (remainder I s).card
      · obtain ⟨R,hr,hc⟩ := exists_subset_card_eq large
        refine ⟨R,mem_sdiff.mpr ⟨mem_small.mpr ⟨(hr.trans sub).trans st,hc.le⟩,
          fun hl => maxI R hl ((hr.trans sub).trans st) hc
            (disjoint_left.mpr fun _ h => (mem_sdiff.mp (hr h)).2)⟩,hr.trans sub⟩
      · have a : remainder I s ∈ small T t := mem_small.mpr ⟨sub.trans st,(not_le.mp large).le⟩
        exact ⟨_,mem_sdiff.mpr ⟨a,fun hl => (mem_sdiff.mp hs).2
          (mem_filter.mpr ⟨mem_univ _,st,mem_inter.mpr ⟨a,hl⟩⟩)⟩,sub⟩
    obtain ⟨R,hr,hs'⟩ := ex
    have pos (U : Names n) : 0 ≤ if support s ⊆ T ∧ U ⊆ support s then
        (cube n).hat f s ^ 2 else 0 := by split <;> positivity
    exact le_trans (by rw [if_pos ⟨st,hs'⟩]) (single_le_sum (fun U _ => pos U) hr)
  · exact sum_nonneg fun _ _ => by split <;> positivity

theorem recover {L : Finset (Names n)} (ht : 0 < t) (h : T.card ≤ k)
    (cov : Covers L T t f ν) (hn : 0 ≤ ν) (hq : Depends q T) (bq : Bounded q)
    (hτ : 0 ≤ τ) (hg : 0 ≤ γ) (loss : ((k+1:ℝ)^t)*ν ≤ (τ/2)^2)
    (gain : ((k+1:ℝ)^t)*γ ≤ τ/2) (heavy : τ < |corr f q|) :
    ∃ I A z, Pieces L k t I ∧ I.card ≤ k ∧ A ∈ L ∧ γ ≤ |corr f (test I A z q)| := by
  obtain ⟨I,hi,hp,hm⟩ := maximal L ht h
  let A := small T t ∩ L
  let K := kept I T A
  let U := univ.filter fun s : Word n => support s ⊆ T
  let g := fun s => (cube n).hat f s * (cube n).hat q s
  have kc : (↑(small T t).card:ℝ) ≤ (k+1:ℝ)^t := by exact_mod_cast small_count h t
  have sub : K ⊆ U := fun _ hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1⟩
  have eq : corr f q = (∑ s ∈ U \ K, g s) + ∑ s ∈ K, g s := by
    rw [sum_sdiff sub, Walsh.parseval (cube n)]
    exact (sum_subset (subset_univ U) (fun s _ hs => by
      have nsub : ¬support s ⊆ T := by simpa [U] using hs
      simp [g,outside hq nsub])).symm
  have low : |∑ s ∈ U \ K, g s| ≤ τ/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have qe : (∑ s ∈ U \ K, ((cube n).hat q s)^2) ≤ 1 := by
      refine (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans ?_
      rw [Walsh.energy]
      exact Law.le _ fun x => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (bq x)
    refine (sum_mul_sq_le_sq_mul_sq _ ((cube n).hat f) ((cube n).hat q)).trans ?_
    exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) qe).trans
      ((lost hm cov hn).trans ((mul_le_mul_of_nonneg_right kc hn).trans loss))
  by_contra! fail
  have high : |∑ s ∈ K, g s| ≤ τ/2 := by
    have hf (a) (ha : a ∈ A) : |∑ s ∈ K.filter (fun s => remainder I s = a), g s| ≤ γ := by
      have e : ∑ s ∈ K.filter (fun s => remainder I s = a), g s =
          ∑ s ∈ univ.filter (fun s => remainder I s = a), g s := by
        apply sum_subset (filter_subset_filter _ (subset_univ K))
        intro s hs hk
        have h' := (mem_filter.mp hs).2
        have ns : ¬support s ⊆ T := fun h => hk (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,h,h' ▸ ha⟩,h'⟩)
        simp [g,outside hq ns]
      rw [e,show (∑ s ∈ univ.filter (fun s => remainder I s = a), g s) = _ from
        part_corr I a f q]
      refine (Law.abs_avg _ _).trans (Law.le _ fun z => ?_)
      rw [abs_mul,Walsh.unit,one_mul]
      exact (fail I a z hp ((card_le_card hi).trans h) (mem_inter.mp ha).2).le
    have mem : ∀ s ∈ K, remainder I s ∈ A := fun s hs => (mem_filter.mp hs).2.2
    rw [← sum_fiberwise_of_maps_to mem]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hf).trans ?_)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
      kc) hg).trans gain
  rw [eq] at heavy
  exact (not_lt_of_ge ((abs_add_le _ _).trans (by linarith))) heavy

end DNF.Local

import DNF.Decode

/-! Nonadaptive list recovery of all short heavy parities. The number of
bins is rounded up from `16L²+1` for a union bound over ordered pairs. -/
noncomputable section
open Finset
namespace DNF
open Restriction

theorem uniform_coord {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [DecidableEq I]
    (i : I) (g : X → ℝ) :
    (uniform (I → X)).avg (fun v => g (v i)) = (uniform X).avg g := by
  have h := uniform_pi (fun j x => if i = j then g x else 1)
  have e (j : I) : (uniform X).avg (fun x => if i = j then g x else 1) =
      if i = j then (uniform X).avg g else 1 := by
    by_cases k : i = j <;> simp [k, Law.const]
  simpa only [e, Fintype.prod_ite_eq] using h

theorem uniform_all {X : Type} [Fintype X] [Nonempty X] (p : X → Prop) (k : ℕ) :
    (uniform (Fin k → X)).prob (fun v => ∀ i, p (v i)) = ((uniform X).prob p)^k := by
  simp_rw [prob_event, ← prod_event]
  rw [uniform_pi (fun (_ : Fin k) => fun x => event (p x))]
  simp

namespace Bucket
open Walsh

structure Plan (n : ℕ) where
  d : ℕ
  q : ℕ
  l : ℕ
  [positive : NeZero q]
  addr : Fin n ↪ Word d

attribute [instance] Plan.positive
variable {n L k : ℕ} (P : Plan n) {s : Word n} {θ ξ : ℝ}

abbrev Tape := Bins n P.q × Seed n P.l
abbrev Position := Index P.q P.d × Word P.l
def M := P.q*(P.d+1)+1

def query (v : Tape P) (i : Position P) :=
  site v.2 (shift P.addr v.1 i.1) i.2

theorem query_uniform (i : Position P) (g : Word n → ℝ) :
    (uniform (Tape P)).avg (fun v => g (query P v i)) = (uniform _).avg g := by
  rw [uniform_prod]
  simp only [query, marginal, Law.const]

def output (L : ℕ) (v : Tape P) (y : Position P → ℝ) : Finset (Word n) :=
  (univ.image (attempt P.addr v.1 (fun k z => y (k,z)))).filter
    (fun s => (support s).card ≤ L)

def once (L : ℕ) (f : Word n → ℝ) (v : Tape P) := output P L v (f ∘ query P v)

def Sized (L : ℕ) (θ : ℝ) := 16*L^2 ≤ P.q ∧ 64*M P ≤ (2:ℝ)^P.l*θ^2

private theorem bins_ok (h : Sized P L θ) (hs : (support s).card ≤ L) :
    (uniform (Bins n P.q)).prob (fun b => ¬isolated s b) ≤ 1/16 := by
  refine (isolation s).trans ?_
  have hq : (0:ℝ) < P.q := Nat.cast_pos.mpr (NeZero.pos _)
  have h1 : 16*((support s).card:ℝ)^2 ≤ P.q := by
    exact_mod_cast (show 16*(support s).card^2 ≤ P.q from
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hs 2)).trans h.1)
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hq]
  linarith

private theorem read_ok (h : Sized P L θ) (ht : 0 < θ) (b : Bins n P.q)
    {f : Word n → ℝ} (hf : Bounded f) (s : Word n) :
    (uniform (Seed n P.l)).prob (fun r => ∃ i, θ/2 ≤ |error f s (shift P.addr b i) r|) ≤
      1/16 := by
  have h1 := (uniform (Seed n P.l)).union_finite univ
    (fun i r => θ/2 ≤ |error f s (shift P.addr b i) r|)
    (fun i _ => error_bound hf s _ ht)
  simp only [mem_univ, true_and,card_univ,index_size] at h1
  refine h1.trans ?_
  rw [one_div, inv_pow]
  change (M P:ℝ) * _ ≤ _
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith [h.2]

theorem single (h : Sized P L θ) (ht : 0 < θ) (hs : (support s).card ≤ L)
    {f : Word n → ℝ} (hf : Bounded f) (hh : θ ≤ |(cube n).hat f s|) :
    (uniform (Tape P)).prob (fun v => s ∉ once P L f v) ≤ 1/8 := by
  let bad := fun v : Tape P => ¬isolated s v.1
  let err := fun v : Tape P => ∃ i, θ/2 ≤ |error f s (shift P.addr v.1 i) v.2|
  have hb : (uniform (Tape P)).prob bad ≤ 1/16 := by
    rw [prob_event, uniform_prod]
    simp only [bad, Law.const]
    exact bins_ok P h hs
  have he : (uniform (Tape P)).prob err ≤ 1/16 := by
    rw [prob_event, uniform_prod]
    exact Law.le _ fun b => read_ok P h ht b hf s
  refine le_trans ?_ (((uniform (Tape P)).union_le bad err).trans (by linarith))
  apply Law.prob_mono
  rintro ⟨b,r⟩ hv
  by_contra! k
  have hi : isolated s b := not_not.mp k.1
  have good : ∀ i, |error f s (shift P.addr b i) r| < θ/2 :=
    fun i => lt_of_not_ge fun h => k.2 ⟨i,h⟩
  exact hv (mem_filter.mpr ⟨mem_image.mpr
    ⟨hash r.1 s, mem_univ _,success _ _ _ _ _ ht hh hi good⟩,hs⟩)

def search (L : ℕ) (v : Fin k → Tape P) (data : Fin k × Position P → ℝ) :=
  univ.biUnion (fun i => output P L (v i) (fun j => data (i,j)))

def sites (v : Fin k → Tape P) (i : Fin k × Position P) := query P (v i.1) i.2

def run (L : ℕ) (f : Word n → ℝ) (v : Fin k → Tape P) :=
  search P L v (f ∘ sites P v)

theorem sites_uniform (i : Fin k × Position P) (g : Word n → ℝ) :
    (uniform (Fin k → Tape P)).avg (fun v => g (sites P v i)) = (uniform _).avg g := by
  unfold sites
  rw [uniform_coord i.1 (fun t => g (query P t i.2))]
  exact query_uniform P _ _

theorem queries (k : ℕ) : Fintype.card (Fin k × Position P) = k*(M P*2^P.l) := by
  simp [Position, index_size, M, Word, Fintype.card_fun]

theorem size (L : ℕ) (v : Fin k → Tape P) (data : Fin k × Position P → ℝ) :
    (search P L v data).card ≤ k*2^P.l := by
  refine card_biUnion_le.trans ?_
  have c : Fintype.card (Word P.l) = 2^P.l := by simp [Word, Fintype.card_fun]
  have h (i : Fin k) : (output P L (v i) (fun j => data (i,j))).card ≤ 2^P.l :=
    (card_filter_le _ _).trans (card_image_le.trans (by rw [card_univ,c]))
  simpa using sum_le_card_nsmul univ (fun i => (output P L (v i) (fun j => data (i,j))).card)
    (2^P.l) (fun i _ => h i)

theorem short {v : Fin k → Tape P} {data : Fin k × Position P → ℝ}
    (h : s ∈ search P L v data) : (support s).card ≤ L := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hi).2

theorem repeat_bound (h : Sized P L θ) (ht : 0 < θ) (hs : (support s).card ≤ L)
    {f : Word n → ℝ} (hf : Bounded f) (hh : θ ≤ |(cube n).hat f s|) :
    (uniform (Fin k → Tape P)).prob (fun v => s ∉ run P L f v) ≤ (1/8:ℝ)^k := by
  rw [← show (fun v : Fin k → Tape P => ∀ i, s ∉ once P L f (v i)) =
    (fun v => s ∉ run P L f v) by
      funext v
      simp [run, search, once, Function.comp_def,sites]]
  rw [uniform_all (fun t => s ∉ once P L f t)]
  exact pow_le_pow_left₀ (Law.prob_nonneg _ _) (single P h ht hs hf hh) k

def missing (L : ℕ) (θ : ℝ) (f : Word n → ℝ) (A : Finset (Word n)) :=
  ∃ s, (support s).card ≤ L ∧ θ ≤ |(cube n).hat f s| ∧ s ∉ A

theorem failure (h : Sized P L θ) (ht : 0 < θ) (k : ℕ)
    {f : Word n → ℝ} (hf : Bounded f) :
    (uniform (Fin k → Tape P)).prob (fun v => missing L θ f (run P L f v)) ≤
      (1/8:ℝ)^k/θ^2 := by
  let A := ((cube n).heavy f θ).filter fun s => (support s).card ≤ L
  have e : (fun v : Fin k → Tape P => missing L θ f (run P L f v)) =
      fun v => ∃ s ∈ A, s ∉ run P L f v := by
    funext v
    simp only [missing,A,heavy,mem_filter,mem_univ,true_and]
    exact propext (exists_congr fun s => by tauto)
  rw [e]
  refine ((uniform _).union_finite A (fun s v => s ∉ run P L f v) (fun s hs =>
    repeat_bound P h ht (mem_filter.mp hs).2 hf (mem_filter.mp (mem_filter.mp hs).1).2)).trans ?_
  have bound : (A.card:ℝ) * θ^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
      (sq_nonneg _)).trans ((cube n).heavy_bound hf ht.le)
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  exact mul_le_of_le_one_left (by positivity) bound

def bins (L : ℕ) := 2^Nat.clog 2 (16*L^2+1)
def bits (n : ℕ) := Nat.clog 2 (2+n)
def target (n L : ℕ) (θ : ℝ) := 64*((bins L*(bits n+1)+1:ℕ):ℝ)/θ^2

def binary (n : ℕ) : Fin n ↪ Word (bits n) where
  toFun i j := i.val.testBit j.val
  inj' := by
    intro i j eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k < bits n
    · exact congrFun eq ⟨k,h⟩
    · have z : 2+n ≤ 2^k := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))
      exact (Nat.testBit_lt_two_pow (by omega : i.val < 2^k)).trans
        (Nat.testBit_lt_two_pow (by omega : j.val < 2^k)).symm

def plan (n L : ℕ) (θ : ℝ) : Plan n where
  q := bins L
  d := bits n
  l := Nat.clog 2 ⌈target n L θ⌉₊
  positive := by unfold bins; infer_instance
  addr := binary n

theorem plan_sized (n L : ℕ) (ht : 0 < θ) : Sized (plan n L θ) L θ := by
  refine ⟨(Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _), (div_le_iff₀ (by positivity)).mp ?_⟩
  refine (Nat.le_ceil (target n L θ)).trans ?_
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈target n L θ⌉₊

theorem round_up {x : ℝ} (hx : 0 < x) :
    (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) ≤ 2*(x+1) := by
  by_cases h : 1 < ⌈x⌉₊
  · have k := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hd : 0 < Nat.clog 2 ⌈x⌉₊ := by
      by_contra! hh
      have := Nat.le_pow_clog (by decide : 1 < 2) ⌈x⌉₊
      rw [Nat.eq_zero_of_le_zero hh, pow_zero] at this; omega
    have e : (2:ℝ)^(Nat.clog 2 ⌈x⌉₊).pred < ⌈x⌉₊ := by exact_mod_cast k
    conv_lhs => rhs; rw [← Nat.succ_pred_eq_of_pos hd]
    rw [pow_succ]; linarith [Nat.ceil_lt_add_one hx.le]
  · have hz : ⌈x⌉₊ = 1 := by have := Nat.ceil_pos.mpr hx; omega
    rw [hz]; simp; linarith

theorem bucket_count (n L : ℕ) (ht : 0 < θ) :
    (2:ℝ)^(plan n L θ).l ≤ 2*(target n L θ + 1) :=
  round_up (by unfold target; positivity)

def repetitions (θ ξ : ℝ) := Nat.clog 2 ⌈1/(ξ*θ^2)⌉₊

/-- Lemma 7.1, with an explicit nonadaptive array. `size` bounds its output
and `queries`, `bucket_count` and `sites_uniform` give the access bounds. -/
theorem find_short (L : ℕ) (ht : 0 < θ) (hξ : 0 < ξ)
    {f : Word n → ℝ} (hf : Bounded f) :
    (uniform (Fin (repetitions θ ξ) → Tape (plan n L θ))).prob (fun v =>
      missing L θ f (run (plan n L θ) L f v)) ≤ ξ := by
  refine (failure _ (plan_sized n L ht) ht _ hf).trans ?_
  rw [div_le_iff₀ (by positivity), div_pow, one_pow, div_le_iff₀ (by positivity)]
  have h : 1/(ξ*θ^2) ≤ (2:ℝ)^(repetitions θ ξ) := by
    refine (Nat.le_ceil _).trans ?_
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Nat.cast_le]
    exact Nat.le_pow_clog (by decide) _
  have k := (div_le_iff₀ (by positivity : 0 < ξ*θ^2)).mp h
  rw [mul_comm] at k
  exact k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (by norm_num) _) (by positivity))

end Bucket
end DNF

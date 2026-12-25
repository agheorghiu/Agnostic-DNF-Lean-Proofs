import DNF.Buckets

/-! Indexed shifts and decoding. One bin per coordinate is sampled; the
decoder tests the bits of each candidate index against the observed signs. -/
noncomputable section
open Finset
namespace DNF

theorem Law.union_finite {X I : Type} (μ : Law X) (s : Finset I) (p : I → X → Prop)
    {ε : ℝ} (h : ∀ i ∈ s, μ.prob (p i) ≤ ε) :
    μ.prob (fun x => ∃ i ∈ s, p i x) ≤ s.card * ε := by
  classical
  have he : (fun x => ∃ i ∈ s, p i x) = (fun x => ∃ i : s, p i x) := by
    funext x; simp
  rw [he]
  refine (μ.union_bound (fun i : s => p i)).trans ?_
  simpa using sum_le_card_nsmul univ (fun i : s => μ.prob (p i)) ε
    (fun i _ => h i i.property)

namespace Bucket
open Restriction Walsh
variable {n l d q : ℕ}

def support (s : Word n) := univ.filter (fun i => s i = true)
abbrev Bins (n q : ℕ) := Fin n → Fin q
abbrev Index (q d : ℕ) := Option (Fin q × Option (Fin d))

theorem index_size : Fintype.card (Index q d) = q*(d+1)+1 := by simp [Index]

def isolated (s : Word n) (b : Bins n q) :=
  ∀ i ∈ support s, ∀ j ∈ support s, b i = b j → i = j

theorem bin_collision [NeZero q] (i j : Fin n) (h : i ≠ j) :
    (uniform (Bins n q)).prob (fun b => b i = b j) = 1/(q:ℝ) := by
  let swap := fun z : Bins n q × Fin q => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨b,k⟩; simp [swap]
  let e := inv.toPerm swap
  let f := fun z : Bins n q × Fin q => event (z.1 i = z.1 j)
  have eq (b : Bins n q) (k : Fin q) : f (e (b,k)) = event (k = b j) := by
    change event (Function.update b i k i = Function.update b i k j) = _
    simp [Ne.symm h]
  have t := uniform_equiv e f
  rw [uniform_prod, uniform_prod f] at t
  have inner (b : Bins n q) : (uniform (Fin q)).avg (fun k => f (e (b,k))) = 1/(q:ℝ) := by
    simp only [eq,uniform,Fintype.card_fin]
    rw [sum_eq_single_of_mem (b j) (mem_univ _) (fun _ _ h => event_false h), event_true rfl]
  simp only [inner, Law.const] at t
  simpa only [f, Law.const, prob_event] using t.symm

theorem isolation [NeZero q] (s : Word n) :
    (uniform (Bins n q)).prob (fun b => ¬isolated s b) ≤
      (support s).card * ((support s).card * (1/(q:ℝ))) := by
  let μ := uniform (Bins n q)
  let bad := fun i j (b : Bins n q) => b i = b j ∧ i ≠ j
  have bound (i j : Fin n) : μ.prob (bad i j) ≤ 1/(q:ℝ) := by
    by_cases h : i = j
    · simp [bad,h,Law.prob,Law.const]
    · exact (μ.prob_mono fun b hb => hb.1).trans_eq (bin_collision i j h)
  have eq : (fun b : Bins n q => ¬isolated s b) =
      fun b => ∃ i ∈ support s, ∃ j ∈ support s, bad i j b := by
    funext b
    unfold isolated bad
    push_neg
    rfl
  rw [eq]
  exact μ.union_finite _ _ fun i _ => μ.union_finite _ _ fun j _ => bound i j

def signal (b : Bins n q) (a : Fin q) (v : Word n) : Word n :=
  fun j => if b j = a then v j else false

def shift (addr : Fin n ↪ Word d) (b : Bins n q) : Index q d → Word n
  | none => fun _ => false
  | some (a,none) => signal b a (fun _ => true)
  | some (a,some k) => signal b a (fun j => addr j k)

def decode (addr : Fin n ↪ Word d) (b : Bins n q) (v : Index q d → Bool) : Word n :=
  fun i => v (some (b i,none)) && decide ((fun k => v (some (b i,some k))) = addr i)

theorem read_one {s : Word n} {b : Bins n q} (h : isolated s b)
    (j : Fin n) (hj : j ∈ support s) (v : Word n) :
    code s (signal b (b j) v) = v j := by
  have he : χ s (signal b (b j) v) = bit.χ (s j) (v j) := by
    change (∏ i, bit.χ (s i) (signal b (b j) v i)) = _
    rw [Fintype.prod_eq_single j]
    · simp [signal]
    · intro i ne
      by_cases k : b i = b j
      · have hi : s i ≠ true := fun hi => ne (h i (mem_filter.mpr ⟨mem_univ _,hi⟩) j hj k)
        simp [bit,hi]
      · simp [signal,k,bit]
  unfold code
  rw [he, (mem_filter.mp hj).2]
  cases v j <;> norm_num [bit]

theorem recover (addr : Fin n ↪ Word d) {s : Word n} {b : Bins n q}
    (h : isolated s b) : decode addr b (fun k => code s (shift addr b k)) = s := by
  funext i
  by_cases he : ∃ j ∈ support s, b i = b j
  · obtain ⟨j,hj,eq⟩ := he
    simp only [decode,eq,shift,read_one h j hj, Bool.true_and]
    by_cases k : j = i
    · subst j; simp [(mem_filter.mp hj).2]
    · have hi : s i ≠ true := fun hi => k (h j hj i (mem_filter.mpr ⟨mem_univ _,hi⟩) eq.symm)
      simp [addr.injective.eq_iff,k,hi]
  · have hi : s i ≠ true := fun hi => he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    have hz : χ s (signal b (b i) (fun _ => true)) = 1 := by
      change (∏ j, bit.χ (s j) _) = _
      apply prod_eq_one
      intro j _
      by_cases k : b j = b i
      · have hj : s j ≠ true := fun hj => he ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,k.symm⟩
        simp [bit,hj]
      · simp [bit,signal,k]
    norm_num [decode,code,shift,hz,hi]

def signs (D : Index q d → ℝ) : Index q d → Bool :=
  fun k => decide (D k * D none < 0)

private theorem sign_test {w v r θ c : ℝ} (ht : 0 < θ) (hw : θ ≤ |w|)
    (hr : |r-w| < θ/2) (hv : |v-w*c| < θ/2) (hc : c = 1 ∨ c = -1) :
    v*r < 0 ↔ c = -1 := by
  rw [abs_lt] at hr hv
  rcases le_abs.mp hw with hw|hw <;> rcases hc with rfl|rfl
  · have k : 0 < v*r := mul_pos (by linarith) (by linarith)
    norm_num [not_lt.mpr k.le]
  · exact iff_of_true (mul_neg_of_neg_of_pos (by linarith) (by linarith)) rfl
  · have k : 0 < v*r := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    norm_num [not_lt.mpr k.le]
  · exact iff_of_true (mul_neg_of_pos_of_neg (by linarith) (by linarith)) rfl

def attempt (addr : Fin n ↪ Word d) (b : Bins n q) (data : Index q d → Word l → ℝ)
    (a : Word l) := decode addr b (signs (fun k => read (data k) a))

theorem success (addr : Fin n ↪ Word d) (b : Bins n q) (r : Seed n l)
    (s : Word n) (f : Word n → ℝ) {θ : ℝ} (ht : 0 < θ)
    (heavy : θ ≤ |(cube n).hat f s|) (iso : isolated s b)
    (est : ∀ k, |error f s (shift addr b k) r| < θ/2) :
    attempt addr b (fun k z => f (site r (shift addr b k) z)) (hash r.1 s) = s := by
  unfold attempt
  refine Eq.trans ?_ (recover addr iso)
  apply congrArg (decode addr b)
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [signs,code,decide_eq_true_eq]
  have hz : χ s (shift addr b none) = 1 := by
    change (∏ i, bit.χ (s i) false) = _
    simp [bit]
  have h0 := est none
  have hk := est k
  unfold error at h0 hk
  rw [hz, mul_one] at h0
  rw [mul_right_comm ((cube n).hat f s)] at hk
  refine sign_test ht ?_ h0 hk ((cube n).sign _ _)
  rw [abs_mul, (cube n).unit, mul_one]
  exact heavy

end Bucket
end DNF

import DNF.Disjoint
import DNF.Composition

/-! A weighted form of the insertion argument for explicit clauses.
The clauses in a family are sets of *falsifying* signed literals. We
charge each retained width-j clause M^(1-j). This pays immediately for
all deletions made by inserting a shorter clause. -/
noncomputable section
open Finset Real
namespace DNF.Sparse
open Restriction
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Finset (Lit n)
abbrev Family (n : ℕ) := Finset (Clause n)
variable {n D i j : ℕ} {F G : Family n} {H T : Clause n}

def M (D : ℕ) := (16*D)^8
def base (D : ℕ) := (M D : ℝ)
def z (D j : ℕ) := base D * (1/base D)^j
def mass (D : ℕ) (F : Family n) := ∑ T ∈ F, z D T.card
def star (F : Family n) (H : Clause n) := F.filter fun T => H ⊆ T
def level (F : Family n) (j : ℕ) := F.filter fun T => T.card = j
def atWidth (D : ℕ) (F : Family n) (H : Clause n) (j : ℕ) :=
  mass D (star (level F j) H)
def quota (D i : ℕ) := z D i / (8*D)

def hit (T : Clause n) (x : Word n) := ∀ a ∈ T, x a.1 = a.2
def avoids (F : Family n) (x : Word n) := ∀ T ∈ F, ¬hit T x
def Valid (D : ℕ) (T : Clause n) := 0 < T.card ∧ T.card ≤ D ∧ ∃ x, hit T x
structure Good (D : ℕ) (F : Family n) : Prop where
  valid : ∀ T ∈ F, Valid D T
  anti : ∀ T ∈ F, ∀ H ∈ F, H ⊆ T → H = T
  cap : ∀ (H : Clause n), 0 < H.card → ∀ j, H.card < j →
    atWidth D F H j ≤ 2*quota D H.card

theorem big (hd : 1 ≤ D) : 16*D ≤ base D := by
  unfold base M
  exact_mod_cast (show 16*D ≤ (16*D)^8 by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 16*D) (by decide : 1 ≤ 8))

theorem pos (hd : 1 ≤ D) : 0 < base D := by unfold base M; positivity
theorem one (hd : 1 ≤ D) : 1 ≤ base D := by
  have : (1:ℝ) ≤ D := by exact_mod_cast hd
  linarith [big hd]
theorem zp (hd : 1 ≤ D) (j : ℕ) : 0 < z D j := by
  have := pos hd
  unfold z; positivity
theorem qp (hd : 1 ≤ D) (i : ℕ) : 0 < quota D i :=
  div_pos (zp hd i) (by positivity)
theorem zm (hd : 1 ≤ D) (h : i ≤ j) : z D j ≤ z D i := by
  have b := pos hd
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
    ((div_le_one b).mpr (one hd)) h) b.le
theorem step (hd : 1 ≤ D) (i j : ℕ) :
    z D (i+j) * base D^i = z D j := by
  have := pos hd
  unfold z
  rw [pow_add,div_pow,one_pow]
  field_simp; ring
theorem shorter (hd : 1 ≤ D) (h : i < j) : z D j ≤ quota D i := by
  rw [quota,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show z D (1+i)*base D = z D i by simpa using step hd 1 i).le
  exact mul_le_mul (zm hd (by omega)) (by linarith [big hd,Nat.cast_nonneg (α := ℝ) D])
    (by positivity) (zp hd _).le

theorem mass_mono (hd : 1 ≤ D) (sub : G ⊆ F) : mass D G ≤ mass D F :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (zp hd _).le

theorem split_mass (F : Family n) (p : Clause n → Prop) [DecidablePred p] (D : ℕ) :
    mass D (F.filter p) + mass D (F.filter fun x => ¬p x) = mass D F :=
  sum_filter_add_sum_filter_not _ _ _

theorem whole (F : Family n) (D j : ℕ) (h : ∀ T ∈ F, T.card = j) :
    mass D F = F.card * z D j := by
  rw [mass,sum_congr rfl (show ∀ T ∈ F, z D T.card = z D j from
    fun T ht => congrArg _ (h T ht)),sum_const,nsmul_eq_mul]

@[simp] theorem mem_at {T H : Clause n} : T ∈ star (level F j) H ↔
    T ∈ F ∧ T.card = j ∧ H ⊆ T := by simp [star,level,and_assoc]

theorem amount (F : Family n) (D j : ℕ) (H : Clause n) :
    atWidth D F H j = (star (level F j) H).card * z D j :=
  whole _ _ _ fun _ h => (mem_at.mp h).2.1

theorem Good.sub (h : Good D F) (hd : 1 ≤ D) (s : G ⊆ F) : Good D G :=
  ⟨fun _ ht => h.valid _ (s ht),fun _ ht _ hh => h.anti _ (s ht) _ (s hh),
   fun _ hh _ hl => (mass_mono hd (filter_subset_filter _ (filter_subset_filter _ s))).trans
     (h.cap _ hh _ hl)⟩

theorem supersets (h : Good D F) (hd : 1 ≤ D) (hh : 0 < H.card) (out : H ∉ F) :
    mass D (star F H) ≤ z D H.card/4 := by
  let S := Icc 1 D
  have hs (T : Clause n) (ht : T ∈ star F H) : T.card ∈ S := by
    have e := h.valid _ (mem_filter.mp ht).1
    exact mem_Icc.mpr ⟨e.1,e.2.1⟩
  have k (j) : (star F H).filter (fun T => T.card = j) = star (level F j) H := by
    ext; simp [star,level,and_right_comm]
  unfold mass
  rw [← sum_fiberwise_of_maps_to (g := fun T : Clause n => T.card) hs]
  simp_rw [k]
  refine (sum_le_card_nsmul S (fun j => mass D (star (level F j) H))
    (2*quota D H.card) (fun j _ => ?_)).trans ?_
  · by_cases hj : H.card < j
    · exact h.cap H hh j hj
    · have he : star (level F j) H = ∅ := by
        ext T
        rw [iff_false_intro (show T ∉ (∅ : Family n) by simp),iff_false]
        intro ht
        obtain ⟨hf,e,sub⟩ := mem_at.mp ht
        exact out ((eq_of_subset_of_card_le sub (by omega)).symm ▸ hf)
      dsimp only
      rw [he,show mass D (∅ : Family n) = 0 by simp [mass]]
      exact mul_nonneg (by norm_num) (qp hd _).le
  · rw [nsmul_eq_mul,show S.card = D by simp [S,Nat.card_Icc],quota]
    have : (0:ℝ) < D := by positivity
    exact le_of_eq (by field_simp; ring)

theorem star_bound (h : Good D F) (hd : 1 ≤ D) (hh : 0 < H.card) :
    mass D (star F H) ≤ 5/4 * z D H.card := by
  by_cases hx : H ∈ F
  · have a : star F H = {H} := by
      ext T
      simp only [star,mem_filter,mem_singleton]
      exact ⟨fun k => (h.anti _ k.1 _ hx k.2).symm,by rintro rfl; exact ⟨hx,Subset.rfl⟩⟩
    simp only [a,mass,sum_singleton]; linarith [zp hd H.card]
  · linarith [supersets h hd hh hx,zp hd H.card]

def remain (F G : Family n) := F.filter fun T => ¬∃ H ∈ G, H ⊆ T
def put (F G : Family n) := remain F G ∪ G

theorem union_mass (hd : 1 ≤ D) (F G : Family n) :
    mass D (F ∪ G) ≤ mass D F + mass D G := by
  have e : mass D (F ∪ G) + mass D (F ∩ G) = mass D F + mass D G :=
    sum_union_inter
  exact (le_add_of_nonneg_right (show 0 ≤ mass D (F ∩ G) from
    sum_nonneg fun _ _ => (zp hd _).le)).trans_eq e

theorem bi_mass (hd : 1 ≤ D) (G : Family n) (f : Clause n → Family n) :
    mass D (G.biUnion f) ≤ ∑ H ∈ G, mass D (f H) := by
  induction G using Finset.induction_on with
  | empty => simp [mass]
  | @insert H G out ih =>
    rw [show (insert H G).biUnion f = f H ∪ G.biUnion f by ext; simp, sum_insert out]
    exact (union_mass hd _ _).trans (add_le_add le_rfl ih)

theorem new_mass (h : Good D F) (hd : 1 ≤ D) (v : ∀ T ∈ G, Valid D T)
    (fresh : ∀ T ∈ G, ∀ H ∈ F, ¬H ⊆ T) :
    mass D F + mass D G/2 ≤ mass D (put F G) := by
  classical
  let p := fun T => ∃ H ∈ G, H ⊆ T
  have del : mass D (F.filter p) ≤ mass D G/4 := by
    have eq : F.filter p = G.biUnion (star F) := by ext; simp [star,p]; aesop
    rw [eq]
    refine (bi_mass hd _ _).trans ?_
    conv_rhs => rw [mass,div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun T ht => by
      rw [← div_eq_mul_inv]
      exact supersets h hd (v _ ht).1 (fun he => fresh T ht T he Subset.rfl)
  have dis : Disjoint (remain F G) G := by
    exact disjoint_left.mpr fun T ht hg => (mem_filter.mp ht).2 ⟨T,hg,Subset.rfl⟩
  have e : mass D (put F G) = mass D (remain F G)+mass D G := sum_union dis
  have r : mass D (F.filter p) + mass D (remain F G) = mass D F := split_mass F p D
  have q : 0 ≤ mass D G := sum_nonneg fun _ _ => (zp hd _).le
  linarith

def Quiet (D : ℕ) (F : Family n) (j : ℕ) :=
  ∀ H : Clause n, 0 < H.card → H.card < j → atWidth D F H j ≤ quota D H.card

theorem insert_good (h : Good D F) (hd : 1 ≤ D) (v : ∀ T ∈ G, Valid D T)
    (fresh : ∀ T ∈ G, ∀ H ∈ F, ¬H ⊆ T) (size : ∀ T ∈ G, T.card = j)
    (old : Quiet D F j) (new : Quiet D G j) : Good D (put F G) := by
  have sub : remain F G ⊆ F := filter_subset _ _
  refine ⟨fun T ht => (mem_union.mp ht).elim (fun e => h.valid _ (sub e)) (v _),?_,?_⟩
  · intro T ht H hh s
    rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hh with hh|hh
    · exact h.anti _ (sub ht) _ (sub hh) s
    · exact ((mem_filter.mp ht).2 ⟨_,hh,s⟩).elim
    · exact (fresh _ ht _ (sub hh) s).elim
    · exact eq_of_subset_of_card_le s ((size _ ht).trans (size _ hh).symm).le
  · intro H hh i hi
    by_cases e : i = j
    · subst i
      have le : star (level (put F G) j) H ⊆ star (level F j) H ∪ star (level G j) H := by
        intro T ht
        obtain ⟨k,a⟩ := mem_at.mp ht
        exact mem_union.mpr ((mem_union.mp k).imp (fun u => mem_at.mpr ⟨sub u,a⟩)
          fun u => mem_at.mpr ⟨u,a⟩)
      refine (mass_mono hd le).trans ?_
      rw [two_mul]
      exact (union_mass hd _ _).trans
        (add_le_add (old H hh hi) (new H hh hi))
    · refine (mass_mono hd ?_).trans (h.cap H hh i hi)
      intro T ht
      obtain ⟨k,a⟩ := mem_at.mp ht
      exact mem_at.mpr ⟨(mem_union.mp k).elim (fun u => sub u)
        (fun u => (e (a.1.symm.trans (size _ u))).elim),a⟩

theorem single_quiet (hd : 1 ≤ D) (T : Clause n) : Quiet D {T} T.card := by
  intro H _ lt
  have s : star (level {T} T.card) H ⊆ {T} := (filter_subset _ _).trans (filter_subset _ _)
  exact (mass_mono hd s).trans (by simpa [mass] using shorter hd lt)

end DNF.Sparse

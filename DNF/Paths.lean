import DNF.Descriptions

/-! The pruning argument for disjoint descriptions. The path certificate
uses only the variables written at first hits. Any two different leaves
are separated by at least one of their path patterns. -/
noncomputable section
open Finset
namespace DNF.Description
open Restriction

variable {n D u a : ℕ} {F P : Region n} {S J : Names n} {O : Order n D}
  {C : List (Pattern n)}

def lengthBound (D u : ℕ) := 2^(36*D)*u
def cap (D u : ℕ) := (2*u+1)*2^(33*D)
def tiny (u : ℕ) (F : Region n) := prob F * 2^(2*u) < 1
def rate (D : ℕ) := 1 + 1/B D

theorem length_le (hd : 1 ≤ D) (hu : 16*D ≤ u) : cap D u * D ≤ lengthBound D u := by
  have h : 3*D ≤ 2^(3*D) := Nat.lt_two_pow_self.le
  unfold cap lengthBound
  rw [show 36*D = 3*D + 33*D by omega, pow_add]
  calc
    _ ≤ (3*u)*2^(33*D)*D := by gcongr; omega
    _ = (3*D)*2^(33*D)*u := by ring
    _ ≤ _ := by gcongr

theorem cap_bound (h : ¬tiny u F) (steps : prob F * rate D ^ a ≤ 1) :
    a < cap D u := by
  have hb : 0 < B D := by unfold B; positivity
  have hpow : (2:ℝ) ≤ rate D ^ (2^(33*D) : ℕ) := by
    have h' := one_add_mul_le_pow (show -2 ≤ 1/B D by
      linarith [one_div_pos.mpr hb]) (2^(33*D))
    rw [show (((2^(33*D)):ℕ):ℝ) = B D by simp [B], mul_div_cancel₀ _ hb.ne'] at h'
    exact le_trans (by norm_num : (2:ℝ) ≤ 1+1) h'
  have h0 : 0 ≤ prob F := Law.prob_nonneg _ _
  by_contra! bad
  have h1 : (2:ℝ)^(2*u+1) ≤ rate D ^ a := by
    refine (pow_le_pow_left₀ (by norm_num) hpow (2*u+1)).trans ?_
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) bad
  have h2 := (mul_le_mul_of_nonneg_left h1 h0).trans steps
  rw [pow_succ] at h2
  unfold tiny at h
  linarith

theorem shrink {G : Region n} (h : prob G * B D + prob F ≤ prob F * B D)
    (steps : prob F * rate D ^ a ≤ 1) : prob G * rate D ^ (a+1) ≤ 1 := by
  have hb : 0 < B D := by unfold B; positivity
  have hg : 0 ≤ prob G := Law.prob_nonneg _ _
  have hf : 0 ≤ prob F := Law.prob_nonneg _ _
  have hgf : prob G ≤ prob F := le_of_mul_le_mul_right (by linarith) hb
  have hk : prob G * rate D ≤ prob F := by
    rw [rate, mul_add, mul_one, ← mul_div_assoc, mul_one, ← le_sub_iff_add_le',
      div_le_iff₀ hb]
    linarith
  rw [pow_succ', ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hk (by unfold rate; positivity)).trans steps

theorem hit_shrink (hd : 1 ≤ D) {G : Region n} (h : prob G * R D < prob F)
    (steps : prob F * rate D ^ a ≤ 1) : prob G * rate D ^ (a+1) ≤ 1 := by
  have hR : 2 ≤ R D := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 32*D by omega)
  have hB : 2 ≤ B D := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ 33*D by omega)
  have hg : 0 ≤ prob G := Law.prob_nonneg _ _
  have k : 2 * prob G ≤ prob F := by nlinarith
  apply shrink _ steps
  nlinarith [mul_le_mul_of_nonneg_right k (by linarith : 0 ≤ B D)]

structure Cover (C : List (Pattern n)) (O : Order n D) (u : ℕ) (F P : Region n)
    (accept : Region n → Prop := Test O (lengthBound D u)) where
  I : Type
  [fin : Fintype I]
  leaf : I → Region n
  tag : I → Pattern n
  small : ∀ i, 8*(tag i).vars.card ≤ u
  below : ∀ i x, leaf i x → F x
  inside : ∀ i x, leaf i x → (tag i).holds x
  path : ∀ i x, (tag i).holds x → P x
  separate : ∀ i j, i ≠ j → ∀ x y, leaf i x → leaf j y →
    ¬((tag i).holds y ∧ (tag j).holds x)
  final : ∀ i, tiny u (leaf i) ∨
    (accept (leaf i) ∧ ∀ x, leaf i x → satisfies C x)
  cover : ∀ x, F x → satisfies C x → ∃ i, leaf i x

attribute [instance] Cover.fin

def cert (F P : Region n) (S : Names n) :=
  ∀ x, F x → ∀ y, (∀ i ∈ S, y i = x i) → P y

theorem terminal_for {accept : Region n → Prop} (c : cert F P S) (size : 8*S.card ≤ u)
    (done : tiny u F ∨ (accept F ∧ ∀ x, F x → satisfies C x))
    (fixed : ∀ x y, F x → F y → ∀ i ∈ S, x i = y i) :
    Nonempty (Cover C O u F P accept) := by
  by_cases he : ∃ x, F x
  · obtain ⟨x,hx⟩ := he
    exact ⟨⟨Unit,fun _ => F,fun _ => ⟨S,x⟩,fun _ => size,fun _ _ h => h,
      fun _ y hy => fixed y x hy hx, fun _ => c x hx,
      fun i j h => (h (Subsingleton.elim i j)).elim,fun _ => done,
      fun _ h _ => ⟨(),h⟩⟩⟩
  · refine ⟨⟨Empty,Empty.elim,Empty.elim,?_,?_,?_,?_,?_,?_,fun x hx =>
      (he ⟨x,hx⟩).elim⟩⟩ <;> intro i <;> cases i

theorem terminal (c : cert F P S) (size : 8*S.card ≤ u)
    (done : tiny u F ∨ (Test O (lengthBound D u) F ∧ ∀ x, F x → satisfies C x))
    (fixed : ∀ x y, F x → F y → ∀ i ∈ S, x i = y i) :
    Nonempty (Cover C O u F P) :=
  terminal_for c size done fixed

theorem combine (M : Menu D F J) (done : Cover C O u M.stop P)
    (children : ∀ i, Cover C O u (M.child i) (fun x => P x ∧ (M.item i).holds x)) :
    Nonempty (Cover C O u F P) := by
  let I := done.I ⊕ Σ i, (children i).I
  let L : I → Region n := Sum.elim done.leaf (fun p => (children p.1).leaf p.2)
  let T : I → Pattern n := Sum.elim done.tag (fun p => (children p.1).tag p.2)
  refine ⟨⟨I,L,T,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro (i|⟨j,i⟩)
    · exact done.small i
    · exact (children j).small i
  · rintro (i|⟨j,i⟩) x h
    · exact (done.below i _ h).1
    · exact ((children j).below i _ h).1
  · rintro (i|⟨j,i⟩)
    · exact done.inside i
    · exact (children j).inside i
  · rintro (i|⟨j,i⟩) x h
    · exact done.path i _ h
    · exact ((children j).path i _ h).1
  · rintro (i|⟨a,i⟩) (j|⟨b,j⟩) ne x y hx hy ⟨h1,h2⟩
    · exact done.separate i j (fun e => ne (by rw [e])) _ _ hx hy ⟨h1,h2⟩
    · exact (done.below i _ hx).2 b ((children b).path j _ h2).2
    · exact (done.below j _ hy).2 a ((children a).path i _ h1).2
    · rcases lt_trichotomy a b with k|k|k
      · exact ((children b).below j _ hy).2.2 a k ((children a).path i _ h1).2
      · subst b
        exact (children a).separate i j (fun e => ne (by rw [e])) _ _ hx hy ⟨h1,h2⟩
      · exact ((children a).below i _ hx).2.2 b k ((children b).path j _ h2).2
  · rintro (i|⟨j,i⟩)
    · exact done.final i
    · exact (children j).final i
  · intro x hx hc
    rcases M.exhaustive x hx with k|⟨j,k⟩
    · obtain ⟨i,h⟩ := done.cover x k hc
      exact ⟨.inl i,h⟩
    · obtain ⟨i,h⟩ := (children j).cover x k hc
      exact ⟨.inr ⟨j,i⟩,h⟩

theorem partition (hd : 1 ≤ D) (hu : 16*D ≤ u)
    (hw : ∀ T ∈ C, 0 < T.vars.card ∧ T.vars.card ≤ D)
    (fuel : ℕ) (room : cap D u ≤ a+fuel) (b : Built O a F J)
    (steps : prob F * rate D ^ a ≤ 1) (weight : prob F * 2^(32*S.card) ≤ 1)
    (size : 8*S.card ≤ u) (c : cert F P S)
    (fixed : ∀ x y, F x → F y → ∀ i ∈ S, x i = y i) :
    Nonempty (Cover C O u F P) := by
  induction fuel generalizing a F J P S with
  | zero =>
    by_cases h : tiny u F
    · exact terminal c size (.inl h) fixed
    · have := cap_bound h steps; omega
  | succ fuel ih =>
    by_cases h : tiny u F
    · exact terminal c size (.inl h) fixed
    have h0 : 0 ≤ prob F := Law.prob_nonneg _ _
    have ha := cap_bound h steps
    have limit : 32*S.card ≤ 2*u := by
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      have hpos : 0 < prob F := by
        by_contra! k
        have hz := le_antisymm k h0
        simp [tiny,hz] at h
      exact le_of_mul_le_mul_left (weight.trans (le_of_not_gt h)) hpos
    by_cases heavy : ∃ T ∈ C, prob F ≤ prob (meet F T)*B D
    · obtain ⟨T,ht,hp⟩ := heavy
      have sub : prob (exclude F T) + prob (meet F T) = prob F := by
        unfold prob
        rw [prob_event, prob_event, prob_event, ← Law.add]
        apply Law.congr
        intro x
        by_cases hx : T.holds x <;> by_cases hF : F x <;> simp [exclude, meet, hx, hF]
      have drop : prob (exclude F T)*B D + prob F ≤ prob F*B D := by
        linarith [congrArg (· * B D) sub]
      have subF : prob (exclude F T) ≤ prob F := Law.prob_mono _ fun _ h => h.1
      obtain ⟨q⟩ := ih (a := a+1) (P := P) (S := S) (by omega)
        (b.forbid T (hw T ht).1 (hw T ht).2) (shrink drop steps)
        ((mul_le_mul_of_nonneg_right subF (by positivity)).trans weight)
        size (fun x hx => c x hx.1) (fun x y hx hy => fixed x y hx.1 hy.1)
      exact ⟨{q with below := fun i x hx => (q.below i x hx).1
                     cover := fun x hx hc => q.cover x ⟨hx,hc T ht⟩ hc}⟩
    push_neg at heavy
    let M := O F J
    have done : Test O (lengthBound D u) M.stop :=
      ⟨a,F,J,b,(Nat.mul_le_mul_right D ha.le).trans (length_le hd hu),rfl⟩
    obtain ⟨q⟩ := terminal (F := M.stop) (P := P) (S := S)
      (fun x hx => c x hx.1) size (.inr ⟨done,
        no_hit M b.scope.1 C (fun T ht => (hw T ht).2) heavy⟩)
      (fun x y hx hy => fixed _ _ hx.1 hy.1)
    apply combine M q
    intro i
    apply Classical.choice
    let T := M.item i
    have vars : (S ∪ T.vars).card ≤ S.card+D :=
      (card_union_le _ _).trans (Nat.add_le_add_left (M.valid i).2.2.1 _)
    have dec := M.child_small i
    refine ih (a := a+1) (S := S ∪ T.vars) (by omega) (b.hit i)
      (hit_shrink hd dec steps) ?_ (by omega) ?_ ?_
    · calc
        _ ≤ prob (M.child i) * 2^(32*(S.card+D)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.mul_le_mul_left _ vars)) (Law.prob_nonneg _ _)
        _ = (prob (M.child i)*R D)*2^(32*S.card) := by unfold R; rw [mul_add, pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right dec.le (by positivity)).trans weight
    · intro x hx y e
      exact ⟨c x hx.1 y (fun j h => e j (mem_union_left _ h)),
        fun j h => (e j (mem_union_right _ h)).trans (hx.2.1 j h)⟩
    · intro x y hx hy i hi
      rcases mem_union.mp hi with hi|hi
      · exact fixed _ _ hx.1 hy.1 i hi
      · exact (hx.2.1 i hi).trans (hy.2.1 i hi).symm

end DNF.Description

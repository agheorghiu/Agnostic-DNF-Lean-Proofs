import DNF.Reverse

/-! Section 6.3. A program for a test consists of exclusions and first-hit
instructions, followed by a no-hit instruction. We keep an explicit set J
of named variables. The order on the rare patterns is fixed before use. -/
noncomputable section
open Finset
namespace DNF.Description
open Restriction
abbrev Region (n : ℕ) := Word n → Prop
abbrev Names (n : ℕ) := Finset (Fin n)
variable {n D u a k : ℕ}

def prob (F : Region n) := (uniform _).prob F
def onVars (F : Region n) (J : Names n) :=
  ∀ x y, (∀ i ∈ J, x i = y i) → F x → F y

def meet (F : Region n) (T : Pattern n) : Region n := fun x => F x ∧ T.holds x
def exclude (F : Region n) (T : Pattern n) : Region n := fun x => F x ∧ ¬T.holds x

def R (D : ℕ) := (2:ℝ)^(32*D)
def B (D : ℕ) := (2:ℝ)^(33*D)
def rare (D : ℕ) (F : Region n) (J : Names n) (T : Pattern n) :=
  T.vars ⊆ J ∧ 0 < T.vars.card ∧ T.vars.card ≤ D ∧
    prob (meet F T)*R D < prob F

structure Menu (D : ℕ) (F : Region n) (J : Names n) where
  m : ℕ
  item : Fin m → Pattern n
  valid : ∀ i, rare D F J (item i)
  covers : ∀ T, rare D F J T → ∃ i, ∀ x, (item i).holds x ↔ T.holds x

abbrev Order (n D : ℕ) := ∀ F : Region n, ∀ J, Menu D F J

/-- An enumeration exists in each local numbering. The proof below works
for *every* choice of order, including an order on the local names. -/
theorem order_exists (n D : ℕ) : Nonempty (Order n D) := by
  classical
  letI : Fintype (Pattern n) := Fintype.ofInjective
    (fun t => (t.vars,t.val)) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
  refine ⟨fun F J => ?_⟩
  let I := {T : Pattern n // rare D F J T}
  let e := (Fintype.equivFin I).symm
  refine ⟨_,fun i => (e i).val, fun i => (e i).property, fun T h => ?_⟩
  exact ⟨e.symm ⟨T,h⟩, by simp⟩

namespace Menu
variable {F : Region n} {J : Names n} (M : Menu D F J)

def child (i : Fin M.m) : Region n := fun x => F x ∧ Pattern.first M.item i x
def stop : Region n := fun x => F x ∧ ∀ i, ¬(M.item i).holds x

theorem exhaustive (x : Word n) (h : F x) : M.stop x ∨ ∃ i, M.child i x := by
  classical
  by_cases he : ∃ i, (M.item i).holds x
  · let s := univ.filter (fun i => (M.item i).holds x)
    have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using he
    right
    obtain ⟨i,hi,hmin⟩ := exists_min_image s id hs
    exact ⟨i,h,(mem_filter.mp hi).2,fun j lt hj =>
      (not_le.mpr lt) (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))⟩
  · exact .inl ⟨h,not_exists.mp he⟩

theorem agree (x y : Word n) (e : ∀ i ∈ J, x i = y i) (i : Fin M.m) :
    (M.item i).holds x ↔ (M.item i).holds y := by
  unfold Pattern.holds
  exact forall_congr' fun j => forall_congr' fun hj => by rw [e j ((M.valid i).1 hj)]

theorem child_local (h : onVars F J) (i : Fin M.m) : onVars (M.child i) J := by
  rintro x y e ⟨hx,hi,hj⟩
  exact ⟨h _ _ e hx, (M.agree x y e i).mp hi, fun j lt h' =>
    hj j lt ((M.agree x y e j).mpr h')⟩

theorem stop_local (h : onVars F J) : onVars M.stop J := by
  rintro x y e ⟨hx,hj⟩
  exact ⟨h _ _ e hx, fun j h' => hj j ((M.agree x y e j).mpr h')⟩

theorem child_small (i : Fin M.m) : prob (M.child i) * R D < prob F := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by unfold R; positivity))
    (M.valid i).2.2.2
  exact Law.prob_mono _ fun x hx => ⟨hx.1,hx.2.1⟩

end Menu

inductive Built (O : Order n D) : ℕ → Region n → Names n → Prop
  | start : Built O 0 (fun _ => True) ∅
  | forbid {a F J} (h : Built O a F J) (T : Pattern n)
      (lo : 0 < T.vars.card) (hi : T.vars.card ≤ D) :
      Built O (a+1) (exclude F T) (J ∪ T.vars)
  | hit {a F J} (h : Built O a F J) (i : Fin (O F J).m) :
      Built O (a+1) ((O F J).child i) J

variable {O : Order n D} {F : Region n} {J : Names n}

theorem Built.scope (b : Built O a F J) : onVars F J ∧ J.card ≤ a*D := by
  induction b with
  | start => simp [onVars]
  | @forbid a F J _ T _ hi ih =>
    constructor
    · rintro x y e ⟨hx,hn⟩
      refine ⟨ih.1 x y (fun i h => e i (mem_union_left _ h)) hx, fun hy => hn ?_⟩
      exact fun i h => (e i (mem_union_right _ h)).trans (hy i h)
    · rw [add_mul, one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add ih.2 hi)
  | hit _ i ih => exact ⟨Menu.child_local _ ih.1 i,
      ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

def Test (O : Order n D) (k : ℕ) (Q : Region n) :=
  ∃ a F J, Built O a F J ∧ a*D ≤ k ∧ Q = (O F J).stop

theorem Test.scope {Q : Region n} (b : Test O k Q) :
    ∃ J, onVars Q J ∧ J.card ≤ k := by
  obtain ⟨_,F,J,h,le,rfl⟩ := b
  exact ⟨J,(O F J).stop_local h.scope.1,h.scope.2.trans le⟩

private theorem overwrite (T : Pattern n) (F : Region n) :
    prob (fun x => F (fun i => if i ∈ T.vars then T.val i else x i)) ≤
    2^T.vars.card * prob F := by
  let f := fun (i : Fin n) (b : Bool) => if i ∈ T.vars then T.val i else b
  have bound (i : Fin n) (b : Bool) : ∑ v, (1:ℝ)*event (f i v = b) ≤
      if i ∈ T.vars then 2 else 1 := by
    by_cases hi : i ∈ T.vars <;> cases b <;> cases hx : T.val i <;>
      norm_num [f, hi, hx, Fintype.sum_bool, event]
  have e := product_map (fun (_ : Fin n) (_ : Bool) => (1:ℝ)) f (fun x => event (F x))
  simp only [prod_const_one, one_mul] at e
  unfold prob
  rw [prob_event, prob_event]
  simp only [uniform, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [e, mul_sum]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (event_nonneg _)
  have h := prod_le_prod (s := univ) (fun i _ => sum_nonneg fun v _ =>
    mul_nonneg zero_le_one (event_nonneg (f i v = x i))) (fun i _ => bound i (x i))
  simpa only [one_mul, prod_ite_mem, univ_inter, prod_const] using h

def satisfies (C : List (Pattern n)) : Region n := fun x => ∀ T ∈ C, ¬T.holds x

theorem no_hit (M : Menu D F J) (localF : onVars F J) (C : List (Pattern n))
    (hw : ∀ T ∈ C, T.vars.card ≤ D)
    (light : ∀ T ∈ C, prob (meet F T) * B D < prob F)
    (x : Word n) (hx : M.stop x) : satisfies C x := by
  intro T hT ht
  let H : Pattern n := ⟨T.vars ∩ J,T.val⟩
  have proj : prob (meet F H) ≤ 2^T.vars.card * prob (meet F T) := by
    refine le_trans ?_ (overwrite T (meet F T))
    apply Law.prob_mono
    rintro z ⟨hz,hH⟩
    constructor
    · refine localF z _ ?_ hz
      intro i hi
      split
      · rename_i h
        exact hH i (mem_inter.mpr ⟨h,hi⟩)
      · rfl
    · exact fun i h => if_pos h
  have small : prob (meet F H)*R D < prob F := by
    have h0 : 0 ≤ prob (meet F T) := Law.prob_nonneg _ _
    have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hw T hT)
    refine lt_of_le_of_lt ?_ (light _ hT)
    calc
      _ ≤ (2^D * prob (meet F T)) * R D := mul_le_mul_of_nonneg_right
        (proj.trans (mul_le_mul_of_nonneg_right h1 h0)) (by unfold R; positivity)
      _ = _ := by unfold B R; rw [show 33*D=D+32*D by omega, pow_add]; ring
  have nonempty : 0 < H.vars.card := by
    by_contra! hn
    have hem := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have he : meet F H = F := by funext z; simp [meet, Pattern.holds, hem]
    rw [he] at small
    exact (not_lt.mpr (le_mul_of_one_le_right (Law.prob_nonneg _ _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))) small
  obtain ⟨i,hi⟩ := M.covers H ⟨inter_subset_right,nonempty,
    (card_le_card inter_subset_left).trans (hw T hT),small⟩
  exact hx.2 i ((hi x).mpr (fun j hj => ht j (mem_inter.mp hj).1))

end DNF.Description

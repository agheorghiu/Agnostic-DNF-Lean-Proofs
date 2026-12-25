import DNF.Matching

/-! Precision is invariant even for arbitrary input arrays and unlucky
tapes. A monotone function on the resulting finite grid is an average of
thresholds and constants. -/
noncomputable section
open Finset
namespace DNF.Local
open Update
variable {X S P I : Type} {B : ℕ} {η : ℝ}

def IntegerVal (q : X → ℝ) := ∀ x, ∃ j : ℤ, q x = (j:ℝ)
def Grid (B : ℕ) (v : X → ℝ) := ∀ x, ∃ j : ℤ, v x * B = (j:ℝ)

theorem int_sign {q : X → ℝ} (hq : Sign q) : IntegerVal q := by
  intro x
  rcases hq x with h|h
  · exact ⟨1,by simp [h]⟩
  · exact ⟨-1,by simp [h]⟩

theorem move_grid [NeZero B] {v q : Score X} (hv : Grid B v.val) (hq : IntegerVal q.val)
    (a : ℝ) : Grid B (move v q (1/B) (sgn a)).val := by
  intro x
  obtain ⟨j,hj⟩ := hv x
  obtain ⟨l,hl⟩ := hq x
  obtain ⟨s,hs⟩ := int_sign (sign_sgn (fun _ : Unit => a)) ()
  change sgn a = (s:ℝ) at hs
  have bp : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [move,clip, max_def,min_def]
  split_ifs
  · refine ⟨j+s*l,?_⟩
    rw [add_mul,hj,hs,hl,Int.cast_add,Int.cast_mul]
    field_simp
  · exact ⟨-(B:ℤ),by simp⟩
  · exact ⟨(B:ℤ),by simp⟩
  · exact ⟨-(B:ℤ),by simp⟩

variable [Fintype I] [Nonempty I] (A : Search X S P I)
def Integral := ∀ u v y i, IntegerVal (A.list u v y i).val

theorem exec_grid [Numbered I] [NeZero B] (ok : Integral A) {N T : ℕ}
    (tape : Fin T → Search.Stage S X N) (data : Fin T × Search.Pos P N → ℝ)
    (v : Score X) (hv : Grid B v.val) :
    Grid B (A.exec (1/B) tape data v).val := by
  induction T generalizing v with
  | zero => exact hv
  | succ T ih =>
    rw [Search.exec]
    simp only [Search.update,step]
    split_ifs
    · exact hv
    · exact ih _ _ _ (move_grid hv (ok _ _ _ _) _)

theorem line_grid [Numbered I] [Numbered P] [NeZero B] [Fintype P] (ok : Integral A) {N T : ℕ}
    (tape : Fin T → Search.Stage S X N) (data) :
    Grid B ((A.compile (1/B) tape).eval data) :=
  exec_grid A ok tape _ _ (fun _ => ⟨0,by simp [Quadratic.zero]⟩)

abbrev Cuts (B : ℕ) := Option (Fin (2*B+1))
def cut (v : X → ℝ) : Cuts B → Score X
  | none => ⟨fun _ => -1,by intro; norm_num⟩
  | some j => ⟨fun x => sgn (v x * B - (j.val:ℝ) + B), (sign_sgn _).bounded⟩

theorem int_cut (v : X → ℝ) (i : Cuts B) : IntegerVal (cut v i).val := by
  cases i
  · exact fun _ => ⟨-1,by simp [cut]⟩
  · exact int_sign (sign_sgn _)

variable [Fintype X] [Nonempty X]

omit [Nonempty X] in
theorem as_cut [NeZero B] {v : X → ℝ} (bv : Bounded v) (gv : Grid B v)
    (a : Score X) (mono : ∀ x y, v x ≤ v y → a.val x ≤ a.val y) (t : ℝ) :
    ∃ i : Cuts B, (fun x => sgn (fraction a x - t)) = (cut v i).val := by
  let S := univ.filter fun x => t ≤ fraction a x
  by_cases h : S.Nonempty
  · obtain ⟨m,hm,hmin⟩ := exists_min_image S v h
    obtain ⟨j,hj⟩ := gv m
    have bp : (0:ℝ) < B := Nat.cast_pos.mpr (NeZero.pos _)
    have k := abs_le.mp (bv m)
    have lo : -(B:ℤ) ≤ j := by
      have : -(B:ℝ) ≤ j := by linarith [mul_le_mul_of_nonneg_right k.1 bp.le]
      exact_mod_cast this
    have hi : j ≤ (B:ℤ) := by
      have : (j:ℝ) ≤ B := by linarith [mul_le_mul_of_nonneg_right k.2 bp.le]
      exact_mod_cast this
    let i : Fin (2*B+1) := ⟨(j+B).toNat,by omega⟩
    have e : (i.val:ℝ) = (j:ℝ)+B := by
      exact_mod_cast (show (i.val:ℤ) = j+B from Int.toNat_of_nonneg (by omega))
    refine ⟨some i,?_⟩
    funext x
    have iff : t ≤ fraction a x ↔ v m ≤ v x := by
      refine ⟨fun h => hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩),fun h => ?_⟩
      exact (mem_filter.mp hm).2.trans (by unfold fraction; linarith [mono m x h])
    simp only [cut,sgn,e,sub_nonneg,iff]
    split_ifs with h1 h2 h2
    · rfl
    · linarith [mul_le_mul_of_nonneg_right h1 bp.le]
    · linarith [mul_lt_mul_of_pos_right (lt_of_not_ge h1) bp]
    · rfl
  · refine ⟨none,?_⟩
    funext x
    have hx : ¬t ≤ fraction a x := fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    simp [cut,sgn,hx]

def Cal (η : ℝ) (h v : X → ℝ) :=
  ∀ ψ : ℝ → ℝ, Monotone ψ → Bounded ψ → |corr (h-v) (fun x => ψ (v x))| ≤ η

theorem calibrate [NeZero B] {h v : X → ℝ} (bv : Bounded v) (gv : Grid B v)
    (ok : ∀ i : Cuts B, |corr (h-v) (cut v i).val| ≤ η) : Cal η h v := by
  intro ψ hm hb
  let a : Score X := ⟨fun x => ψ (v x),fun _ => hb _⟩
  have e : corr (h-v) a.val = (roundSign a).avg (fun g => corr (h-v) g.val) := by
    unfold corr
    rw [← uniform_comm]
    simp only [Law.scale,round_mean]
  change |corr (h-v) a.val| ≤ _
  rw [e]
  refine (Law.abs_avg _ _).trans ?_
  rw [roundSign,Law.avg_map]
  apply Law.le
  intro t
  obtain ⟨i,hi⟩ := as_cut bv gv a (fun _ _ h => hm h) t
  change |corr (h-v) (fun x => sgn (fraction a x - t))| ≤ η
  rw [hi]; exact ok i

end DNF.Local

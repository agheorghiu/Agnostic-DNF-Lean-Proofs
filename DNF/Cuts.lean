import DNF.Oracle

/-! An exact finite implementation of the rounding law. Agreement is
joint over every input, hence also over the whole validation sample. -/
noncomputable section
open Finset
namespace DNF.Oracle
variable {X : Type} {B L : ℕ}

theorem cut_law (μ ν : Law ℝ) (S : Finset ℝ) (f : ℝ → ℝ)
    (same : ∀ x ∈ S, μ.prob (· ≤ x) = ν.prob (· ≤ x))
    (dep : ∀ t u, (∀ x ∈ S, t ≤ x ↔ u ≤ x) → f t = f u) : μ.avg f = ν.avg f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let m := S.min' h
      have hm : m ∈ S := S.min'_mem h
      have lo (x) (hx : x ∈ S) : m ≤ x := S.min'_le x hx
      obtain ⟨c,hc,b⟩ : ∃ c : ℝ, m < c ∧ ∀ x ∈ S.erase m, c ≤ x := by
        by_cases hn : (S.erase m).Nonempty
        · have e := mem_erase.mp ((S.erase m).min'_mem hn)
          exact ⟨_,lt_of_le_of_ne (lo _ e.2) (Ne.symm e.1),fun x hx => min'_le _ x hx⟩
        · exact ⟨m+1,by linarith,fun x hx => (hn ⟨x,hx⟩).elim⟩
      let r := fun t => if t ≤ m then c else t
      have eq (t x) (hx : x ∈ S.erase m) : r t ≤ x ↔ t ≤ x := by
        unfold r
        split
        · rename_i ht; exact iff_of_true (b _ hx) (ht.trans (lo _ (mem_of_mem_erase hx)))
        · rfl
      have a : μ.avg (f ∘ r) = ν.avg (f ∘ r) := by
        refine ih _ (erase_ssubset hm) _ (fun x hx => same _ (mem_of_mem_erase hx)) ?_
        intro t u hu
        apply dep
        intro x hx
        by_cases e : x = m
        · subst x
          have z (v) : ¬ r v ≤ m := by unfold r; split <;> linarith
          simp [z]
        · have q := mem_erase.mpr ⟨e,hx⟩
          exact (eq _ _ q).trans ((hu x q).trans (eq _ _ q).symm)
      have e (ρ : Law ℝ) : ρ.avg f = ρ.avg (f ∘ r) + (f m-f c)*ρ.prob (· ≤ m) := by
        rw [prob_event,← Law.scale,← Law.add]
        apply Law.congr
        intro t
        by_cases ht : t ≤ m
        · have hf := dep t m fun x hx => iff_of_true (ht.trans (lo _ hx)) (lo _ hx)
          simp [r,ht,hf]
        · simp [r,ht]
      rw [e μ,e ν,a,same _ hm]
    · have e : f = fun _ => f 0 := funext fun x => dep x 0 fun a ha => (h ⟨a,ha⟩).elim
      rw [e,Law.const,Law.const]

theorem count_cut {M j : ℕ} [NeZero M] (hj : j ≤ M) :
    (uniform (Fin M)).prob (fun i => i.val < j) = (j:ℝ)/M := by
  classical
  have e : (univ.filter (fun i : Fin M => i.val < j)).card = j := by
    rcases hj.eq_or_lt with rfl|h
    · simp
    · exact (congrArg Finset.card (show univ.filter (fun i : Fin M => i.val < j) =
        Iio (⟨j,h⟩ : Fin M) by ext; simp [Fin.lt_def])).trans (Fin.card_Iio _)
  simp only [Law.prob,uniform,Fintype.card_fin]
  congr 1
  refine Eq.trans ?_ ((sum_boole (α := ℝ) (fun i : Fin M => i.val < j) univ).trans (by rw [e]))
  apply sum_congr rfl; intro i _
  split_ifs <;> rfl

def threshold (B : ℕ) (j : Fin (2*B)) := (j.val+1:ℝ)/(2*B)
def output (v : Score X) (t : ℝ) : Hyp X :=
  ⟨fun x => sgn (fraction v x - t), sign_sgn _⟩

theorem integer_range {v : Score X} (h : Local.Grid B v.val) (x : X) :
    ∃ j : ℤ, -(B:ℤ) ≤ j ∧ j ≤ B ∧ v.val x * B = (j:ℝ) := by
  obtain ⟨j,e⟩ := h x
  obtain ⟨a,b⟩ := abs_le.mp (v.property x)
  refine ⟨j,?_,?_,e⟩
  · exact_mod_cast (show -(B:ℝ) ≤ j by linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg B)])
  · exact_mod_cast (show (j:ℝ) ≤ B by linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg B)])

theorem exact_round [Fintype X] [NeZero B] (v : Score X) (h : Local.Grid B v.val) :
    roundSign v = (uniform (Fin (2*B))).map (fun j => output v (threshold B j)) := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr (NeZero.pos _)
  let ν := (uniform (Fin (2*B))).map (threshold B)
  have mass (x : X) : ν.prob (· ≤ fraction v x) = fraction v x := by
    obtain ⟨z,lo,hi,hz⟩ := integer_range h x
    let k := (z+B).toNat
    have e : (k:ℝ) = (z:ℝ)+B := by exact_mod_cast (show (k:ℤ) = z+B by unfold k; omega)
    have d : fraction v x * (2*B) = k := by rw [fraction,e]; linarith
    have c (i : Fin (2*B)) : threshold B i ≤ fraction v x ↔ i.val < k := by
      rw [threshold,div_le_iff₀ (by positivity),d]
      exact_mod_cast (show i.val+1 ≤ k ↔ i.val < k from Iff.rfl)
    change (uniform (Fin (2*B))).prob (fun i => threshold B i ≤ fraction v x) = _
    simp_rw [c]
    rw [count_cut (by unfold k; omega),Nat.cast_mul,Nat.cast_ofNat]
    exact (div_eq_iff (by positivity)).mpr d.symm
  apply Law.same
  intro f
  apply cut_law (cut_exists v).choose ν (univ.image (fraction v)) (fun t => f (output v t))
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    rw [mass]; exact (cut_exists v).choose_spec _
  · intro t u e
    apply congrArg f
    apply Subtype.ext
    funext x
    simp only [output,sgn,sub_nonneg,e _ (mem_image_of_mem (fraction v) (mem_univ x))]

theorem predict_grid [NeZero L] (i : ℕ) (v : Score X) (h : Local.Grid B v.val) :
    Local.Grid (L*B) (Quadratic.predict L i v).val := by
  intro x
  obtain ⟨j,hj⟩ := h x
  have hp : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [Quadratic.predict,Quadratic.q,clip,max_def,min_def,Nat.cast_mul]
  split_ifs
  · exact ⟨(i:ℤ)*j,by push_cast; rw [← hj]; field_simp; ring⟩
  · exact ⟨-((L:ℤ)*B),by simp⟩
  · exact ⟨(L:ℤ)*B,by simp⟩
  · exact ⟨-((L:ℤ)*B),by simp⟩

end DNF.Oracle

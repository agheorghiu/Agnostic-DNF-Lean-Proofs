import DNF.Meter

/-! Bounds for the values that can be copied into a register bank. The
line update uses an integer-valued test, so every update stays on the
same mesh. Even a sum with unrelated denominators at the padding and
history steps only needs a quadratic number of bits. -/
namespace DNF.Emit
open Arithmetic Restriction Run
variable {I S P : Type} {n N B R : ℕ} {x y : ℚ}

def Mesh (B : ℕ) (x : ℚ) : Prop :=
  |(x:ℝ)| ≤ 1 ∧ ∃ i : ℤ, (x:ℝ)*B = (i:ℝ)

theorem Mesh.zero : Mesh B 0 := ⟨by simp,0,by simp⟩

theorem Mesh.fits [NeZero B] (h : Mesh B x) (hb : B ≤ 2*R) :
    Fits (2*R) (x:ℝ) := Fits.grid h.2 h.1 (power_limit hb)

theorem Mesh.move [NeZero B] (h : Mesh B x) {γ : ℚ} (hg : γ = 1/B)
    (hy : ∃ i : ℤ, (y:ℝ) = (i:ℝ)) (s : ℚ) :
    Mesh B (bound (x + γ * sign s * y)) := by
  obtain ⟨j,hj⟩ := h.2
  obtain ⟨l,hl⟩ := hy
  obtain ⟨a,ha⟩ := Local.int_sign (sign_sgn (fun _ : Unit => (s:ℝ))) ()
  change sgn (s:ℝ) = (a:ℝ) at ha
  have hb : (B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Mesh,bound_eq]
  refine ⟨clip_bound _,?_⟩
  simp only [hg,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,
    sign_eq,clip,max_def,min_def]
  split_ifs
  · refine ⟨j+a*l,?_⟩
    rw [add_mul,hj,hl,ha,Int.cast_add,Int.cast_mul]
    field_simp
  · exact ⟨-(B:ℤ),by simp⟩
  · exact ⟨(B:ℤ),by simp⟩
  · exact ⟨-(B:ℤ),by simp⟩

def Integral (a : Finder n S P I) :=
  ∀ s d i x (w : ℚ), |(w:ℝ)| ≤ 1 → ∃ j : ℤ, (a.value s d i x w : ℝ) = (j:ℝ)

theorem integral [Fintype I] [Nonempty I] {A : Update.Search (Word n) S P I}
    {a : Finder n S P I} (h : a.Correct A) (k : Local.Integral A) : Integral a := by
  intro s d i x w hw
  let v : Score (Word n) := ⟨fun _ => w,fun _ => hw⟩
  rw [h.value s d i x w v rfl]
  exact k _ _ _ _ _

def averageBits (R : ℕ) := R*(2*R+1)+R
def bankBits (R : ℕ) := averageBits R+4*R+1

theorem average_fit (hn : N ≤ R) (f : Fin N → ℚ)
    (h : ∀ i, Fits (2*R) (f i:ℝ)) :
    Fits (averageBits R) (((∑ i, f i)/(N:ℚ) : ℚ):ℝ) := by
  have sum (s : Finset (Fin N)) : Fits (s.card*(2*R+1)) (∑ i ∈ s, (f i:ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Fits.zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
      exact ((h i).add ih).up (by exact le_of_eq (by ring))
  have b := sum Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at b
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,div_eq_mul_inv]
  exact ((b.up (Nat.mul_le_mul_right _ hn)).mul (Fits.nat (power_limit hn)).inv)

theorem table_small [Numbered I] (h : N ≤ R) (a : I → Word n) (r : Fin N → I → Bool) (i : I) :
    Fits (2*R) (Run.table a r i:ℝ) := by
  rw [Run.table,cache_eq]
  simp only [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,label_eq]
  have sum (s : Finset (Fin N)) :
      Fits s.card (∑ j ∈ s, signOf (r j (representative a i))) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Fits.zero
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.card_insert_of_not_mem hj]
      have t : Fits 0 (signOf (r j (representative a i))) :=
        Fits.sign (by cases r j (representative a i) <;> simp [signOf])
      simpa using t.add ih
  have u := sum Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at u
  rw [div_eq_mul_inv,two_mul]
  exact (u.up h).mul (Fits.nat (power_limit h)).inv

theorem history_fit {i : ℕ} (hi : i+1 ≤ R) (h : Fits (averageBits R) (x:ℝ))
    (k : Fits (2*R) (y:ℝ)) :
    Fits (bankBits R) ((((i:ℚ)*x+y)/(i+1:ℚ):ℚ):ℝ) := by
  rw [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
    show (i+1:ℚ) = ↑(i+1:ℕ) by simp,Rat.cast_natCast,div_eq_mul_inv]
  exact ((((Fits.nat (power_limit (Nat.le_of_succ_le hi))).mul h).add k).mul
    (Fits.nat (power_limit hi)).inv).up (by unfold bankBits; omega)

end DNF.Emit

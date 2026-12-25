import DNF.EmitLine

/-! Specialization to the two public line schedules. -/
namespace DNF.Emit
open Restriction Run Run.Finder Update.Search
variable {I S P : Type} {n R b m : ℕ}

section
variable [Numbered S] [Nonempty S] [Numbered P] [Fintype P] [Numbered I] [Nonempty I]
  (a : Finder n S P I) (p : Search n S P I) (g : Code) (γ η : ℚ)

def build : Line n (a.build γ η).run.coins :=
  let N := Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)
  let T := Schedule.rounds γ
  let e := Numbered.fin (Slot P N T)
  fun t z => loop a p g z (sampleBits (Roll S n N T) t) (load .data ∘ e) (fun _ => .num 0)

theorem build_ok [Fintype I] [hr : Fact (4 ≤ R)] {B : ℕ} [NeZero B] (ok : Correct R a p)
    (integer : Integral a) (hb : B ≤ 2*R) (step : γ = 1/B)
    (hg : ∀ s, Good s R 4 g γ) (hi : Fintype.card I ≤ R)
    (hw : (a.build γ η).width ≤ R) :
    OnLine R (a.build γ η).run (build a p g γ η) := by
  intro s t v z x hz
  let N := Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)
  let T := Schedule.rounds γ
  let e := Numbered.fin (Slot P N T)
  have hn : 1 ≤ N := Nat.succ_pos _
  have w : width P N T ≤ R := hw
  have ht : T ≤ R := by
    rw [Update.Search.width_eq] at w
    exact (Nat.le_mul_of_pos_right T (show 0 < Fintype.card P+N by omega)).trans w
  let u := store s .data v
  have hd (s' : Memory) (h : s' .data = u .data) (i) :
      Good s' R 2 (load .data (e i)) (v (e i)) :=
    (Good.loaded .data v (m := s) (hw.trans (Nat.le_succ _)) (e i)).load_other h
  have eq := loop_ok a p g ok hg integer hb step hi hn u (sampleBits (Roll S n N T) t)
    (load .data ∘ e) (v ∘ e) (fun _ => .num 0) (fun _ => 0) z x w hd
    (fun _ => Good.zero.up (by decide)) (fun _ => Mesh.zero) (hz.move (store_other (by decide) _ _))
  refine ⟨⟨eq.1,eq.2.trans ?_,eq.3⟩,eq.4.fits hb⟩
  exact ((Traversal.Size.basic ht |>.mul (show Traversal.Size R 81 (R^81) from le_rfl)).add
    (show Traversal.Size R 2 (R^2) from le_rfl)).widen (by decide)
end

def step (l : ℕ) := Code.gate .div (.num 1) (.num (Local.denom l))
def half (l : ℕ) := Code.gate .div (.gate .div (.num 1) (.num (2^l))) (.num 2)

def engine (n : ℕ) : (e : Engine) → Line n (e.lines n).run.coins
  | .tests k l =>
    let p := plan n (Local.batch k l) (Schedule.cut l)
    let b := Local.colors k
    let t := Local.batch k l
    let r := Schedule.tries k l
    build (Run.descriptions p b k t r (Local.denom l)) (descriptions p b k t r (Local.denom l))
      (step l) (Schedule.step l) (Schedule.tol l)
  | .parities t l =>
    let η := Schedule.tol l
    let γ := η/2
    let p := plan n t γ
    let r := Schedule.searches γ (Schedule.slack γ η)
    build (Run.parities p r) (parities p r) (half l) γ η

theorem half_limit (l : ℕ) : 2^l ≤ Schedule.rounds (Schedule.tol l/2) := by
  refine le_trans ?_ (Nat.le_succ _)
  have h : (2:ℚ)^l ≤ 2/(Schedule.tol l/2)^2 := by
    have aux : (1:ℚ) ≤ 2^l := one_le_pow₀ (by norm_num)
    rw [Schedule.tol]
    generalize (2:ℚ)^l = x at *
    have : 0 < x := by linarith
    field_simp
    nlinarith
  exact_mod_cast h.trans (Nat.le_ceil _)

variable [hr : Fact (4 ≤ R)]

theorem engine_ok {e : Engine} (h : Traversal.Room n b m e.slots R (e.plan n)) :
    OnLine R (e.lines n).run (engine n e) := by
  have w := (e.length n).ge.trans h.length
  have a := (Traversal.stages _ h.positive).1.trans h.length
  have c := h.candidates
  cases e with
  | tests k l =>
    have d : 2*Local.denom l ≤ R := (Nat.le_add_right _ 2).trans
      ((Nat.le_add_right _ _).trans c)
    have u : 0 < Schedule.tries k l → 2^Schedule.rank n (Local.batch k l) (Schedule.cut l) ≤ R := by
      intro v
      have small := (Traversal.stages _ h.positive).2.2.trans h.length
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
        ((Nat.le_mul_of_pos_left _ v).trans small)
    refine build_ok _ _ _ _ _ (B := Local.denom l)
      (descriptions_ok _ h.dimension h.bits u h.rows d)
      (integral (Run.descriptions_eq ..) (Local.integral _ _)) (by omega) rfl ?_ ?_ w
    · intro s
      apply (Good.one.two .div (Good.num (show Local.denom l ≤ R by omega))).up
        (by decide) |>.revalue
      rfl
    · rw [Local.candidate_count,← Schedule.templates_eq]; exact c
  | parities t l =>
    let η := Schedule.tol l
    let γ := η/2
    let r := Schedule.searches γ (Schedule.slack γ η)
    have u : 0 < r → 2^Schedule.rank n t γ ≤ R := by
      intro v
      exact (Nat.le_mul_of_pos_left _ v).trans ((Nat.le_succ _).trans c)
    refine build_ok _ _ _ _ _ (B := 2^(l+1)) (parities_ok _ h.dimension h.bits u)
      (integral (Run.parities_eq ..) (fun _ _ _ _ => Local.int_sign ((Walsh.cube n).sign _)))
      ?_ ?_ ?_ ?_ w
    · rw [pow_succ']; exact Nat.mul_le_mul_left _ ((half_limit l).trans a)
    · rw [Schedule.tol,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_div]
    · intro s
      apply ((Good.one.two .div (Good.num ((half_limit l).trans a))).two .div
        (Good.num (by have := hr.out; omega : 2 ≤ R))).revalue
      simp [Arithmetic.Op.apply,Schedule.tol]
    · simp only [Parity.Candidates,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
        Word,Fintype.card_fun,Fintype.card_bool]
      exact c

end DNF.Emit

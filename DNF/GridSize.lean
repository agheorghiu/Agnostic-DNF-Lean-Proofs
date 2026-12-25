import DNF.Occupancy
import DNF.GridScale

/-! Appendix A. The `Toss` coordinates are independent (block, outside bit)
pairs for the used variables. Unused variables or other random choices
can be averaged into the conditional law of the representation. -/
noncomputable section
open Finset Real Filter Topology
namespace DNF.Obstruction
open Color Restriction
variable {n b t m w r k κ : ℕ} {η ε : ℝ}

def relax {f : Tribes.Input t m w r → ℝ} (p : Rep (Test k) f) : Rep (allowed k) f :=
  {p with allowed := fun i => test_allowed _ (p.allowed i)}

def represents [NeZero b] (j : Fin b) (t m w r k : ℕ) (η ε : ℝ) :=
  ∃ (A E : ℝ) (R : ∀ z : Toss b t m w, Law (Rep (Test k) (restrict (r := r) j z))),
    (uniform _).avg (fun z => (R z).avg Rep.weight) ≤ A ∧
    (uniform _).avg (fun z => (R z).avg (fun p => l1 p.err)) ≤ E ∧ b*(η*A+2*E+2*η) ≤ ε

def MatchesLines (c : Paint n b) (η : ℝ) (μ : Law (Lists c κ)) :=
  ∀ i, ∃ Q : (Word (size c i) → ℝ) → Prop, Q (fun _ => 1) ∧
    ∀ f, Bounded f → μ.prob (fun l => ¬Line.Matches Q η f (l i)) ≤ η

theorem reliable_of_matches {c : Paint n b} {μ : Law (Lists c κ)}
    (h : MatchesLines c η μ) : reliable c η μ := by
  intro i
  obtain ⟨Q,one,q⟩ := h i
  exact constant_test Q one _ q

theorem large [NeZero b] (c : Paint n b) (h : ¬deficit (cells t b k) (t*t) c) :
    t*t ≤ span c (cells t b k)*(4*complexity k) := by
  by_cases a : t*t ≤ span c (cells t b k)
  · exact a.trans (Nat.le_mul_of_pos_right _ (by unfold complexity; positivity))
  have le := le_of_not_gt fun z => h ⟨z,lt_of_not_ge a⟩
  exact (room t b k).2.trans ((Nat.mul_le_mul_right _ le).trans_eq (by ring))

/-- Proposition `prop:grid-size`. A single read-once DNF, chosen before
the block count or dictionary, works simultaneously for all such grids.
The left side of the conclusion is the probability of too few points. -/
theorem grid_size {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (failure a) atTop (𝓝 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ t m w r : ℕ,
      t*m*w+r = n ∧ t*m ≤ n ∧ 1 ≤ w ∧
      ∀ (b k κ : ℕ) [NeZero b] (j : Fin b) (η : ℝ),
      0 < η → (k:ℝ) ≤ (logb 2 n)^c → represents j t m w r k η ((n:ℝ)^(-a)) →
      ∀ μ : ∀ p : Paint n b, Law (Lists p κ), (∀ p, MatchesLines p η (μ p)) →
      (uniform _).avg (fun p => (μ p).prob fun l =>
        ((full l).card:ℝ) < (n:ℝ)^(C*logb 2 n/logb 2 (logb 2 n))) ≤ failure a n := by
  obtain ⟨H,hh,N,hN⟩ := parameters ha
  refine ⟨vanishes ha,exponent H c,by unfold exponent; positivity,N,fun n hn => ?_⟩
  obtain ⟨nn,hl,t,m,w,ht,hw,hm,hs,tl,lh,he⟩ := hN n hn
  let r := n-t*m*w
  refine ⟨t,m,w,r,by unfold r; omega,(Nat.le_mul_of_pos_right _ (by omega)).trans hs,
    by omega,?_⟩
  intro b k κ inst j η pos hk ev μ hμ
  obtain ⟨A,E,R,wa,we,lim⟩ := ev
  have bud : Budget j t m w r k η ((n:ℝ)^(-a)) :=
    ⟨pos.le,A,E,⟨fun z => (R z).map relax,wa,we⟩,lim⟩
  obtain ⟨basic,sm⟩ := bud.bound ht hw hm he
  let d := cells t b k
  have e : (uniform (Paint n b)).prob (deficit d (t*t)) ≤ 2*(logb 2 n)^2/n := by
    refine (shortage nn d _).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_mul,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) tl _) (by norm_num)
  rw [failure,← one_mul (2*(logb 2 n)^2/n)]
  apply (uniform (Paint n b)).on_success (p := fun p => ¬deficit d (t*t) p)
    (by positivity) zero_le_one
  · intro p good
    refine le_trans ?_ ((enough_points p _ (reliable_of_matches (hμ p)) sm pos).trans
      (by linarith : 4*b*η ≤ 2*(n:ℝ)^(-a)))
    exact Law.prob_mono _ fun l bad => lt_of_not_ge fun big => (not_le.mpr bad)
      (convert_count hh hc nn hl lh hk _ _ (large p good) big)
  · exact fun p => Law.prob_le_one _ _
  · simpa using e

end DNF.Obstruction

import DNF.Access
import DNF.Appearance

/-! Access, size and approximation statements for the two kinds of line
procedures and the common reconstruction. -/
noncomputable section
namespace DNF.Access
open Arithmetic Restriction Cost Local
variable {n k l t D b w u : ℕ} {η : ℝ}

def parityAlgorithm (n t u : ℕ) : Algorithm n :=
  ⟨_,Parity.line n t (tol u),Parity.uniform_sites⟩

/-- Round the tolerance down, taking enough bits for the length bound as
well. Thus the cost is polynomial even if `t` is greater than `1/η`. -/
theorem match_parities (n t : ℕ) (he : 0 < η) :
    let u := max (lg t) (Params.bits (1/η))
    let A := parityAlgorithm n t u
    A.κ ≤ 2^(16*u+2*over n+48) ∧
    LineProgram (bound n (u+1) 1) A ∧ Matches A.tape (Parity.short t) η := by
  let u := max (lg t) (Params.bits (1/η))
  have ht : t ≤ 2^u := Cost.grow (lg_bound t) (le_max_left _ _)
  have le : tol u ≤ η := by
    have z : 1/η ≤ (2:ℝ)^u := Params.bits_le.mp (le_max_right _ _)
    rw [tol,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ he).mp z
  have a := Cost.parity n t (tol_pos u) ht (tol_inv u).le
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  obtain ⟨hn,ha⟩ := room n (u+1) 1
  refine ⟨a,line (A := parityAlgorithm n t u)
    (Dynamic.parityLineFor hn ha (pow2 (by omega)) ht),?_⟩
  intro h hh
  refine le_trans ?_ ((Parity.match_parities t (tol_pos u) hh).trans le)
  exact Law.prob_mono _ fun _ bad ok => bad fun q hq => (ok q hq).trans le

theorem local_tests (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) (le : l ≤ k) :
    let A := Reduction.line n k l
    A.κ ≤ 2^(32*l+2*over n+64) ∧
    LineProgram (bound n (lg k*k) 1) A ∧ Oracle.Precise (2^(2+l*2)) A ∧
    ∀ h, Bounded h → A.tape.prob (fun a => ¬(
      (∀ d, 1 ≤ d → d ≤ k → ∀ Q, Naming.FirstUse d k Q →
        |corr (h-a.run h) (fun x => event (Q x))| ≤ tol l) ∧
      (∀ C, Sparse.length C ≤ k → |corr (h-a.run h) (cnf C)| ≤ tol l) ∧
      Line.Calibrated (tol l) h a)) ≤ tol l := by
  have h := Cost.line n hk hl
  obtain ⟨hn,ha⟩ := room n (lg k*k) 1
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have p := Nat.le_mul_of_pos_left k (lg_pos hk)
  have a := Dynamic.localLine (k := k) (l := l) hn ha (pow2 (by omega)) (pow2 (by omega)) hl
    (Cost.grow (pool_cap n hk hl) (by omega)) (Cost.grow h (by omega))
  exact ⟨h,line a,by rw [← den]; exact Oracle.local_precision n k l,
    fun _ hh => Naming.match_first hk hl hh⟩

variable [NeZero b] {p q : Rate} {M ξ H : ℝ} {P : Word n → ℝ}

theorem reconstruction (s : Reduction.Setup p q w D u b) (hb : b ≤ 2^u) (power : Dyadic b)
    (h : OnLines p (Narrow (w+1)) P M ξ) (hh : 0 ≤ H) (hp : ∀ x, |P x| ≤ H) :
    let k := Description.lengthBound D u
    let A := Reduction.machine n k u
    let μ := Reduction.program n b u k
    let ρ := Reduction.rho b u M ξ H
    A.queries b ≤ 2^(200*(b*u)+16*dim n) ∧
    GridProgram (bound n (charge b u k) 1) b (Reduction.padding u) A ∧
    ∀ g, μ.avg (fun F => |corr P (g.val-(F g).val)|) ≤ ρ ∧
      ∀ (Φ : Potential) (a : ℝ), 0 ≤ a →
        μ.avg (fun F => energy Φ a (F g).val - energy Φ a g.val) ≤ a*ρ := by
  obtain ⟨hk,hl⟩ := Reduction.lengths s.width s.room
  have hd : 1 ≤ D := le_trans (by decide : 1 ≤ 2) s.width
  have hu : 16*D ≤ u := by have := s.room; omega
  refine ⟨Cost.grid n s.width s.room hb,
    grid (Dynamic.localGrid n 1 s.width s.room hb power),fun g =>
      ⟨Reduction.random_reconstruction s
        (fun _ => Reduction.describe (Naming.canonical n D) hd hu)
        (Naming.descriptions hd hk hl) h hh hp g,?_⟩⟩
  obtain ⟨r,hr,he⟩ := h
  have hM : 0 ≤ M := (Law.ge _ fun _ => Law.ge _ fun _ => Rep.weight_nonneg _).trans hr
  have hξ : 0 ≤ ξ :=
    (Law.ge _ fun _ => Law.ge _ fun _ => Law.ge _ fun _ => abs_nonneg _).trans he
  exact fun Φ _ ha => Reduction.convex s hM hξ hh g Φ ha

end DNF.Access

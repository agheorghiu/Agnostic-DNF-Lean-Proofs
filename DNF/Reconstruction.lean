import DNF.Dictionary

/-! One reconstruction. Padding is removed by averaging sections with
independent dummy bits. One extra bit of line accuracy pays for this
step, with no change in the common error bound. -/
noncomputable section
open Finset
namespace DNF
open Restriction Description

structure Algorithm (n : ℕ) where
  κ : ℕ
  tape : Law (Line (Word n) κ)
  uniform : UniformList tape

namespace Algorithm
variable {n b m : ℕ} [NeZero b] [NeZero m] (A : Algorithm n)

def reconstruct (b m : ℕ) [NeZero b] [NeZero m] := Color.program A.tape b m
def queries (b : ℕ) := A.κ ^ b

theorem addresses (b : ℕ) : Fintype.card (Color.Addresses b A.κ) = A.queries b :=
  Color.queries _ _

omit [NeZero m] in
theorem accesses (i : Color.Addresses b A.κ) (f : Word n → ℝ) :
    (Color.tapes A.tape b m).avg (fun t => f (Color.site A.tape t i)) = (DNF.uniform _).avg f :=
  Color.marginal _ A.uniform _ _

theorem evaluates (t : Color.Random A.tape b m) (g : Score (Word n)) (x : Word n) :
    Color.calcGrid A.tape t (g.val ∘ Color.site A.tape t) x = (Color.run A.tape t g).val x :=
  Color.nonadaptive _ _ _ _

end Algorithm

namespace Reduction
variable {n D u b w : ℕ} {M ξ H : ℝ} {p q : Rate} {P : Word n → ℝ}

def line (n k l : ℕ) : Algorithm n :=
  ⟨_,Naming.tape n k l,Naming.uniform n k l⟩

theorem lengths (hd : 2 ≤ D) (hu : 64*D ≤ u) :
    D ≤ lengthBound D u ∧ lengthBound D u + 1 ≤ 2^(3*u+1) := by
  have h1 : D ≤ u := by omega
  refine ⟨h1.trans (Nat.le_mul_of_pos_left _ (by positivity)),?_⟩
  have h : lengthBound D u ≤ 2^(3*u) := by
    refine (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := u)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  have : 0 < 2^(3*u) := by positivity
  omega

structure Setup (p q : Rate) (w D u b : ℕ) [NeZero b] : Prop where
  width : 2 ≤ D
  top : D ≤ w
  room : 64*D ≤ u
  pos : 0 < q.val
  limit : 64*q.val*w ≤ D
  product : p.times q = Color.rate b

variable [NeZero b]
def machine (n k u : ℕ) := line n k (3*u+1)
def padding (u : ℕ) := 2^(3*u+1)
instance (u : ℕ) : NeZero (padding u) := ⟨by unfold padding; positivity⟩

def program (n b u k : ℕ) [NeZero b] :=
  (machine n k u).reconstruct b (padding u)

private theorem smaller (u : ℕ) : Local.tol (3*u+1) = tolerance u/2 := by
  rw [Local.tol,tolerance,pow_succ,div_mul_eq_div_div]

private theorem allowance (b u : ℕ) [NeZero b] {A E H : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) :
    b*(Local.tol (3*u+1)*A + 2*E + 2*H*Local.tol (3*u+1)) + H*(1/padding u) ≤
    b*(tolerance u*A + 2*E + 2*H*tolerance u) := by
  have e : 1/(padding u:ℝ) = Local.tol (3*u+1) := by simp [padding,Local.tol]
  have pos : 0 ≤ tolerance u := by unfold tolerance; positivity
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  rw [e,smaller]
  linarith [mul_nonneg (Nat.cast_nonneg b) (mul_nonneg pos ha),
    le_mul_of_one_le_left (mul_nonneg hh pos) hb,mul_nonneg hh pos]

theorem random_reconstruction {k : ℕ} {Q : (Word n → ℝ) → Prop} (s : Setup p q w D u b)
    (sub : Substitution D u Q) (ok : Matches (Naming.tape n k (3*u+1)) Q (Local.tol (3*u+1)))
    (h : OnLines p (Narrow (w+1)) P M ξ)
    (hh : 0 ≤ H) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n)) :
    (program n b u k).avg (fun F => |corr P (g.val-(F g).val)|) ≤
      rho b u M ξ H := by
  have hM : 0 ≤ M := by
    obtain ⟨r,hr,_⟩ := h
    exact (Law.ge _ fun _ => Law.ge _ fun _ => Rep.weight_nonneg _).trans hr
  have repr := on_lines s.width sub s.top s.pos s.limit h
  rw [s.product] at repr
  exact (Color.grid _ ok repr hh (Local.tol_pos _).le hp g (padding u)).trans
    ((allowance b u (by positivity) hh).trans (grid_error u M ξ H))

theorem reconstruction_with {k : ℕ} {Q : (Word n → ℝ) → Prop} (s : Setup p q w D u b)
    (sub : Substitution D u Q) (ok : Matches (Naming.tape n k (3*u+1)) Q (Local.tol (3*u+1)))
    (h : Before p w P M ξ)
    (hh : 0 ≤ H) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n)) :
    (program n b u k).avg (fun F => |corr P (g.val-(F g).val)|) ≤ rho b u M ξ H :=
  random_reconstruction s sub ok (Approx.lines h) hh hp g

theorem reconstruction (s : Setup p q w D u b) (h : Before p w P M ξ)
    (hh : 0 ≤ H) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n)) :
    (program n b u (lengthBound D u)).avg (fun F => |corr P (g.val-(F g).val)|) ≤
      rho b u M ξ H := by
  obtain ⟨hk,hl⟩ := lengths s.width s.room
  have hd : 1 ≤ D := le_trans (by decide : 1 ≤ 2) s.width
  have hu : 16*D ≤ u := by have := s.room; omega
  exact reconstruction_with s (fun _ => describe (Naming.canonical n D) hd hu)
    (Naming.descriptions hd hk hl) h hh hp g

theorem convex_with {k : ℕ} (hk : 1 ≤ k) (hl : k+1 ≤ 2^(3*u+1))
    (hm : 0 ≤ M) (hx : 0 ≤ ξ) (hh : 0 ≤ H)
    (g : Score (Word n)) (Φ : Potential) {a : ℝ} (ha : 0 ≤ a) :
    (program n b u k).avg
      (fun F => energy Φ a (F g).val - energy Φ a g.val) ≤ a*rho b u M ξ H := by
  have cal := Naming.self (n := n) hk hl
  refine (Color.convex _ cal (Local.tol_pos _).le g b (padding u) Φ ha).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (potential_error u hm hx hh) ha)
  have pos : 0 ≤ tolerance u := by unfold tolerance; positivity
  rw [smaller]
  linarith [mul_nonneg (mul_nonneg ha (Nat.cast_nonneg b)) pos]

theorem convex (s : Setup p q w D u b) (hm : 0 ≤ M) (hx : 0 ≤ ξ) (hh : 0 ≤ H)
    (g : Score (Word n)) (Φ : Potential) {a : ℝ} (ha : 0 ≤ a) :
    (program n b u (lengthBound D u)).avg
      (fun F => energy Φ a (F g).val - energy Φ a g.val) ≤ a*rho b u M ξ H := by
  obtain ⟨hk,hl⟩ := lengths s.width s.room
  exact convex_with ((le_trans (by decide : 1 ≤ 2) s.width).trans hk) hl hm hx hh g Φ ha

end Reduction
end DNF

import DNF.EmitBatch
import DNF.EmitLimits

/-! The predictor generator takes the seed and the answer string. Its
result is a finite expression with shared arrays, evaluated on the
ordinary input bits. No choices of circuits enter the generator. -/
namespace DNF
open Restriction Run
variable {n b m R E : ℕ} {δ : ℝ}

namespace Emit

structure Compiler (d : Run.Learner n) (space : ℕ → Prop) (visits : ℕ) where
  generate : Generator d
  correct : ∀ R, [Fact (4 ≤ R)] → space R → Outputs R d generate
  calls : ∀ z r, (generate z r).calls ≤ visits

theorem batch_calls (n q J a N C d f : ℕ) :
    C*(N+1)+1 ≤ Traversal.batch n q J a N C d f :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos f)).trans (Nat.le_add_left _ _)

theorem grid_calls (n b m J N G K : ℕ) (e : Engine) :
    J*(N+1)+1 ≤ Traversal.grids n b m J N G K e :=
  le_trans (batch_calls ..) (Nat.le_add_left _ _)

theorem room {e : Engine} (h : Traversal.Room n b m e.slots R (e.plan n)) :
    GridRoom R (e.lines n).width b m := by
  rw [← e.length]
  exact ⟨h.length,h.positive,h.grid,h.directions,h.padding⟩

end Emit

namespace Run.Program

def compiler (n : ℕ) (p : Program) (h : p.Valid) :
    Emit.Compiler (p.execute n) (fun R => p.Space n R) (p.visits n) := by
  cases p with
  | one e b m J N =>
    obtain ⟨hb,hj⟩ := h
    rw [execute,single,positive_eq,positive_eq]
    refine ⟨Emit.one _ (Emit.engine n e) _ _,?_,fun _ _ => Emit.grid_calls n b m J N 1 1 e⟩
    intro R hr room
    exact Emit.one_ok (Emit.engine_ok room) (Emit.room room) room.dimension N
  | several e b m L B J N =>
    obtain ⟨hb,hm,hl,hd,hj⟩ := h
    rw [execute,multi,positive_eq,positive_eq,positive_eq,positive_eq,positive_eq]
    refine ⟨Emit.several _ (Emit.engine n e) _ _ _ _,?_,
      fun _ _ => Emit.grid_calls n b m J N (L^2) (L^2) e⟩
    intro R hr room
    obtain ⟨h,a,d⟩ := room
    exact Emit.several_ok (Emit.engine_ok h) (Emit.room h) h.dimension a d N
  | short signed r ε δ =>
    refine ⟨Emit.proper (plan n r (ε/4)) signed r (Schedule.searches (ε/4) (1/8))
      (Schedule.up (32/ε)) (Schedule.trials δ) _,?_,?_⟩
    · intro R hr room
      exact Emit.proper_ok room _ _ _ _ _ _ _
    · intro z r'
      simp only [Emit.Pool.calls,Emit.proper,Emit.train,Emit.Pool.make,Numbered.count,
        Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Fintype.card_fin,Keys,Word,
        Fintype.card_fun,visits,Traversal.short]
      exact Emit.batch_calls ..

def candidates (n : ℕ) (p : Program) (h : p.Valid) : Emit.Generator (p.execute n) :=
  (p.compiler n h).generate

def emit (n : ℕ) (p : Program) (h : p.Valid) (z : Word (p.execute n).coins)
    (r : Word (p.execute n).queries) := (p.candidates n h z r).winner

def Delivered (n : ℕ) (p : Program) (h : p.Valid) (limit : ℕ) :=
  let d := p.execute n
  ∀ z r, let e := p.emit n h z r
         (p.candidates n h z r).Within limit ∧ e.size ≤ limit ∧ ∀ x : Word n,
           (e.predict x).1 = (d.prepare z).2 r x ∧ (e.predict x).2 ≤ e.size

set_option exponentiation.threshold 512 in
theorem deliver {p : Program} [Fact (4 ≤ R)] {t : ℕ} (valid : p.Valid)
    (budget : Budget n R p) (size : R^512 ≤ t) : p.Delivered n valid t := by
  intro z r e
  let f := p.compiler n valid
  obtain ⟨a,g⟩ := f.correct R budget.space z r
  have l : R^102 ≤ R^512 :=
    Nat.pow_le_pow_right (by have := Fact.out (p := 4 ≤ R); omega) (by decide)
  have hn : n ≤ R := by
    have h := budget.space
    cases p with
    | one => rw [Space] at h; exact h.dimension
    | several => rw [Space] at h; exact h.1.dimension
    | short => exact h
  exact ⟨(f.generate z r).within a hn ((f.calls z r).trans budget.scans) size,
    (g (fun _ => false)).2.trans (l.trans size),fun x => Emit.Code.predict_ok (g x).1⟩

set_option exponentiation.threshold 512 in
theorem delivery {p : Program} (valid : p.Valid) (budget : Budget n (Arithmetic.bound n E δ) p) :
    p.Delivered n valid (Cost.allowance n E δ) :=
  deliver valid budget ((Cost.grow (Cost.power (le_refl _) 512)
    (by omega : (240*E+16*Cost.dim n+Cost.conf δ)*512 ≤
      512*(240*E+16*Cost.dim n+Cost.conf δ)+64)).trans (Cost.envelope n E δ))

end Run.Program
end DNF

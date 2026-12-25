import DNF.Verified

/-! Risk statements for the law on the actual finite programs returned
by training. A code certificate is valid on every prediction input and
on every training transcript, including transcripts of probability zero. -/
noncomputable section
namespace DNF
open Restriction Circuit Run
variable {Y : Type} {n q t E : ℕ} {ε δ : ℝ} {p : Run.Program} {lab : Y → Score (Word n)}

def Emit.Code.model (n : ℕ) (e : Emit.Code) : Hyp (Word n) :=
  hypothesis fun x => (e.predict x).1

def Run.Program.output (n : ℕ) (p : Program) (v : p.Valid) (y : Score (Word n)) : Law Emit.Code :=
  (uniform _).bind fun z => (Oracle.oracle y (((p.execute n).prepare z).1)).map (p.emit n v z)

def Emit.Code.Certified (n t : ℕ) (e : Emit.Code) :=
  e.size ≤ t ∧ ∃ cap ≤ t, ∃ g ≤ t, ∃ d : Stored.Program (Fin n) g,
    ∀ x : Word n, (e.predict x).2 ≤ e.size ∧
      e.checked cap (Input x) = some (bit (e.predict x).1) ∧
      (d.eval x).1 = (e.predict x).1 ∧ (d.eval x).2 ≤ (3*t+1)*(t+1)

namespace Verified

theorem Access.predictor (h : Access p q t lab) (z : Word (p.execute n).coins)
    (r : Word (p.execute n).queries) :
    let e := p.emit n h.1 z r
    e.Certified n t ∧ ∀ x : Word n, (e.predict x).1 = ((p.execute n).prepare z).2 r x := by
  let u := p.candidates n h.1 z r
  obtain ⟨⟨⟨g,lim,all⟩,cap,small,safe,_⟩,size,correct⟩ := h.emitted z r
  obtain ⟨d,hd⟩ := all u.index
  have le : g ≤ t := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans lim
  refine ⟨⟨size,cap,small,g,le,Stored.store d,fun x =>
    ⟨(correct x).2,(safe u.index).2 x,?_,?_⟩⟩,fun x => (correct x).1⟩
  · rw [((Stored.store d).correct x).1,Stored.load_store]
    exact hd x
  · exact ((Stored.store d).correct x).2.trans (Nat.mul_le_mul
      (Nat.succ_le_succ (Nat.mul_le_mul_left 3 le)) (Nat.succ_le_succ le))

theorem Access.output (h : Access p q t lab) (y : Score (Word n)) :
    (p.output n h.1 y).Supports (Emit.Code.Certified n t) ∧
      (p.output n h.1 y).map (Emit.Code.model n) = (p.execute n).train y := by
  constructor
  · intro f g eq
    simp only [Run.Program.output,Law.avg_bind,Law.avg_map]
    exact Law.congr _ fun z => Law.congr _ fun r => eq _ (h.predictor z r).1
  · apply Law.same
    intro f
    simp only [Run.Program.output,Learner.train,Law.avg_bind,Law.avg_map,Function.comp_apply]
    exact Law.congr _ fun z => Law.congr _ fun r =>
      congrArg f (congrArg hypothesis (funext (h.predictor z r).2))

theorem Competitive.output {C : Pred n → Prop} (h : Competitive p C q E ε δ)
    (y : Score (Word n)) :
    (p.output n h.1.1 y).prob (fun e => ∃ f, C f ∧
      risk y.val (Circuit.signed f) + ε < risk y.val (e.model n).val) ≤ δ := by
  have a := h.2 y
  rw [← (h.1.output y).2] at a
  exact a

theorem Learns.output {C : Hyp (Word n) → Prop} (h : Learns p C q E ε δ)
    (Y : Hyp (Word n)) (hy : C Y) :
    (p.output n h.1.1 (Threshold.label Y)).prob (fun e => ε < risk Y.val (e.model n).val) ≤ δ := by
  have a := h.2 Y hy
  rw [← (h.1.output (Threshold.label Y)).2] at a
  exact a

end Verified
end DNF

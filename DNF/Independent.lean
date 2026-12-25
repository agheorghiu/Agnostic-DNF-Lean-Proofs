import DNF.Oracle
import DNF.Reconstruction

/-! Interchanging finite independent draws, including tapes whose carrier
type itself contains functions with real values. -/
noncomputable section
namespace DNF
namespace Law
variable {X Y Z : Type} {μ : Law X}

theorem Commutable.map (h : μ.Commutable) (f : X → Y) : (μ.map f).Commutable := by
  intro Z ν g
  exact h ν (fun x => g (f x))

theorem Commutable.bind (h : μ.Commutable) {f : X → Law Y}
    (k : ∀ x, (f x).Commutable) : (μ.bind f).Commutable := by
  intro Z ν g
  simp only [avg_bind]
  exact (μ.congr (fun x => k x ν g)).trans (h ν _)

def sequence (k : X → Law Y) : ∀ {n}, (Fin n → X) → Law (Fin n → Y)
  | 0,_ => point Fin.elim0
  | _+1,v => (k (v 0)).bind fun y =>
    (sequence k (Fin.tail v)).map fun a => Fin.cons (α := fun _ => Y) y a

theorem separate (h : μ.Commutable) {k : X → Law Y} (n : ℕ) :
    (μ.bind k).iid n = (μ.iid n).bind (sequence k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply same
    intro f
    rw [iid,ih,iid]
    simp only [avg_bind,avg_map,sequence,Fin.cons_zero,Fin.tail_cons]
    apply μ.congr
    intro x
    exact (iid_comm h n (k x) (fun a y =>
      (sequence k a).avg (fun v => f (Fin.cons y v)))).symm

end Law

namespace Oracle
open Color Restriction Cartesian
variable {n b m : ℕ} {A : Algorithm n}

theorem line_comm (n k l : ℕ) : (Naming.tape n k l).Commutable := by
  unfold Naming.tape Local.line Update.Search.solve Update.Search.program
  apply Law.Commutable.map
  apply Law.iid_comm
  unfold Update.Search.sample
  apply Law.Commutable.bind
  · apply Law.finite_comm
  intro _
  apply Law.Commutable.map
  apply Law.finite_comm

theorem draw_comm (h : A.tape.Commutable) (s : List (Fin b)) :
    (draw (rows A.tape) s).Commutable := by
  induction s with
  | nil => intro Z ν f; rfl
  | cons i s ih =>
    rw [draw]
    exact ih.bind (fun _ => h.map _)

theorem tape_comm [NeZero b] (h : A.tape.Commutable) : (tapes A.tape b m).Commutable := by
  unfold tapes
  apply Law.Commutable.bind (Law.finite_comm _)
  intro c
  apply Law.Commutable.bind (draw_comm h _)
  intro t
  apply Law.Commutable.map (Law.finite_comm _)

theorem validation_first {X : Type} [Fintype X] [Nonempty X] (y : Score X) (N : ℕ) :
    (examples y).iid N = ((uniform X).iid N).bind (Law.sequence fun x =>
      (Law.weighted _ (labelWeight_pos y x) (labelWeight_sum y x)).map (Prod.mk x)) :=
  Law.separate (Law.finite_comm _) _

end Oracle
end DNF

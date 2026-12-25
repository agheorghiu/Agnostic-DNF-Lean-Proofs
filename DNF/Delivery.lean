import DNF.Netlist
import DNF.Transcript
import DNF.Budgets

/-! A query array and one circuit are selected by the learner's coins
before any oracle replies. Training then substitutes the replies as
constants. The delivered circuit has only `n` inputs. -/
namespace DNF
open Restriction Boolean
variable {n q b g J K N : ℕ} {I X V Y : Type}

abbrev Layout (n q g : ℕ) := (Fin q → Word n) × Netlist (Fin q ⊕ Fin n) g
abbrev Learner (n q b g : ℕ) := Word b → Layout n q g

def deliver (p : Netlist (Fin q ⊕ Fin n) g) (r : Word q) : Netlist (Fin n) g :=
  p.specialize (Sum.elim (Sum.inr ∘ r) Sum.inl)

theorem deliver_correct (p : Netlist (Fin q ⊕ Fin n) g) (r : Word q) (x : Word n) :
    (deliver p r).eval x = p.eval (Sum.elim r x) := by
  rw [deliver,Netlist.specialize_eval]
  exact congrArg p.eval (funext fun i => by cases i <;> rfl)

noncomputable section

def computed (p : Netlist (Fin n) g) : Hyp (Word n) :=
  ⟨fun x => signOf (p.eval x),fun x => by cases h : p.eval x <;> simp [signOf,h]⟩

def query (p : Layout n q g) (y : Score (Word n)) :=
  (Oracle.oracle y p.1).map fun r => computed (deliver p.2 r)

def Implements (q b g : ℕ) (label : Y → Score (Word n)) (μ : Y → Law (Hyp (Word n))) :=
  ∃ A : Learner n q b g,
    (∀ i f, (uniform _).avg (fun z => f ((A z).1 i)) = (uniform _).avg f) ∧
    ∀ y, (uniform _).bind (fun z => query (A z) (label y)) = μ y

namespace Oracle
open Classical
variable [Fintype I] (a : X → I → Word n) (t : Fin J → X)

abbrev Ports (K N : ℕ) := (Σ i : Fin J, Fin K × points a (t i)) ⊕ Fin N ⊕ Fin n
abbrev Raw (K N : ℕ) := (∀ i, Replies a K (t i)) × (Fin N → Bool) × Word n

def data (x : Raw a t K N) : Ports a t K N → ℝ :=
  Sum.elim (fun i => (x.1 i.1 i.2.1).val i.2.2)
    (Sum.elim (fun i => signOf (x.2.1 i)) (Arithmetic.inputs x.2.2))

def route [Numbered I] (e : Fin q ≃ Positions I J K N) : Ports a t K N → Fin q ⊕ Fin n :=
  Sum.elim (fun i => .inl (e.symm (.inl (i.1,i.2.1,index a (t i.1) i.2.2))))
    (Sum.elim (fun i => .inl (e.symm (.inr i))) Sum.inr)

def result (fit : ∀ x, Replies a K x → V)
    (out : (Fin J → V) → (Fin N → Word n × Bool) → Hyp (Word n))
    (u : Fin N → Word n) (x : Raw a t K N) :=
  out (fun i => fit (t i) (x.1 i)) (fun j => (u j,x.2.1 j))

theorem rewire [Numbered I] (fit : ∀ x, Replies a K x → V)
    (out : (Fin J → V) → (Fin N → Word n × Bool) → Hyp (Word n))
    (u : Fin N → Word n) (e : Fin q ≃ Positions I J K N)
    (c : Makes (sources (data a t)) g (fun T => Bit T (fun x : Raw a t K N =>
      (result a t fit out u x).val x.2.2 = 1))) :
    ∃ p : Netlist (Fin q ⊕ Fin n) g, ∀ y : Score (Word n),
      query (site a t u ∘ e,p) y =
      (Law.sequence (fun x => ((labels (view (points a x) y)).iid K).map (fit x)) t).bind
        fun v => (Law.sequence (Arithmetic.Plan.labelAt y) u).map (out v) := by
  let v (x : Raw a t K N) := fun i => decide (data a t x i = 1)
  have h : inputWires v = sources (data a t) := by
    unfold inputWires v sources
    simp
  rw [← h] at c
  obtain ⟨p,hp⟩ := netlist v c
  let σ : Ports a t K N → (Fin q ⊕ Fin n) ⊕ Bool := Sum.inl ∘ route a t e
  refine ⟨p.specialize σ,fun y => ?_⟩
  rw [← independent,query]
  dsimp only
  rw [← transcript a t u y e]
  apply Law.same; intro f
  simp only [Law.avg_map]
  apply Law.congr; intro s
  apply congrArg f
  apply Subtype.ext; funext z
  let x : Raw a t K N := (fun i => dedup a (t i) (s.1 i),s.2,z)
  have wiring : Sum.elim (Sum.elim (answersAt s ∘ e) z) id ∘ σ = v x := by
    funext i
    rcases i with ⟨i,j,k⟩|i|i
    · simp only [σ,Function.comp_apply,route,Sum.elim_inl,Equiv.apply_symm_apply]
      rfl
    · cases h : s.2 i <;> norm_num [σ,route,answersAt,v,x,data,h,signOf]
    · cases h : z i <;> simp [σ,route,answersAt,v,x,data,h,Arithmetic.inputs]
  change signOf ((deliver _ _).eval z) = (result a t fit out u x).val z
  rw [deliver_correct,Netlist.specialize_eval,wiring]
  have eq : p.eval (v x) = true ↔ (result a t fit out u x).val z = 1 := hp x
  rcases (result a t fit out u x).property z with r|r <;> norm_num [signOf,eq,r]

end Oracle
end
end DNF

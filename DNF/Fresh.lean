import DNF.Protocols

/-! One independent oracle response per position, even at repeated
addresses. We prove that retaining one column per distinct point gives
exactly the response law used by the learner. -/
noncomputable section
open Finset Classical
namespace DNF
variable {X Y Z I V : Type} {n J K N : ℕ}

theorem Law.sequence_map (k : X → Law Y) (f : X → Y → Z) (t : Fin J → X) :
    Law.sequence (fun x => (k x).map (f x)) t =
    (Law.sequence k t).map (fun v i => f (t i) (v i)) := by
  induction J with
  | zero =>
    exact Law.same fun u => congrArg u (funext fun i => Fin.elim0 i)
  | succ J ih =>
    rw [Law.sequence,ih,Law.sequence]
    apply Law.same; intro u
    simp only [Law.avg_bind,Law.avg_map]
    apply Law.congr; intro x
    apply Law.congr; intro v
    apply congrArg u
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

namespace Oracle

def pull (u : I → X) (y : Score X) : Score I := ⟨y.val ∘ u,fun _ => y.property _⟩
def pick (u : I → X) (v : Hyp X) : Hyp I := ⟨v.val ∘ u,fun _ => v.property _⟩

theorem labels_equiv [Fintype I] [Fintype X] (e : I ≃ X) (y : Score X) :
    labels (pull e y) = (labels y).map (pick e) := by
  let E : (X → Bool) ≃ (I → Bool) := Equiv.arrowCongr e.symm (Equiv.refl _)
  apply Law.same; intro f
  simp only [labels,Law.avg_map,Law.products,Law.weighted]
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro v _
  rw [← e.prod_comp (fun i => labelWeight y i (v i))]
  rfl

theorem labels_injective [Fintype I] [Fintype X] {u : I → X} (hu : Function.Injective u)
    (y : Score X) : labels (pull u y) = (labels y).map (pick u) := by
  let S := univ.image u
  let e : I ≃ S := Equiv.ofBijective (fun i => ⟨u i,mem_image_of_mem u (mem_univ _)⟩)
    ⟨fun i j eq => hu (congrArg Subtype.val eq),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩⟩
  change labels (pull e (view S y)) = _
  rw [labels_equiv,labels_view]; rfl

open Restriction
variable [Fintype I] (a : X → I → Word n)

def points (x : X) := univ.image (a x)
variable [Numbered I]
def index (x : X) (i : points a x) : I :=
  letI : Nonempty I := ⟨(mem_image.mp i.property).choose⟩
  best (fun j => event (a x j ≠ i.val))

theorem index_spec (x : X) (i : points a x) : a x (index a x i) = i.val := by
  obtain ⟨j,_,e⟩ := mem_image.mp i.property
  letI : Nonempty I := ⟨j⟩
  have h : event (a x (index a x i) ≠ i.val) ≤ event (a x j ≠ i.val) :=
    best_le (fun j => event (a x j ≠ i.val)) j
  by_contra bad
  rw [event_true bad,event_false (not_not.mpr e)] at h
  norm_num at h

theorem injective (x : X) : Function.Injective (index a x) := by
  intro i j e
  exact Subtype.ext ((index_spec a x i).symm.trans ((congrArg (a x) e).trans (index_spec a x j)))

abbrev Replies (K : ℕ) (x : X) := Fin K → Hyp (points a x)
def dedup (x : X) (r : Fin K → Hyp I) : Replies a K x :=
  pick (index a x) ∘ r

def fresh (y : Score (Word n)) (K : ℕ) (x : X) :=
  (labels (pull (a x) y)).iid K

theorem discard (y : Score (Word n)) (x : X) (K : ℕ) :
    (labels (view (points a x) y)).iid K = (fresh a y K x).map (dedup a x) := by
  have e : view (points a x) y = pull (index a x) (pull (a x) y) := by
    apply Subtype.ext; funext i; simp [pull,view,index_spec]
  rw [e,labels_injective (injective a x)]
  exact Law.same fun f => Law.map_iid _ _ K f

abbrev Positions (I : Type) (J K N : ℕ) := (Fin J × Fin K × I) ⊕ Fin N
abbrev Samples (I : Type) (J K N : ℕ) := (Fin J → Fin K → Hyp I) × (Fin N → Bool)

def site (t : Fin J → X) (u : Fin N → Word n) : Positions I J K N → Word n :=
  Sum.elim (fun i => a (t i.1) i.2.2) u

def answersAt (s : Samples I J K N) : Positions I J K N → Bool :=
  Sum.elim (fun i => decide ((s.1 i.1 i.2.1).val i.2.2 = 1)) s.2

def observe (y : Score (Word n)) (K : ℕ) (t : Fin J → X) (u : Fin N → Word n) :
    Law (Samples I J K N) :=
  (Law.sequence (fresh a y K) t).bind fun r =>
    (Law.sequence (fun x => Law.weighted _ (labelWeight_pos y x) (labelWeight_sum y x)) u).map
      (Prod.mk r)

def process (fit : ∀ x, Replies a K x → V)
    (out : (Fin J → V) → (Fin N → Word n × Bool) → Y)
    (t : Fin J → X) (u : Fin N → Word n) (s : Samples I J K N) :=
  out (fun i => fit (t i) (dedup a (t i) (s.1 i))) (fun i => (u i,s.2 i))

theorem independent (fit : ∀ x, Replies a K x → V)
    (out : (Fin J → V) → (Fin N → Word n × Bool) → Y)
    (y : Score (Word n)) (t : Fin J → X) (u : Fin N → Word n) :
    (observe a y K t u).map (process a fit out t u) =
      (Law.sequence (fun x => ((labels (view (points a x) y)).iid K).map (fit x)) t).bind
        fun v => (Law.sequence (Arithmetic.Plan.labelAt y) u).map (out v) := by
  have e : (fun x => ((labels (view (points a x) y)).iid K).map (fit x)) =
      fun x => (fresh a y K x).map (fun s => fit x (dedup a x s)) := by
    funext x; rw [discard]; rfl
  rw [e,Law.sequence_map]
  have v := Law.sequence_map (fun x => Law.weighted _ (labelWeight_pos y x)
    (labelWeight_sum y x)) (fun x b => (x,b)) u
  change Law.sequence (Arithmetic.Plan.labelAt y) u = _ at v
  rw [v]; rfl

omit [Numbered I] in
theorem count : Fintype.card (Positions I J K N) = J*(Fintype.card I*K)+N := by
  simp [Positions,mul_comm (Fintype.card I)]

end Oracle
end DNF

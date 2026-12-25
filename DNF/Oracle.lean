import DNF.Local

/-! Deferred sampling of a label table. `answers` uses only the sites
of a fixed batch; its law agrees with a full independent table on every
statistic depending only on that batch. Duplicate positions share the
first occurrence's samples. -/
noncomputable section
open Finset
namespace DNF
variable {X Y Z : Type} {L : ℕ}

namespace Law

theorem same {μ ν : Law X} (h : ∀ f, μ.avg f = ν.avg f) : μ = ν := by
  cases μ; cases ν
  simp only [mk.injEq]
  exact funext h

theorem map_iid (μ : Law X) (f : X → Y) (n : ℕ) (v : (Fin n → Y) → ℝ) :
    ((μ.map f).iid n).avg v = (μ.iid n).avg (fun a => v (f ∘ a)) := by
  induction n with
  | zero =>
    simp only [iid,avg_point]
    exact congrArg v (funext fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [iid,avg_bind,avg_map,ih]
    apply μ.congr
    intro x
    apply Law.congr
    intro a
    apply congrArg v
    funext i
    cases i using Fin.cases <;> simp

def Supports (μ : Law X) (p : X → Prop) :=
  ∀ f g : X → ℝ, (∀ x, p x → f x = g x) → μ.avg f = μ.avg g

theorem iid_support {μ : Law X} {p : X → Prop} (h : μ.Supports p) (n : ℕ) :
    (μ.iid n).Supports (fun a => ∀ i, p (a i)) := by
  induction n with
  | zero => exact fun _ _ e => e _ fun i => Fin.elim0 i
  | succ n ih =>
    intro f g e
    simp only [iid,avg_bind,avg_map]
    apply h; intro x hx
    apply ih; intro a ha
    apply e
    intro i
    cases i using Fin.cases <;> simp [hx,ha]

def Commutable (μ : Law X) := ∀ {Y : Type} (ν : Law Y) (f : X → Y → ℝ),
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y))

theorem finite_comm [Fintype X] (μ : Law X) : μ.Commutable := by
  intro Y ν f
  simp only [μ.atoms,ν.sum,ν.scale]

theorem iid_comm {μ : Law X} (h : μ.Commutable) (n : ℕ) : (μ.iid n).Commutable := by
  induction n with
  | zero => intro Y ν f; rfl
  | succ n ih =>
    intro Y ν f
    simp only [iid,avg_bind,avg_map]
    refine Eq.trans (μ.congr (fun x => ih ν (fun a => f (Fin.cons x a)))) ?_
    exact h ν _

end Law

namespace Oracle
variable [Fintype X] (y : Score X)

def view (S : Finset X) (v : Score X) : Score S :=
  ⟨fun x => v.val x,fun x => v.property x⟩
def restrictHyp (S : Finset X) (v : Hyp X) : Hyp S :=
  ⟨fun x => v.val x,fun x => v.property x⟩

theorem labels_view (S : Finset X) :
    labels (view S y) = (labels y).map (restrictHyp S) := by
  classical
  let p := fun x => x ∈ S
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  let w := labelWeight y
  have h (F : (S → Bool) → ℝ) :
      (∑ a : S → Bool, (∏ i, w i.val (a i)) * F a) =
        ∑ a : X → Bool, (∏ i, w i (a i)) * F (e a).1 := by
    rw [← e.symm.sum_comp,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    have z (b : {x // ¬p x} → Bool) :
        (∏ i, w i (e.symm (a,b) i)) =
          (∏ i : S, w i.val (a i)) * ∏ i : {x // ¬p x}, w i.val (b i) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype p]
      congr 1
      · apply prod_congr (by ext i; simp; exact mem_attach _ _)
        intro i _
        simp only [e,Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos (show p i.val from i.property)]
      · exact prod_congr rfl fun i _ => by
          simp only [e,Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg i.property]
    simp only [z,Equiv.apply_symm_apply,← sum_mul,← mul_sum]
    have one : (∑ b : {x // ¬p x} → Bool, ∏ i, w i.val (b i)) = 1 := by
      rw [← Fintype.prod_sum (fun i : {x // ¬p x} => w i.val)]
      simp only [w,labelWeight_sum,prod_const_one]
    rw [one,mul_one]
  apply Law.same
  intro f
  have b := h (fun a => f ⟨fun x => signOf (a x),fun x => by dsimp [signOf]; split <;> simp⟩)
  simp only [labels,Law.avg_map,Law.products,Law.weighted]
  convert b using 1
  apply sum_congr (by ext; simp)
  intro a _
  congr 1

theorem table_view (S : Finset X) (L : ℕ) [NeZero L] :
    table (view S y) L = (table y L).map (view S) := by
  apply Law.same
  intro f
  rw [table,labels_view,Law.avg_map,Law.map_iid]
  rfl

open Classical in
def fill (S : Finset X) (v : Score S) : Score X :=
  ⟨fun x => if h : x ∈ S then v.val ⟨x,h⟩ else 0,fun x => by
    dsimp only
    split
    · exact v.property _
    · simp⟩

def answers (S : Finset X) (L : ℕ) [NeZero L] :=
  (table (view S y) L).map (fill S)

theorem defer (S : Finset X) (L : ℕ) [NeZero L] (F : Score X → ℝ)
    (h : ∀ v u : Score X, (∀ x ∈ S, v.val x = u.val x) → F v = F u) :
    (answers y S L).avg F = (table y L).avg F := by
  classical
  rw [answers,table_view,Law.avg_map,Law.avg_map]
  exact Law.congr _ fun v => h _ v fun x hx => by simp [fill,hx,view]

theorem table_comm (L : ℕ) [NeZero L] : (table y L).Commutable := by
  have h : (labels y).Commutable := by
    classical
    intro Y ν f
    unfold labels
    simp only [Law.avg_map]
    exact Law.finite_comm _ ν _
  intro Y ν f
  unfold table
  simp only [Law.avg_map]
  exact Law.iid_comm h _ ν _

theorem validation [Nonempty X] (F : X → ℝ) : (examples y).avg (fun z => F z.1) = (uniform X).avg F := by
  simp [examples,Law.const]

end Oracle
end DNF

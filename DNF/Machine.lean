import DNF.Registers

/-! Eliminate the vector operations and sharing binders in `Build`.
Each instruction adds a rational to the register file. One program works
on all admissible inputs. Every intermediate result, including partial sums
and products, has polynomially bounded numerator and denominator lengths. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
variable {X I J : Type} {S : Set (X → ℝ)} {f g : X → ℝ} {a b d R : ℕ}
variable (v : X → I → ℚ)
abbrev Memory (X : Type) := X → List ℚ

def values (m : Memory X) : Set (X → ℝ) :=
  Set.range (fun i x => (read (v x) (m x) i : ℝ))
def next (m : Memory X) (p : List (Instruction I)) : Memory X :=
  fun x => run (v x) (m x) p

theorem append (m : Memory X) (p q : List (Instruction I)) :
    next v m (p++q) = next v (next v m p) q := by
  funext x; simp [next,run]

theorem keep (m : Memory X) (p : List (Instruction I)) :
    values v m ⊆ values v (next v m p) := by
  induction p generalizing m with
  | nil => exact Set.Subset.refl _
  | cons i p ih =>
    refine Set.Subset.trans ?_ (ih (next v m [i]))
    rintro _ ⟨j,rfl⟩
    cases j with
    | inl j => exact ⟨.inl j,rfl⟩
    | inr j => exact ⟨.inr (j+1),rfl⟩

def Safe (l : ℕ) (m : Memory X) := ∀ x, ∀ z ∈ m x, Sized l z

def Preserves (d a : ℕ) (m : Memory X) (p : List (Instruction I)) :=
  ∀ l, width d a ≤ l → Safe l m → Safe l (next v m p)

structure Compute (d : ℕ) (S : Set (X → ℝ)) (f : X → ℝ) (a : ℕ) : Prop where
  small : ∀ x, Fits (width d a) (f x)
  emits : ∀ m : Memory X, S ⊆ values v m →
    ∃ p : List (Instruction I), p.length ≤ a ∧ f ∈ values v (next v m p) ∧ Preserves v d a m p

namespace Compute
variable {v}

theorem push {m : Memory X} {i : Instruction I} {l : ℕ}
    (h : Safe l m) (k : ∀ x, Fits l (runGate (v x) (m x) i : ℝ)) :
    Safe l (next v m [i]) := by
  intro x z hz
  rcases List.mem_cons.mp hz with rfl|e
  · exact (k x).sized
  · exact h _ _ e

theorem const (c : ℝ) (hc : Fits d c) : Compute v d S (fun _ => c) 1 := by
  obtain ⟨q,rfl⟩ := hc.rational
  have le : d ≤ width d 1 := by unfold width; omega
  exact ⟨fun _ => hc.up le, fun _ _ =>
    ⟨[.lit q],le_rfl,⟨.inr 0,rfl⟩,fun _ h hm => push hm fun _ => hc.up (le.trans h)⟩⟩

theorem pad (h : Compute v d S f a) (le : a ≤ b) : Compute v d S f b := by
  refine ⟨fun x => (h.small x).up (width_mono le),?_⟩
  intro m sm
  obtain ⟨p,hp,e,w⟩ := h.emits m sm
  exact ⟨p,hp.trans le,e,fun _ k => w _ ((width_mono le).trans k)⟩

theorem unary {op} (o : Unary op) (h : Compute v d S f a) :
    Compute v d S (fun x => op (f x)) (a+1) := by
  have le := width_mono (d := d) (Nat.le_succ a)
  have bound (x) := (o.fits (h.small x)).up le
  refine ⟨bound,?_⟩
  intro m sm
  obtain ⟨p,hp,⟨i,e⟩,w⟩ := h.emits m sm
  obtain ⟨code,ok⟩ := o.code
  let ins : Instruction I := .gate code i i
  have eq (x) : (runGate (v x) (next v m p x) ins : ℝ) = op (f x) :=
    (ok _).trans (congrArg op (congrFun e x))
  refine ⟨p++[ins],by simpa using hp,?_,?_⟩
  · rw [append]; exact ⟨.inr 0,funext eq⟩
  · intro l hl hm
    rw [append]
    exact push (w l (le.trans hl) hm) fun x => by rw [eq]; exact (bound x).up hl

theorem binary {op} (o : Binary op) (h : Compute v d S f a) (k : Compute v d S g b) :
    Compute v d S (fun x => op (f x) (g x)) (a+b+1) := by
  have bound (x) := (o.fits (h.small x) (k.small x)).up (width_join d a b).le
  refine ⟨bound,?_⟩
  intro m sm
  obtain ⟨p,hp,e,hp'⟩ := h.emits m sm
  obtain ⟨q,hq,⟨j,ej⟩,hq'⟩ := k.emits _ (sm.trans (keep v m p))
  obtain ⟨i,ei⟩ := keep v _ q e
  obtain ⟨code,ok⟩ := o.code
  let ins : Instruction I := .gate code i j
  have eq (x) : (runGate (v x) (next v (next v m p) q x) ins : ℝ) = op (f x) (g x) :=
    (ok _ _).trans (congrArg₂ op (congrFun ei x) (congrFun ej x))
  refine ⟨p++q++[ins],by simp; omega,?_,?_⟩
  · rw [append,append]; exact ⟨.inr 0,funext eq⟩
  · intro l hl hm
    rw [append,append]
    have ha := hp' l ((width_mono (by omega : a ≤ a+b+1)).trans hl) hm
    have hb := hq' l ((width_mono (by omega : b ≤ a+b+1)).trans hl) ha
    exact push hb fun x => by rw [eq]; exact (bound x).up hl

theorem sum (s : Finset J) {u : J → X → ℝ} (h : ∀ j, Compute v d S (u j) a) :
    Compute v d S (fun x => ∑ j ∈ s, u j x) (s.card*(a+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S := S) (v := v) (d := d) 0 Fits.zero)
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_not_mem hi]
    exact (binary .add (h i) ih).pad (by rw [add_mul,one_mul]; omega)

theorem prod (s : Finset J) {u : J → X → ℝ} (h : ∀ j, Compute v d S (u j) a) :
    Compute v d S (fun x => ∏ j ∈ s, u j x) (s.card*(a+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (S := S) (v := v) (d := d) 1 Fits.one)
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_not_mem hi]
    exact (binary .mul (h i) ih).pad (by rw [add_mul,one_mul]; omega)

theorem array (s : Finset J) {u : J → X → ℝ} (h : ∀ j, Compute v d S (u j) a)
    (m : Memory X) (sm : S ⊆ values v m) :
    ∃ p : List (Instruction I), p.length ≤ s.card*a ∧ Preserves v d (s.card*a) m p ∧
      ∀ j ∈ s, u j ∈ values v (next v m p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun _ _ h => h,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,w,e⟩ := ih
    obtain ⟨q,hq,t,k⟩ := (h i).emits _ (sm.trans (keep v m p))
    rw [card_insert_of_not_mem hi,add_mul,one_mul]
    refine ⟨p++q,by rw [List.length_append]; omega,?_,?_⟩
    · intro l hl hm
      rw [append]
      exact k _ ((width_mono (Nat.le_add_left _ _)).trans hl)
        (w _ ((width_mono (Nat.le_add_right _ _)).trans hl) hm)
    rw [append]
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact t
    · exact keep v _ q (e _ h)

theorem store [Fintype J] {u : J → X → ℝ} (h : ∀ j, Compute v d S (u j) a)
    (k : Compute v d (S ∪ Set.range u) f b) : Compute v d S f (Fintype.card J*a+b) := by
  refine ⟨fun x => (k.small x).up (width_mono (Nat.le_add_left _ _)),?_⟩
  intro m sm
  obtain ⟨p,hp,w,e⟩ := array univ h m sm
  rw [card_univ] at hp w
  have sub : Set.range u ⊆ values v (next v m p) := by
    rintro _ ⟨i,rfl⟩; exact e i (mem_univ _)
  obtain ⟨q,hq,t,z⟩ := k.emits _ (Set.union_subset (sm.trans (keep v m p)) sub)
  refine ⟨p++q,by simpa using Nat.add_le_add hp hq,by rw [append]; exact t,?_⟩
  intro l hl hm
  rw [append]
  exact z _ ((width_mono (Nat.le_add_left _ _)).trans hl)
    (w _ ((width_mono (Nat.le_add_right _ _)).trans hl) hm)

end Compute

theorem Build.compute (h : Build R S f a) (hr : 16*R ≤ d)
    (hs : ∀ g ∈ S, ∀ x, Fits d (g x)) : Compute v d S f a := by
  induction h with
  | input h => exact ⟨by simpa [width] using hs _ h,fun _ sm => ⟨[],le_rfl,sm h,fun _ _ t => t⟩⟩
  | const c hc => exact Compute.const c (hc.up hr)
  | pad _ le ih => exact (ih hs).pad le
  | unary o _ ih => exact Compute.unary o (ih hs)
  | binary o _ _ ih ik => exact Compute.binary o (ih hs) (ik hs)
  | sum _ ih => exact Compute.sum univ fun i => ih i hs
  | prod _ ih => exact Compute.prod univ fun i => ih i hs
  | store _ _ prec _ ih ik =>
    apply Compute.store (fun i => ih i hs)
    apply ik
    rintro _ (h|⟨i,rfl⟩)
    · exact hs _ h
    · exact fun x => (prec i x).up hr

def Compiled (d a : ℕ) (f : X → ℝ) :=
  ∃ p : Program I, p.body.length ≤ a ∧ ∀ x, (p.eval (v x) : ℝ) = f x ∧
    ∀ z ∈ run (v x) [] p.body, Sized (width d a) z

theorem Build.compile (h : Build R (Set.range fun i x => (v x i : ℝ)) f a)
    (hr : 16*R ≤ d) (hs : ∀ i x, Fits d (v x i : ℝ)) : Compiled v d a f := by
  have sub : Set.range (fun i x => (v x i : ℝ)) ⊆ values v (fun _ => []) := by
    rintro _ ⟨i,rfl⟩; exact ⟨.inl i,rfl⟩
  have c := h.compute v hr (by rintro _ ⟨i,rfl⟩; exact hs i)
  obtain ⟨p,hp,⟨i,e⟩,w⟩ := c.emits _ sub
  exact ⟨⟨p,i⟩,hp,fun x => ⟨congrFun e x,w _ le_rfl (by simp [Safe]) x⟩⟩

end DNF.Arithmetic

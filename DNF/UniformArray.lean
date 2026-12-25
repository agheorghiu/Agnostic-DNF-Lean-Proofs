import DNF.UniformNum

/-! Bounded loops over changing index types. The body receives the old
state as data and is the same program at every iteration. -/
namespace DNF.Uniform
open Data
variable {X Y Z : Domain} {n : X → ℕ}

def Map.id (X : Domain) : Map X X := ⟨fun x => x,fun _ => rfl,.input _⟩

theorem Fast.up (h : Count X n) (v : ∀ x, (i : ℕ) → i ≤ n x → Data)
    (init : Fast X (fun x => v x 0 (Nat.zero_le _)))
    (step : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Fast Y (fun y => v (r y) (i y).val (i y).isLt.le) →
      Fast Y (fun y => v (r y) ((i y).val+1) (i y).isLt)) :
    Fast X (fun x => v x (n x) le_rfl) := by
  let w (x : X) (i : ℕ) := if l : i ≤ n x then v x i l else num 0
  apply (Fast.loop h w (init.eq fun x => by simp [w]) ?_).eq (fun x => by simp [w])
  intro Y r j c l a
  have t := step r (fun y => ⟨j y,l y⟩) c
    (a.eq fun y => dif_pos (l y).le)
  exact t.eq fun y => (dif_pos (l y)).symm

theorem Fast.down (h : Count X n) (v : ∀ x, (i : ℕ) → i ≤ n x → Data)
    (init : Fast X (fun x => v x (n x) le_rfl))
    (step : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Fast Y (fun y => v (r y) ((i y).val+1) (i y).isLt) →
      Fast Y (fun y => v (r y) (i y).val (i y).isLt.le)) :
    Fast X (fun x => v x 0 (Nat.zero_le _)) := by
  let w (x : X) (i : ℕ) (_ : i ≤ n x) := v x (n x-i) (Nat.sub_le ..)
  apply (Fast.up h w init ?_).eq (fun x => by simp [w])
  intro Y r j c a
  let i (y : Y) : Fin (n (r y)) := ⟨n (r y)-((j y).val+1),by have := (j y).isLt; omega⟩
  apply step r i ((h.onMap r).sub c.succ.big)
  apply a.eq
  intro y; unfold w i
  dsimp only; congr 1; have := (j y).isLt; omega

def array (n : ℕ) (v : Fin n → Data) := cells id (List.ofFn v)
def Tab (X : Domain) {n : X → ℕ} (v : ∀ x, Fin (n x) → Data) :=
  Fast X (fun x => array _ (v x))

variable {v : ∀ x, Fin (n x) → Data}

theorem Tab.onMap (h : Tab X v) (r : Map Y X) : Tab Y (fun y => v (r y)) :=
  Fast.onMap h r

theorem Tab.make (h : Count X n)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Fast Y (fun y => v (r y) (i y))) : Tab X v := by
  apply Fast.down h (fun x i _ => cells id ((List.ofFn (v x)).drop i))
  · apply Fast.zero.eq; intro x; simp [List.drop_eq_nil_of_le,cells]
  intro Y r i a prev
  apply ((g r i a).pair prev).eq
  intro y
  rw [List.drop_eq_getElem_cons (show (i y).val < (List.ofFn (v (r y))).length by simp)]
  simp [cells]

theorem Fast.get {A : X → Type} {f : ∀ x, A x → Data} {l : ∀ x, List (A x)}
    (h : Fast X (fun x => cells (f x) (l x))) (j : X → ℕ)
    (c : Count X j) (e : ∀ x, j x < (l x).length) :
    Fast X (fun x => f x ((l x)[j x]'(e x))) := by
  have a : Fast X (fun x => cells (f x) ((l x).drop (j x))) := by
    apply Fast.loop c (fun x i => cells (f x) ((l x).drop i)) (by simpa using h)
    intro Y r i _ hi prev
    apply prev.snd.eq
    intro y
    rw [List.drop_eq_getElem_cons ((hi y).trans (e _)),cells,Data.snd]
  exact a.fst.eq fun x => by rw [List.drop_eq_getElem_cons (e x),cells,Data.fst]

theorem Tab.get (h : Tab X v) {j : ∀ x, Fin (n x)} (g : Count X (fun x => (j x).val)) :
    Fast X (fun x => v x (j x)) := by
  have a := Fast.get (A := fun _ => Data) (f := fun _ => id) (l := fun x => List.ofFn (v x))
    h _ g (fun x => by simp)
  simpa using a

theorem Fast.foldr {A B : X → Type} (n : X → ℕ) (h : Count X n)
    (a : ∀ x, Fin (n x) → A x) (f : ∀ x, A x → B x → B x) (z : ∀ x, B x)
    (e : ∀ x, B x → Data) (init : Fast X (fun x => e x (z x)))
    (step : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      ∀ u : ∀ y, B (r y), Fast Y (fun y => e (r y) (u y)) →
      Fast Y (fun y => e (r y) (f (r y) (a (r y) (i y)) (u y)))) :
    Fast X (fun x => e x ((List.ofFn (a x)).foldr (f x) (z x))) := by
  let w := fun x i => ((List.ofFn (a x)).drop i).foldr (f x) (z x)
  apply (Fast.down h (fun x i _ => e x (w x i)) ?_ ?_).eq fun x => by simp [w]
  · apply init.eq; intro x; simp [w,List.drop_eq_nil_of_le]
  intro Y r i c prev
  apply (step r i c (fun y => w (r y) ((i y).val+1)) prev).eq
  intro y; dsimp only [w]
  rw [List.drop_eq_getElem_cons (show (i y).val < (List.ofFn (a (r y))).length by simp)]
  simp

variable {p : ∀ x, Fin (n x) → Prop}
theorem Test.all (h : Count X n)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Test Y (fun y => p (r y) (i y))) : Test X (fun x => ∀ i, p x i) := by
  let w (x : X) (j : ℕ) := ∀ i : Fin (n x), j ≤ i.val → p x i
  apply (Fast.down h (fun x j _ => truth (w x j)) ?_ ?_).eq
    (fun x => by simp [w])
  · apply (Fast.const (truth True)).eq; intro x
    exact congrArg truth (propext ⟨fun _ i l => (Nat.not_le_of_lt i.isLt l).elim,fun _ => trivial⟩)
  intro Y r i c prev
  have a : Test Y (fun y => w (r y) ((i y).val+1)) := prev
  apply Test.iff ((g r i c).and a)
  intro y; unfold w
  constructor
  · rintro ⟨t,u⟩ j hj
    rcases eq_or_lt_of_le hj with e|e
    · exact Fin.ext e ▸ t
    · exact u j e
  · exact fun k => ⟨k _ le_rfl,fun j e => k j (Nat.le_of_succ_le e)⟩

theorem Test.any (h : Count X n)
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (n (r y))), Count Y (fun y => (i y).val) →
      Test Y (fun y => p (r y) (i y))) : Test X (fun x => ∃ i, p x i) :=
  (Test.all (p := fun x i => ¬p x i) h (fun r i c => (g r i c).not)).not.iff
    fun _ => by simp

end DNF.Uniform

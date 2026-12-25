import DNF.UniformList
import DNF.UniformSite

/-! Re-index assignments on a finite set of names by words of length
`J.card`, using the increasing order of the original coordinates. -/
noncomputable section
namespace DNF.Uniform
open Restriction Naming Description Finset
variable {X Y : Domain} {n k : X → ℕ} {J : ∀ x, Names (n x)}

structure Library (X : Domain) (n k : X → ℕ) : Prop where
  dim : Count X n
  slots : Count X k
  rows : Count X (fun x => 2^k x)

namespace Library
theorem onMap (h : Library X n k) (r : Map Y X) :
    Library Y (fun y => n (r y)) (fun y => k (r y)) :=
  ⟨h.dim.onMap r,h.slots.onMap r,h.rows.onMap r⟩
theorem masks (h : Library X n k) : Poly X (fun x => 3^k x) :=
  (h.rows.bound.pow 2).mono fun x => by
    rw [← pow_mul,mul_comm (k x),pow_mul]; exact Nat.pow_le_pow_left (by decide) _
theorem lit (h : Library X n k) : Rad X (fun x => Lit (k x)) :=
  h.slots.big.mul (.const 2)
theorem token (h : Library X n k) : Rad X (fun x => Token (k x)) :=
  ((Num.const 3).mul h.lit).succ
theorem templates (h : Library X n k) : Rad X (fun x => Templates (k x)) :=
  (h.lit.succ.pow h.slots).add (h.slots.big.mul (h.token.pow h.slots).succ)
end Library

theorem Idx.resize {v : ∀ x, Word (n x)} (s : Count X n) (t : Count X k) (a : Idx X v) :
    Idx X (fun x => (load (v x) : Word (k x))) := by
  apply Idx.make t (Num.const 2)
  intro Y r i c
  apply Idx.ofCode (Num.const 2)
  apply (c.big.lt (s.onMap r).big).cases
  · intro Z u e
    have z := ((a.onMap r).onMap u).read (i := fun y => ⟨_,e y⟩) (c.onMap u)
    exact z.codeFast.eq fun y => by simp only [load,dif_pos (e y)]
  intro Z u e
  exact (Idx.bit false).codeFast.eq fun y => by simp only [load,dif_neg (e y)]

theorem DB.ordinal {i : ∀ x, Fin (n x)} (h : DB X J) (s : Count X n) (a : Idx X i)
    (l : ∀ x, i x ∈ J x) :
    Count X (fun x => ((J x).orderIsoOfFin rfl |>.symm ⟨i x,l x⟩).val) := by
  have b : Count X (fun x => ((J x).filter (· < i x)).card) := by
    apply Count.card (I := fun x => Fin (n x)) s
    intro Y r j c
    exact (((h.onMap r).get (s.onMap r) c).and (c.val.lt (a.val.onMap r))).iff
      fun _ => by rw [mem_filter]; rfl
  apply b.eq; intro x
  have e := Arithmetic.rank (J x) ((J x).orderIsoOfFin rfl |>.symm ⟨i x,l x⟩)
  have d : (J x).orderEmbOfFin rfl ((J x).orderIsoOfFin rfl |>.symm ⟨i x,l x⟩) = i x :=
    congrArg Subtype.val ((J x).orderIsoOfFin rfl |>.apply_symm_apply ⟨i x,l x⟩)
  rw [d] at e; exact e

def assignments {n : ℕ} (J : Names n) : Word J.card ≃ (J → Bool) :=
  Equiv.arrowCongr (J.orderIsoOfFin rfl).toEquiv (Equiv.refl _)

theorem DB.extend {v : ∀ x, Word (J x).card} (h : DB X J) (s : Count X n) (g : Idx X v) :
    Idx X (fun x => Naming.extend (J x) (assignments (J x) (v x))) := by
  apply Idx.make s (Num.const 2)
  intro Y r i c
  apply Idx.ofCode (Num.const 2)
  have a : Idx Y i := .fin c.big
  apply ((h.onMap r).get (s.onMap r) a).cases
  · intro Z u e
    have b := (h.onMap (r.comp u)).ordinal (s.onMap (r.comp u)) (a.onMap u) e
    exact ((g.onMap (r.comp u)).read b).codeFast.eq fun y => by
      simp only [Map.comp,Naming.extend,dif_pos (e y)]; rfl
  intro Z u e
  exact (Idx.bit false).codeFast.eq fun y => by simp only [Naming.extend,dif_neg (e y)]

theorem DB.name {v : ∀ x, Mask (J x).card} {i : ∀ x, Fin (n x)}
    (h : DB X J) (s : Count X n) (g : Idx X v) (a : Idx X i) :
    Idx X (fun x => Naming.name (J x) (v x) (i x)) := by
  apply Idx.ofCode (Num.const 3)
  apply (h.get s a).cases
  · intro Y r e
    have b := (h.onMap r).ordinal (s.onMap r) (a.onMap r) e
    exact ((g.onMap r).get (Num.const 3) b).codeFast.eq fun y => by
      simp only [Naming.name,dif_pos (e y)]
  intro Y r e
  exact (Idx.none (fun _ => Bool)).codeFast.eq fun y => by simp only [Naming.name,dif_neg (e y)]

theorem DB.vars {v : ∀ x, Mask (J x).card} (h : DB X J) (s : Count X n) (a : Idx X v) :
    DB X (fun x => (literalSet (J x) (v x)).vars) := by
  apply DB.make (I := fun x => Fin (n x)) s
  intro Y r i c
  have b := (h.onMap r).name (s.onMap r) (a.onMap r) c
  exact (((h.onMap r).get (s.onMap r) c).and (b.equal (.none _)).not).iff
    fun _ => by simp [literalSet]

theorem DB.accepts {v : ∀ x, Mask (J x).card} {z : ∀ x, Word (n x)}
    (h : DB X J) (s : Count X n) (a : Idx X v) (g : Idx X z) :
    Test X (fun x => Table.accepts (literalSet (J x) (v x)) (z x) = true) := by
  simp only [Table.accepts,decide_eq_true_eq]
  apply Test.all s
  intro Y r i c
  have f := ((h.vars s a).onMap r).get (s.onMap r) (Idx.fin c.big)
  have b := (h.onMap r).name (s.onMap r) (a.onMap r) (Idx.fin c.big)
  have u : Idx Y (fun y => (Naming.name (J (r y)) (v (r y)) (i y)).getD false) := by
    apply Idx.ofCode (Num.const 2)
    apply Fast.byOpt b
    · intro Z t e; simp only [e,Option.getD_none]; exact .lit _
    intro Z t j d e; simp only [e,Option.getD_some]; exact d.codeFast
  exact f.imp (((g.onMap r).read c).equal u)

theorem DB.countAssignments {p : ∀ x, Finset (J x → Bool)} (s : Count X n)
    (h : DB X J) (l : Poly X (fun x => 2^(J x).card))
    (g : ∀ {Y} (r : Map Y X) (i : ∀ y, Word (J (r y)).card),
      Idx Y (fun y => Naming.extend (J (r y)) (assignments _ (i y))) →
      Test Y (fun y => assignments _ (i y) ∈ p (r y))) :
    Count X (fun x => (p x).card) := by
  classical
  let v (x : X) := univ.filter fun i => assignments (J x) i ∈ p x
  have t : Count X (fun x => (v x).card) := by
    apply Count.card (I := fun x => Word (J x).card) ((h.card s).word.count l)
    intro Y r i c
    exact (g r i ((h.onMap r).extend (s.onMap r) c)).iff fun _ => by simp [v]
  apply t.eq; intro x
  unfold v
  rw [card_filter,Equiv.sum_comp (assignments (J x)) (fun i => if i ∈ p x then (1:ℕ) else 0),
    ← card_filter]
  simp
end DNF.Uniform

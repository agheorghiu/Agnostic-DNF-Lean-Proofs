import DNF.UniformNames

/-! Generate the ordered list of rare patterns by filtering a list
of ternary masks. Membership and order are both observable. -/
namespace DNF.Uniform
open Restriction Description Naming Naming.Table Finset
variable {X Y : Domain} {n k D : X → ℕ} {J : ∀ x, Names (n x)}
  {v : ∀ x, Rows (k x)} {l : ∀ x, List (Lit (k x))}

structure MenuData (X : Domain) {n : X → ℕ} (m : ∀ x, List (Pattern (n x))) : Prop where
  len : Count X (fun x => (m x).length)
  get : ∀ {Y} (r : Map Y X) (i : ∀ y, Fin (m (r y)).length) (z : ∀ y, Word (n (r y))),
    Count Y (fun y => (i y).val) → Idx Y z →
    Test Y (fun y => accepts ((m (r y)).get (i y)) (z y) = true)

namespace Library
theorem menu (h : Library X n k) (d : Count X D) (a : DB X v) (b : DB X J)
    (lim : ∀ x, (J x).card ≤ k x) :
    MenuData X (fun x => Table.menu (D x) (v x) (J x)) := by
  let active (x : X) := (univ : Finset (J x → Bool)).filter fun z => read (extend (J x) z) ∈ v x
  let pred (x : X) (T : Pattern (n x)) :=
    decide (0 < T.vars.card ∧ T.vars.card ≤ D x ∧
      ((active x).filter (fun z => accepts T (extend (J x) z))).card * 2^(32*D x) < (active x).card)
  have e (x : X) : Table.menu (D x) (v x) (J x) =
      ((patterns (J x).card).filter (pred x ∘ literalSet (J x))).map (literalSet (J x)) :=
    List.filter_map
  simp_rw [e]
  have u := h.rows.bound.mono (b := fun x => 2^(J x).card)
    fun x => Nat.pow_le_pow_right (by decide) (lim x)
  have g : Count X (fun x => (active x).card) := by
    apply DB.countAssignments h.dim b u
    intro Y r i c
    have z := Idx.resize (h.dim.onMap r) (h.slots.onMap r) c
    apply ((a.onMap r).get (h.rows.onMap r) z).iff
    intro y; simp only [active,mem_filter,mem_univ,true_and]; rfl
  have t := b.card h.dim
  have rad : Rad X (fun x => Mask (J x).card) := (Num.const 3).pow t
  have ps := Listed.patterns t (h.masks.mono fun x => Nat.pow_le_pow_right (by decide) (lim x))
  have f : Listed X (fun x =>
      (patterns (J x).card).filter (pred x ∘ literalSet (J x))) := by
    apply ps.filter rad
    intro Y r i c
    have j := b.onMap r
    have s := h.onMap r
    have w := (j.vars s.dim c).card s.dim
    have y : Count Y (fun q => ((active (r q)).filter (fun z =>
        accepts (literalSet (J (r q)) (i q)) (extend (J (r q)) z))).card) := by
      apply DB.countAssignments s.dim j (u.onMap r)
      intro Z p z cz
      have m := j.onMap p
      have l := s.onMap p
      have x := ((a.onMap r).onMap p).get l.rows (Idx.resize l.dim l.slots cz)
      apply (x.and (m.accepts l.dim (c.onMap p) cz)).iff
      intro q; simp only [active,mem_filter,mem_univ,true_and]; rfl
    have z := d.onMap r
    have check := (y.big.mul ((Num.const 2).pow ((Count.const 32).mul z))).lt (g.big.onMap r)
    exact (((Num.const 0).lt w.big).and ((w.big.le z.big).and check)).iff fun _ =>
      decide_eq_true_iff.symm
  constructor
  · simp only [List.length_map]; exact f.len
  intro Y r i z c hz
  let j (y : Y) := (i y).cast (List.length_map _)
  have v' := (f.onMap r).get (j := j) (rad.onMap r) c
  exact ((b.onMap r).accepts (h.dim.onMap r) v' hz).iff fun _ => by
    simp only [List.get_eq_getElem,List.getElem_map,j,Fin.coe_cast]

theorem matchTest (h : Library X n k) (a : Listed X l) {z : ∀ x, Word (n x)} (c : Idx X z) :
    Test X (fun x => matchesRow (l x) (z x) = true) := by
  simp only [match_iff,check]
  apply Test.all h.dim
  intro Y r i ci
  apply (ci.big.lt (h.slots.big.onMap r)).cases
  · intro Z t e
    let p := r.comp t
    let j (y : Z) : Fin (k (p y)) := ⟨(i (t y)).val,e y⟩
    have cj : Idx Z j := .fin (ci.big.onMap t)
    have u : Test Z (fun y => ∀ b, (j y,b) ∈ l (p y) → z (p y) (i (t y)) = b) := by
      apply Test.forallIdx (I := fun _ => Bool) (.const 2)
      intro W s b d
      let q := p.comp s
      have lit := (cj.onMap s).pair d (Num.const 2)
      exact ((a.onMap q).member (h.lit.onMap q) lit).imp
        (((c.onMap q).read (ci.onMap (t.comp s))).equal d)
    apply u.iff; intro y
    exact ⟨fun w _ => w, fun w => w (e y)⟩
  intro Z t e
  exact (Test.const True).iff fun y => ⟨fun _ z => (e y z).elim,fun _ => trivial⟩

theorem mentions (h : Library X n k) (a : Listed X l) :
    DB X (fun x => Table.mentions (n x) (l x)) := by
  apply DB.make (I := fun x => Fin (n x)) h.dim
  intro Y r i c
  simp only [Table.mentions,mem_filter,mem_univ,true_and]
  apply ((c.index (h.dim.onMap r)).big.lt (h.slots.big.onMap r)).cases
  · intro Z t e
    simp only [dif_pos (e _)]
    let j (y : Z) : Fin (k (r (t y))) := ⟨(i (t y)).val,e y⟩
    have cj : Idx Z j := Idx.fin (c.val.onMap t)
    change Test Z (fun y => ∃ b, (j y,b) ∈ l (r (t y)))
    apply Test.existsIdx (I := fun _ => Bool) (.const 2)
    intro W u b d
    let p := r.comp (t.comp u)
    exact (a.onMap p).member (h.lit.onMap p)
      ((cj.onMap u).pair d (Num.const 2))
  intro Z t e
  simp only [dif_neg (e _)]; exact Test.const _

theorem hit (h : Library X n k) (a : Listed X l) {z : ∀ x, Word (n x)} (c : Idx X z)
    {m : ∀ x, List (Pattern (n x))} (b : MenuData X m) :
    Test X (fun x => Table.hit (m x) (l x) (z x) = true) := by
  simp only [Table.hit,decide_eq_true_eq]
  apply Test.any b.len
  intro Y r i ci
  apply Test.and
  · apply Test.forallIdx (I := fun y => Word (k (r y))) (h.rows.onMap r)
    intro Z t j cj
    let u := r.comp t
    have v := Idx.resize (v := j) (h.slots.onMap u) (h.dim.onMap u) cj
    exact (b.get u _ _ (ci.onMap t) v).bitEq ((h.onMap u).matchTest (a.onMap u) v)
  apply (b.get r i _ ci (c.onMap r)).and
  apply Test.all (b.len.onMap r)
  intro Z t j cj
  exact (cj.big.lt (ci.big.onMap t)).imp (b.get (r.comp t) j _ cj (c.onMap (r.comp t))).not
end Library
end DNF.Uniform

import DNF.Regions
import DNF.Ordinary
import DNF.Lex

/-! Local names in order of first appearance. `p` maps original
coordinates to local numbers. An exclusion may assign numbers to new
variables, but can never change the numbers of old ones. -/
noncomputable section
open Finset
namespace DNF.Naming
open Description Restriction Local
variable {n D a k u l : ℕ} {F Q : Region n} {J : Names n} {p : Perm n}

private theorem sort_fix (K : Names n) (i : Fin n) (h : ∀ j ≤ i, j ∈ K) :
    sort K i = i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi := h i le_rfl
    have prior (j : Fin n) (lt : j < i) : sort K j = j :=
      ih j lt (fun r hr => h r (hr.trans lt.le))
    rcases lt_trichotomy (sort K i) i with e|e|e
    · exact (sort K).injective (prior _ e)
    · exact e
    · have mem : i ∈ K.image (sort K) := by
        rw [sorted]
        exact first_mem.mpr (lt_trans e (first_mem.mp (sort_mem hi)))
      obtain ⟨j,hj,eq⟩ := mem_image.mp mem
      have lt : j < i := by
        by_contra! z
        exact (not_le_of_gt e) (((mono K).monotoneOn hi hj z).trans_eq eq)
      exact (lt.ne ((prior j lt).symm.trans eq)).elim

def numbered (p : Perm n) (D : ℕ) : Order n D := fun F J =>
  pull p (canonical n D (push p F) (J.image p))

inductive History (D : ℕ) : ℕ → Region n → Names n → Perm n → Prop
  | start : History D 0 (fun _ => True) ∅ (Equiv.refl _)
  | forbid {a F J p} (h : History D a F J p) (T : Pattern n)
      (lo : 0 < T.vars.card) (hi : T.vars.card ≤ D) (r : Perm n)
      (old : ∀ i ∈ J, r i = p i)
      (names : (J ∪ T.vars).image r = first n (J ∪ T.vars).card) :
      History D (a+T.vars.card) (exclude F T) (J ∪ T.vars) r
  | hit {a F J p} (h : History D a F J p) (i : Fin (numbered p D F J).m) :
      History D (a+((numbered p D F J).item i).vars.card) ((numbered p D F J).child i) J p

def FirstUse (D k : ℕ) (Q : Region n) :=
  ∃ a F J p, History D a F J p ∧ a ≤ k ∧ Q = (numbered p D F J).stop

theorem History.names (h : History D a F J p) : J.image p = first n J.card := by
  induction h with
  | start => simp [first]
  | forbid _ _ _ _ _ _ names => exact names
  | hit _ _ ih => exact ih

theorem History.extend (h : History D a F J p) (T : Pattern n)
    (lo : 0 < T.vars.card) (hi : T.vars.card ≤ D) :
    ∃ r, History D (a+T.vars.card) (exclude F T) (J ∪ T.vars) r := by
  let K := (J ∪ T.vars).image p
  refine ⟨_,h.forbid T lo hi (p.trans (sort K)) ?_ ?_⟩
  · intro i hi
    apply sort_fix
    have m : p i ∈ first n J.card := h.names ▸ mem_image_of_mem p hi
    intro j hj
    have sub : J.image p ⊆ K := image_subset_image (subset_union_left)
    rw [h.names] at sub
    exact sub (first_mem.mpr (lt_of_le_of_lt hj (first_mem.mp m)))
  · simpa only [K,Equiv.trans_apply,image_image,Function.comp_def,card_image_of_injective _ p.injective]
      using sorted K

theorem History.localize (h : History D a F J p) :
    onVars F J ∧ Script (canonical n D) a (push p F) (J.image p) := by
  induction h with
  | start => exact ⟨by simp [onVars],by simpa [push] using Script.start (O := canonical n D)⟩
  | @forbid a F J p _ T lo hi r old _ ih =>
    have eq : push r F = push p F := by
      funext x
      have e (i) (hi : i ∈ J) : (x ∘ r) i = (x ∘ p) i := congrArg x (old i hi)
      exact propext ⟨ih.1 _ _ e,ih.1 _ _ (fun i h => (e i h).symm)⟩
    have e : push r (exclude F T) = exclude (push r F) (move r T) := by
      funext x; simp [push,exclude,move_holds]
    refine ⟨?_,?_⟩
    · rintro x y hy ⟨hx,ht⟩
      exact ⟨ih.1 x y (fun i h => hy i (mem_union_left _ h)) hx,
        fun h => ht fun i hi => (hy i (mem_union_right _ hi)).trans (h i hi)⟩
    · rw [e,eq,image_union,image_congr old]
      have b := ih.2.forbid (move r T)
        (by simpa [move,card_image_of_injective _ r.injective] using lo)
        (by simpa [move,card_image_of_injective _ r.injective] using hi)
      simpa only [move,card_image_of_injective _ r.injective] using b
  | @hit a F J p _ i ih =>
    let M := canonical n D (push p F) (J.image p)
    have eq : push p ((numbered p D F J).child i) = M.child i := by
      funext x
      simp [M,numbered,pull,push,Menu.child,Pattern.first,move_holds,Function.comp_def]
    refine ⟨Menu.child_local _ ih.1 i,?_⟩
    rw [eq]
    simpa only [numbered,pull,move,card_image_of_injective _ p.symm.injective] using ih.2.hit i

theorem FirstUse.localize (h : FirstUse D k Q) : ∃ p, Short (canonical n D) k (push p Q) := by
  obtain ⟨a,F,J,p,b,le,rfl⟩ := h
  refine ⟨p,a,_,_,b.localize.2,le,?_⟩
  funext x
  simp [numbered,pull,push,Menu.stop,move_holds,Function.comp_def]

theorem FirstUse.encoded (hd : 1 ≤ D) (hk : D ≤ k) (h : FirstUse D k Q) :
    Encoded (all n k) (fun x => event (Q x)) := by
  obtain ⟨p,hp⟩ := h.localize
  obtain ⟨c,w,e⟩ := short_test hd hk hp
  let v : Wire k n := fun i => (w i).map id p.symm
  have eq (x : Word n) : input v x = input w (x ∘ p.symm) := by
    funext i; cases hi : w i <;> simp [input,v,hi]
  refine ⟨c,v,?_⟩
  funext x
  rw [eq]
  simpa [push,Function.comp_def] using congrFun e (x ∘ p.symm)

/- The pruning lemma takes an order that depends on the current region
and set of names. If several histories reach that state, base the order
on a shortest one. Switching to it never increases the literal count.
This choice occurs only in the existence proof for the comparator. -/
private theorem representative (D : ℕ) (F : Region n) (J : Names n) :
    ∃ p, ∀ a r, History D a F J r → ∃ t ≤ a, History D t F J p := by
  classical
  by_cases h : ∃ a, ∃ r, History D a F J r
  · obtain ⟨p,b⟩ := Nat.find_spec h
    exact ⟨p,fun _ _ z => ⟨_,Nat.find_min' h ⟨_,z⟩,b⟩⟩
  · exact ⟨Equiv.refl _,fun _ _ z => (h ⟨_,_,z⟩).elim⟩

private def numbering (D : ℕ) (F : Region n) (J : Names n) :=
  (representative D F J).choose

def appearance (n D : ℕ) : Order n D := fun F J => numbered (numbering D F J) D F J

private theorem history (h : Script (appearance n D) a F J) :
    ∃ t ≤ a, History D t F J (numbering D F J) := by
  induction h with
  | start => exact (representative _ _ _).choose_spec _ _ History.start
  | @forbid a F J _ T lo hi ih =>
    obtain ⟨t,le,b⟩ := ih
    obtain ⟨r,e⟩ := b.extend T lo hi
    obtain ⟨s,l,h⟩ := (representative _ _ _).choose_spec _ r e
    exact ⟨s,l.trans (Nat.add_le_add_right le _),h⟩
  | @hit a F J _ i ih =>
    obtain ⟨t,le,b⟩ := ih
    obtain ⟨s,l,h⟩ := (representative _ _ _).choose_spec _ _ (b.hit i)
    exact ⟨s,l.trans (Nat.add_le_add_right le _),h⟩

theorem firstUse (h : Short (appearance n D) k Q) : FirstUse D k Q := by
  obtain ⟨a,F,J,b,le,rfl⟩ := h
  obtain ⟨t,lt,h⟩ := history b
  exact ⟨t,F,J,_,h,lt.trans le,rfl⟩

theorem describe_first (hd : 1 ≤ D) (hu : 16*D ≤ u)
    (C : List (Pattern n)) (hw : ∀ T ∈ C, T.vars.card ≤ D) :
    let k := lengthBound D u
    ∃ (m : ℕ) (Q : Fin m → Region n), m ≤ 2^u ∧
    (∀ i, FirstUse D k (Q i) ∧ Circuit.Clauses D (Q i) ∧ ∃ J : Names n, J.card ≤ k ∧ onVars (Q i) J) ∧
    (∀ i j x, Q i x → Q j x → i = j) ∧
    (∀ x, ∑ i, event (Q i x) ≤ cnf C x) ∧
    (DNF.uniform _).avg (fun x => cnf C x - ∑ i, event (Q i x)) ≤ 1/2^u := by
  obtain ⟨m,Q,sz,hq,rest⟩ := describe (appearance n D) hd hu C hw
  exact ⟨m,Q,sz,fun i => ⟨firstUse (hq i).1,(hq i).2⟩,rest⟩

theorem match_first (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) {h : Word n → ℝ} (hh : Bounded h) :
    (tape n k l).prob (fun a => ¬(
      (∀ d, 1 ≤ d → d ≤ k → ∀ Q, FirstUse d k Q →
        |corr (h-a.run h) (fun x => event (Q x))| ≤ tol l) ∧
      (∀ C, Sparse.length C ≤ k → |corr (h-a.run h) (cnf C)| ≤ tol l) ∧
      Line.Calibrated (tol l) h a)) ≤ tol l := by
  refine le_trans ?_ (local_line hk hl hh)
  exact Law.prob_mono _ fun a bad pass => bad ⟨
    fun _ hd le _ hq => pass.1 _ (hq.encoded hd le),
    fun C hc => pass.1 _ (encode_cnf hk C hc),pass.2⟩

end DNF.Naming

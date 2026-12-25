import DNF.Rename

/-! Local pattern enumeration. The order is the lexicographic order
absent, false, true. Only the named coordinates enter the counts. -/
noncomputable section
open Finset Classical
namespace DNF.Naming
open Restriction Description
variable {n k D : ℕ} {J : Names n} {F : Region n}

def patterns : (k : ℕ) → List (Mask k)
  | 0 => [Fin.elim0]
  | k+1 => let l := patterns k
           l.map (cons none) ++ l.map (cons (some false)) ++ l.map (cons (some true))

theorem pattern_count (k : ℕ) : (patterns k).length = 3^k := by
  induction k with
  | zero => simp [patterns]
  | succ k ih => simp only [patterns,List.length_append,List.length_map,ih,pow_succ]; omega

theorem pattern_mem (r : Mask k) : r ∈ patterns k := by
  induction k with
  | zero => simp [patterns,show r = Fin.elim0 from funext fun i => Fin.elim0 i]
  | succ k ih =>
    have e : cons (r 0) (Fin.tail r) = r := by simp [Restriction.cons]
    have h := List.mem_map_of_mem (f := cons (r 0)) (ih (Fin.tail r))
    rw [e] at h
    simp only [patterns,List.mem_append]
    rcases a : r 0 with _|(_|_) <;> rw [a] at h <;> tauto

def name (J : Names n) (r : Mask J.card) (i : Fin n) :=
  if h : i ∈ J then r ((J.orderIsoOfFin rfl).symm ⟨i,h⟩) else none

def literalSet (J : Names n) (r : Mask J.card) : Pattern n :=
  ⟨J.filter (fun i => name J r i ≠ none),fun i => (name J r i).getD false⟩

theorem encodePattern (T : Pattern n) (h : T.vars ⊆ J) :
    ∃ r : Mask J.card, (literalSet J r).vars = T.vars ∧ (literalSet J r).holds = T.holds := by
  let g := fun i => if i ∈ T.vars then some (T.val i) else none
  let r := fun j => g (J.orderIsoOfFin rfl j).val
  have e : name J r = g := by
    funext i
    by_cases hi : i ∈ J
    · simp only [name,r,dif_pos hi,OrderIso.apply_symm_apply]
    · simp [name,g,hi,mt (@h i) hi]
  have eq : (literalSet J r).vars = T.vars := by
    ext i; simp [literalSet,e,g]; tauto
  refine ⟨r,eq,?_⟩
  funext x
  unfold Pattern.holds
  rw [eq]
  exact propext (forall_congr' fun i => forall_congr' fun hi => by simp [literalSet,e,g,hi])

def extend (J : Names n) (x : J → Bool) : Word n :=
  fun i => if h : i ∈ J then x ⟨i,h⟩ else false

def hits (J : Names n) (F : Region n) := (univ.filter fun x : J → Bool => F (extend J x)).card

theorem hit_bound (J : Names n) (F : Region n) : hits J F ≤ 2^J.card := by
  unfold hits
  exact (card_filter_le _ _).trans (by simp [Fintype.card_fun])

theorem local_probability (h : onVars F J) : prob F = (hits J F:ℝ)/2^J.card := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ J) (fun _ => Bool)
  have eq (x : Word n) : F (extend J (e x).1) ↔ F x := by
    have a : ∀ i ∈ J, extend J (e x).1 i = x i := by
      intro i hi; simp [extend,e,hi]
    exact ⟨h _ _ a,h _ _ (fun i hi => (a i hi).symm)⟩
  have b := uniform_equiv e (fun z => event (F (extend J z.1)))
  simp only [eq,uniform_prod,Law.const] at b
  rw [prob,prob_event,b]
  simp [uniform,event,hits,Finset.sum_boole,Fintype.card_fun]

theorem count_rare (h : onVars F J) (T : Pattern n) (sub : T.vars ⊆ J) :
    rare D F J T ↔ 0 < T.vars.card ∧ T.vars.card ≤ D ∧
      hits J (meet F T)*2^(32*D) < hits J F := by
  have h' : onVars (meet F T) J := fun x y e hx =>
    ⟨h _ _ e hx.1,fun i hi => (e i (sub hi)).symm.trans (hx.2 i hi)⟩
  rw [rare,local_probability h',local_probability h,div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right (by positivity),R,and_iff_right sub]
  norm_cast

def menuList (D : ℕ) (F : Region n) (J : Names n) :=
  ((patterns J.card).map (literalSet J)).filter (fun T => decide (rare D F J T))

def lexicon (n D : ℕ) : Order n D := fun F J =>
  { m := (menuList D F J).length
    item := (menuList D F J).get
    valid := fun i => of_decide_eq_true (List.mem_filter.mp (List.get_mem _ i)).2
    covers := by
      intro T ht
      obtain ⟨r,er,eh⟩ := encodePattern T ht.1
      have em : meet F (literalSet J r) = meet F T := by funext; simp only [meet,eh]
      have hr : rare D F J (literalSet J r) := by
        simpa only [rare,er,em] using ht
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show literalSet J r ∈ menuList D F J from
        List.mem_filter.mpr ⟨List.mem_map_of_mem (pattern_mem r),decide_eq_true hr⟩)
      exact ⟨i,fun x => by rw [hi,eh]⟩ }

theorem menu_size (D : ℕ) (F : Region n) (J : Names n) :
    (byName (lexicon n D) F J).m ≤ 3^J.card := by
  apply (List.length_filter_le _ _).trans
  rw [List.length_map,pattern_count,card_image_of_injective _ (sort J).injective]

end DNF.Naming

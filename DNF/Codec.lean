import DNF.Script
import DNF.Reduction

/-! One slot per literal. A slot has three tags: continue, exclude, hit.
The innermost option in `Token` carries the tag. Padding slots are ignored.
The decoder accepts additional strings; only coverage of every valid
description and locality of all strings are needed for matching. -/
noncomputable section
open Finset Classical
namespace DNF.Naming
open Restriction Description Local
variable {n D k a : ℕ} {F : Region n} {J : Names n}

abbrev Lit (k : ℕ) := Fin k × Bool
abbrev Token (k : ℕ) := Option (Option Bool × Lit k)
abbrev Code (k : ℕ) := Fin k → Token k

def literals (r : List (Lit k)) : Names n :=
  univ.filter fun i => ∃ h b, (⟨i.val,h⟩,b) ∈ r
def check (r : List (Lit k)) (x : Word n) :=
  ∀ (i : Fin n) (h : i.val < k) (b : Bool), (⟨i.val,h⟩,b) ∈ r → x i = b

theorem encode (T : Pattern n) (hs : T.vars ⊆ first n k) :
    ∃ r : List (Lit k), r.length = T.vars.card ∧ literals r = T.vars ∧
      (check r : Region n) = T.holds := by
  let g := fun i : T.vars => ((⟨i.val.val,first_mem.mp (hs i.property)⟩ : Fin k),T.val i)
  let r := T.vars.attach.toList.map g
  have back (i : Fin n) (h : i.val < k) (b : Bool)
      (e : (⟨i.val,h⟩,b) ∈ r) : i ∈ T.vars ∧ T.val i = b := by
    obtain ⟨a,_,eq⟩ := List.mem_map.mp e
    have hi : a.val = i := Fin.ext (congrArg (fun z => z.1.val) eq)
    exact hi ▸ (show a.val ∈ T.vars ∧ T.val a.val = b from ⟨a.property,congrArg Prod.snd eq⟩)
  have forward (i) (hi : i ∈ T.vars) : g ⟨i,hi⟩ ∈ r := List.mem_map_of_mem (by simp)
  refine ⟨r,by simp [r],?_,?_⟩
  · ext i; simp only [literals,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨h,b,e⟩ => (back i h b e).1,fun hi => ⟨_,_,forward i hi⟩⟩
  · funext x
    exact propext ⟨fun hx i hi => hx i _ _ (forward i hi),
      fun hx i h b e => (hx i (back i h b e).1).trans (back i h b e).2⟩

def branch (M : Menu D F J) (r : List (Lit k)) : Region n := fun x =>
  ∃ i, (M.item i).holds = check r ∧ M.child i x

theorem branch_eq (M : Menu D F J) (i : Fin M.m) (hs : J ⊆ first n k)
    (ne : ∃ x, M.child i x) :
    ∃ r : List (Lit k), r.length = (M.item i).vars.card ∧ branch M r = M.child i := by
  obtain ⟨r,le,_,hr⟩ := encode (M.item i) ((M.valid i).1.trans hs)
  refine ⟨r,le,?_⟩
  funext x
  refine propext ⟨?_,fun hx => ⟨i,hr.symm,hx⟩⟩
  rintro ⟨j,hj,hx⟩
  have e := hj.trans hr
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact (hx.2.2 i lt (e ▸ hx.2.1)).elim
  · exact hx
  · obtain ⟨y,hy⟩ := ne
    exact (hy.2.2 j lt (e.symm ▸ hy.2.1)).elim

variable (O : Order n D)
abbrev State (n k : ℕ) := Region n × Names n × List (Lit k)
def start (n k : ℕ) : State n k := (fun _ => True,∅,[])
def consume : Token k → State n k → State n k
  | none,st => st
  | some (none,i),(G,L,r) => (G,L,i::r)
  | some (some false,i),(G,L,r) => (fun x => G x ∧ ¬check (i::r) x,L ∪ literals (i::r),[])
  | some (some true,i),(G,L,r) => (branch (O G L) (i::r),L,[])

def decode (u : List (Token k)) := u.foldr (consume O) (start n k)
def more (r : List (Lit k)) : List (Token k) := r.map fun i => some (none,i)

theorem accumulate (r : List (Lit k)) (u : List (Token k)) (h : decode O u = (F,J,[])) :
    decode O (more r ++ u) = (F,J,r) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    change consume O (some (none,x)) (decode O (more r ++ u)) = _
    rw [ih]; rfl

theorem state_code (b : Script O a F J) (hs : J ⊆ first n k) (ne : ∃ x, F x) :
    ∃ u : List (Token k), u.length = a ∧ decode O u = (F,J,[]) := by
  induction b with
  | start => exact ⟨[],rfl,rfl⟩
  | @forbid a F J b T lo _ ih =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨u,l,hu⟩ := ih (fun i h => hs (mem_union_left _ h)) ⟨x,hx.1⟩
    obtain ⟨r,e,he,hc⟩ := encode T (fun _ h => hs (mem_union_right _ h))
    cases r with
    | nil => simp [← e] at lo
    | cons y r =>
      refine ⟨some (some false,y) :: (more r ++ u),by simp [more,l,← e]; omega,?_⟩
      change consume O (some (some false,y)) (decode O (more r ++ u)) = _
      rw [accumulate O _ _ hu,consume,hc,he]; rfl
  | @hit a F J b i ih =>
    obtain ⟨r,e,hr⟩ := branch_eq _ i hs ne
    obtain ⟨x,hx⟩ := ne
    obtain ⟨u,l,hu⟩ := ih hs ⟨x,hx.1⟩
    cases r with
    | nil => have := ((O F J).valid i).2.1; simp [← e] at this
    | cons y r =>
      refine ⟨some (some true,y) :: (more r ++ u),by simp [more,l,← e]; omega,?_⟩
      change consume O (some (some true,y)) (decode O (more r ++ u)) = _
      rw [accumulate O _ _ hu,consume,hr]

theorem pad (u : List (Token k)) (h : u.length ≤ k) :
    ∃ v : Code k, decode O (List.ofFn v) = decode O u := by
  have e (j : ℕ) : decode O (List.replicate j none ++ u) = decode O u := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.replicate_succ,List.cons_append]; exact ih
  let w := List.replicate (k-u.length) none ++ u
  have eq : w.length = k := by simp [w,Nat.sub_add_cancel h]
  have f (w : List (Token k)) (m : ℕ) (hm : w.length = m) : ∃ v : Fin m → Token k,
      List.ofFn v = w := by subst m; exact ⟨_,List.ofFn_get _⟩
  obtain ⟨v,hv⟩ := f w k eq
  exact ⟨v,by rw [hv]; exact e _⟩

def load (x : Word k) : Word n := fun i => if h : i.val < k then x ⟨i.val,h⟩ else false
def wiring (p : Perm n) (k : ℕ) : Wire k n := fun i =>
  if h : i.val < n then .inr (p.symm ⟨i.val,h⟩) else .inl false

theorem load_eq (p : Perm n) (x : Word n) (i : Fin n) (hi : (p i).val < k) :
    load (input (wiring p k) x) (p i) = x i := by
  simp [load,hi,input,wiring]

def book (k : ℕ) : Book (Option (Code k)) k
  | none,_ => false
  | some u,x => let st := decode O (List.ofFn u)
                decide ((O st.1 st.2.1).stop (load x))

theorem express {Q : Region n} (h : Short (byName O) k Q) :
    Encoded (book (byName O) k) (fun x => event (Q x)) := by
  by_cases ne : ∃ x, Q x
  · obtain ⟨a,F,J,hb,le,rfl⟩ := h
    let p := sort J
    have b := reorder hb (mono J)
    have sub : J.image p ⊆ first n k := by
      rw [show J.image p = _ from sorted J]
      exact fun _ hi => first_mem.mpr ((first_mem.mp hi).trans_le (hb.scope.2.trans le))
    obtain ⟨u,e,hu⟩ := state_code _ b sub (by
      obtain ⟨x,hx⟩ := ne
      exact ⟨x ∘ p.symm,by simpa [push,p,Function.comp_def] using hx.1⟩)
    obtain ⟨v,hv⟩ := pad (byName O) u (e.trans_le le)
    refine ⟨some v,wiring p k,?_⟩
    funext x
    have stop := (menus O hb.scope.1 (mono J)).2
    simp only [book,decide_eq_true_eq]
    rw [hv,hu]
    change _ = event (((byName O) (push (sort J) F) (J.image (sort J))).stop _)
    rw [stop]
    have dep := ((byName O) F J).stop_local hb.scope.1
    have e (i : Fin n) (hi : i ∈ J) : load (input (wiring p k) x) (p i) = x i :=
      load_eq _ _ _ (first_mem.mp (sub (mem_image_of_mem _ hi)))
    exact congrArg event (propext ⟨dep _ _ (fun i hi => (e i hi).symm),dep _ _ e⟩)
  · push_neg at ne
    exact ⟨none,fun _ => .inl false,by simp [ne,book]⟩

theorem code_bound (k : ℕ) : Fintype.card (Option (Code k)) ≤ (3*(k*2+1))^k+1 := by
  simp only [Code,Token,Lit,Fintype.card_option,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _

end DNF.Naming

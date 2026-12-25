import DNF.Lex
import DNF.LineBounds

/-! Executable generation of the public truth tables. The input `n` can
be much larger than the number of slots `k`; only the local cube is
enumerated. A state stores the surviving rows, names, and pending literals. -/
open Finset
namespace DNF.Naming.Table
open Restriction Description
variable {n k D : ℕ} {F : Region n} {J : Names n}

abbrev Rows (k : ℕ) := Finset (Word k)
abbrev State (n k : ℕ) := Rows k × Names n × List (Lit k)

def read (x : Word n) : Word k := fun i => if h : i.val < n then x ⟨_,h⟩ else false

def mentions (n : ℕ) (r : List (Lit k)) : Names n :=
  univ.filter fun i => if h : i.val < k then ∃ b, (⟨i.val,h⟩,b) ∈ r else False

def matchesRow (r : List (Lit k)) (x : Word n) : Bool :=
  decide (∀ i : Fin n, if h : i.val < k then ∀ b, (⟨i.val,h⟩,b) ∈ r → x i = b else True)

def accepts (T : Pattern n) (x : Word n) := decide (∀ i ∈ T.vars, x i = T.val i)

def menu (D : ℕ) (v : Rows k) (J : Names n) : List (Pattern n) :=
  let active := (univ : Finset (J → Bool)).filter fun z => read (extend J z) ∈ v
  ((patterns J.card).map (literalSet J)).filter fun T =>
    decide (0 < T.vars.card ∧ T.vars.card ≤ D ∧
      (active.filter (fun z => accepts T (extend J z))).card * 2^(32*D) < active.card)

def hit (L : List (Pattern n)) (r : List (Lit k)) (x : Word n) : Bool :=
  decide (∃ i : Fin L.length,
    (∀ y : Word k, accepts (L.get i) (load y) = matchesRow r (load y : Word n)) ∧
    accepts (L.get i) x = true ∧ ∀ j < i, accepts (L.get j) x ≠ true)

def step (D : ℕ) : Token k → State n k → State n k
  | none,s => s
  | some (none,i),(v,J,r) => (v,J,i::r)
  | some (some false,i),(v,J,r) =>
      (v.filter (fun x => !(matchesRow (i::r) (load x : Word n))),J ∪ mentions n (i::r),[])
  | some (some true,i),(v,J,r) =>
      let L := menu D v J
      (v.filter (fun x => hit L (i::r) (load x)),J,[])

def run (n D : ℕ) (u : List (Token k)) : State n k := u.foldr (step D) (univ,∅,[])

def finish (D : ℕ) (s : State n k) : Rows k :=
  let L := menu D s.1 s.2.1
  s.1.filter fun x => ∀ i : Fin L.length, accepts (L.get i) (load x) ≠ true

def generate (n : ℕ) : Templates k → Rows k
  | .inl v => univ.filter fun x => ∀ j : Fin k, (∃ i b, v i = some (j,b)) →
      ∃ i, v i = some (j,x i)
  | .inr (_,none) => ∅
  | .inr (d,some u) => finish (d.val+1) (run n (d.val+1) (List.ofFn u))

def library (n k : ℕ) : Finset (Templates k × Rows k) :=
  univ.map ⟨fun u => (u,generate n u),fun _ _ h => congrArg Prod.fst h⟩

theorem mentioned (r : List (Lit k)) : mentions n r = literals r := by
  ext i
  by_cases h : i.val < k <;> simp [mentions,literals,h]

theorem match_iff (r : List (Lit k)) (x : Word n) : matchesRow r x = true ↔ check r x := by
  rw [matchesRow,decide_eq_true_eq,check]
  apply forall_congr'
  intro i
  by_cases h : i.val < k <;> simp [h]

theorem accepts_iff (T : Pattern n) (x : Word n) : accepts T x = true ↔ T.holds x :=
  decide_eq_true_iff

noncomputable section
def rows (k : ℕ) (F : Region n) : Rows k := by
  classical exact univ.filter fun x => F (load x)

@[simp] theorem member (x : Word k) : x ∈ rows k F ↔ F (load x) := by
  classical simp [rows]

theorem retrieve (dep : onVars F J) (sub : J ⊆ first n k) (x : Word n) :
    read x ∈ rows k F ↔ F x := by
  have h (i) (hi : i ∈ J) : load (read x : Word k) i = x i := by
    simp [load,read,first_mem.mp (sub hi),i.isLt]
  rw [member]
  exact ⟨dep _ _ h,dep _ _ (fun i hi => (h i hi).symm)⟩

theorem menu_eq (dep : onVars F J) (sub : J ⊆ first n k) :
    menu D (rows k F) J = menuList D F J := by
  classical
  rw [table_menu dep]
  let active := (univ : Finset (J → Bool)).filter fun z => read (extend J z) ∈ rows k F
  have h : active.card = hits J F := by
    unfold active hits
    congr 1
    ext z
    simp only [mem_filter,retrieve dep sub]
  have g (T : Pattern n) :
      (active.filter fun z => accepts T (extend J z)).card = hits J (meet F T) := by
    unfold active hits
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and,retrieve dep sub,accepts_iff,meet]
  unfold menu counted
  dsimp only
  apply List.filter_congr
  intro T _
  simp only [← h,← g]
  rfl

theorem hit_eq (sub : J ⊆ first n k) (r : List (Lit k)) (x : Word n) :
    branch (canonical n D F J) r x ↔ F x ∧ hit (menuList D F J) r x = true := by
  have e (T : Pattern n) (u : Word n) :
      accepts T u = matchesRow r u ↔ (T.holds u ↔ check r u) := by
    rw [Bool.eq_iff_iff,accepts_iff,match_iff]
  rw [canonical_eq,local_branch _ sub,hit,decide_eq_true_eq]
  simp only [lexicon,Menu.child,Pattern.first,e,ne_eq,accepts_iff]
  exact ⟨fun ⟨i,b,f,h⟩ => ⟨f,i,b,h⟩,fun ⟨f,i,b,h⟩ => ⟨i,b,f,h⟩⟩

def store (s : Naming.State n k) : State n k := (rows k s.1,s.2)

theorem run_eq (u : List (Token k)) :
    run n D u = store (decode (canonical n D) u) := by
  induction u with
  | nil =>
    change ((univ,∅,[]) : State n k) = (rows k (fun _ : Word n => True),∅,[])
    simp [rows]
  | cons a u ih =>
    change step D a (run n D u) = store (consume (canonical n D) a (decode (canonical n D) u))
    rw [ih]
    have h := scope_decode (canonical n D) u
    generalize decode (canonical n D) u = st at *
    obtain ⟨F,J,r⟩ := st
    obtain ⟨dep,sub,_⟩ := h
    rcases a with _|⟨_|(_|_),i⟩
    · rfl
    · rfl
    · simp only [step,store,consume,mentioned,Prod.mk.injEq,and_true]
      ext x
      simp only [mem_filter,member,Bool.not_eq_true',← Bool.not_eq_true,match_iff]
    · simp only [step,store,consume,menu_eq dep sub,Prod.mk.injEq,and_true]
      ext x
      simp only [mem_filter,member,hit_eq sub]

theorem correct (n : ℕ) (u : Templates k) (x : Word k) :
    x ∈ generate n u ↔ all n k u x = true := by
  rcases u with v|⟨d,_|c⟩
  · simp [all,raw,generate]
  · simp [all,book,generate]
  · simp only [generate,run_eq,all,Sum.elim_inr,book,decide_eq_true_eq]
    have h := scope_decode (canonical n (d.val+1)) (List.ofFn c)
    generalize decode (canonical n (d.val+1)) (List.ofFn c) = st at *
    obtain ⟨F,J,r⟩ := st
    obtain ⟨dep,sub,_⟩ := h
    dsimp only [finish,store] at *
    rw [menu_eq dep sub,canonical_eq]
    simp only [mem_filter,member,lexicon,Menu.stop,ne_eq,accepts_iff]

theorem generated (u : Templates k) (v : Rows k) :
    (u,v) ∈ library n k ↔ ∀ x, x ∈ v ↔ all n k u x = true := by
  simp only [library,mem_map,Function.Embedding.coeFn_mk,mem_univ,true_and,Prod.mk.injEq,exists_eq_left]
  rw [Finset.ext_iff]
  exact forall_congr' fun x => by rw [correct]; exact iff_comm

theorem local_sizes (u : List (Token k)) (h : u.length ≤ k) :
    let v := run n D u
    v.1.card ≤ 2^k ∧ v.2.1.card ≤ k ∧ v.2.2.length ≤ k ∧
    (patterns v.2.1.card).length ≤ 3^k ∧ (menu D v.1 v.2.1).length ≤ 3^k ∧
    Fintype.card (v.2.1 → Bool) ≤ 2^k := by
  dsimp only
  rw [run_eq]
  have s := scope_decode (canonical n D) u
  generalize decode (canonical n D) u = st at *
  obtain ⟨F,J,r⟩ := st
  obtain ⟨_,sub,sz⟩ := s
  have c : J.card ≤ k := by
    let f (i : J) : Fin k := ⟨i.val.val,first_mem.mp (sub i.property)⟩
    have inj : Function.Injective f := fun i j e => Subtype.ext (Fin.ext (congrArg (@Fin.val k) e))
    simpa using Fintype.card_le_of_injective f inj
  have a : (patterns J.card).length ≤ 3^k := by
    rw [pattern_count]; exact Nat.pow_le_pow_right (by decide) c
  refine ⟨(card_le_univ _).trans ?_,c,sz.trans h,a,(List.length_filter_le _ _).trans ?_,?_⟩
  · simp [Word,Fintype.card_fun]
  · rw [List.length_map]; exact a
  · simp only [store,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) c

open Cost in
theorem library_size (n : ℕ) (hk : 1 ≤ k) :
    (library n k).card * 2^k ≤ 2^(11*(lg k*k)) := by
  rw [library,card_map,card_univ]
  exact grow (times (books hk) (le_refl (2^k))) (by nlinarith [lg_pos hk])

end
end DNF.Naming.Table

import DNF.EmitValidation

/-! Specialize a learner to the supplied coins and replies. The winning
candidate is selected during training. Only its predictor is emitted. -/
namespace DNF.Emit
open Restriction Run Oracle
variable {I C S : Type} {R J K N n κ b m L B : ℕ}

abbrev Generator (d : Run.Learner n) := Word d.coins → Word d.queries → Pool n

def Outputs (R : ℕ) (d : Run.Learner n) (f : Generator d) :=
  ∀ z r, (f z r).Valid R ∧ ∀ x, Good (Input x) R 102 (f z r).winner (bit ((d.prepare z).2 r x))

section
variable [Numbered I]

def column (a : I → Word n) (r : Fin K → I → Bool) (j : I) :=
  let u := representative a j
  Code.gate .div (sum fun i => Code.mux (flag (r i u)) (.num 1) (unary .neg (.num 1))) (.num K)

theorem column_ok [Fact (4 ≤ R)] (h : K ≤ R) (a : I → Word n) (r : Fin K → I → Bool)
    (s : Memory) (j : I) :
    Good s R 8 (column a r j) (Run.table a r j) := by
  have g (i : Fin K) : Good s R 3 (.mux (flag (r i (representative a j))) (.num 1)
      (unary .neg (.num 1))) (Run.label (r i (representative a j))) :=
    (Good.bool _).mux .one (Good.one.uni .neg)
  rw [Run.table,cache_eq]
  exact ((Good.sum (by simpa using h) g).two .div (.num h)).up (by decide)

variable [Numbered S] [Nonempty S] [Numbered C] [Nonempty C]

abbrev Emitters (S I C : Type) (J K : ℕ) :=
  (Fin J → S) → (Fin J → Fin K → I → Bool) → C → Code

def train (a : S → I → Word n) (c : Classifiers S I C n J) (e : Emitters S I C J K)
    (N : ℕ) : Generator (assemble J K N a c) :=
  fun z r =>
    let v := sampleBits (Seed S n J N) z
    let y := r ∘ Numbered.code (I := Positions I J K N)
    let rows := fun j k i => y (.inl (j,k,i))
    Pool.make (e v.1 rows) (fun j => (v.2 j,y (.inr j)))

theorem train_ok [Fintype C] (a : S → I → Word n) (c : Classifiers S I C n J)
    (e : Emitters S I C J K) (N : ℕ)
    (h : ∀ t u i x, Good (Input x) R 102 (e t u i)
      (bit (c t (fun j => Run.table (a (t j)) (u j)) i x))) :
    Outputs R (assemble J K N a c) (train a c e N) := by
  intro z r
  simp only [train,assemble,answer,cache_eq]
  exact Pool.make_ok _ _ _ (h _ _)
end

variable (p : Procedure n κ) (l : Line n p.coins)

section
variable [NeZero b] [NeZero J]

def one (m N : ℕ) : Generator (trials J 1 N (p.locate (b := b) (m := m))
    (fun t d => Run.classify ∘ p.grid t d)) :=
  train p.locate (fun t d i => Run.classify ∘ p.grid (t i) (d i))
    (fun t y i => classify (grid p l (t i) (column (p.locate (t i)) (y i)) (load .input))) N

def several (L B m N : ℕ) [NeZero L] [NeZero B] [NeZero m] : Generator (trials J (L^2) N
    (pointsAt (b := b) (m := m) (B := B) (L := L) p) (Run.rounded p)) :=
  train (pointsAt p) (fun t d i => Run.rounded p (t i) (d i))
    (fun t y i => rounded p l (t i) (column (pointsAt p (t i)) (y i))) N

variable {p l} [hr : Fact (4 ≤ R)]

theorem one_ok (line : OnLine R p l) (h : GridRoom R κ b m) (hn : n ≤ R) (N : ℕ) :
    Outputs R _ (one (b := b) (J := J) p l m N) := by
  apply train_ok
  intro t u i x
  have one : 1 ≤ R := by have := hr.out; omega
  exact (grid_ok line h (t i) _ _ (column_ok one _ _ _)
    (fun j => (table_small one _ _ j).up (by unfold bankBits; omega))
    (input_ok hn x)).1.classify.up (by decide)

theorem several_ok [NeZero L] [NeZero B] [NeZero m] (line : OnLine R p l)
    (h : GridRoom R κ b m) (hn : n ≤ R)
    (hl : L^2 ≤ R) (hb : 2*(L*(B*m^2)) ≤ R) (N : ℕ) :
    Outputs R _ (several (b := b) (J := J) p l L B m N) := by
  apply train_ok
  intro t u i x
  exact rounded_ok line h hn hl hb (t i) _ _ (column_ok hl _ _) (table_small hl _ _) x
end

def proper (P : Bucket.Plan n) (signed : Bool) (r a m J N : ℕ) :
    Generator (properBatch P signed r a m J N) :=
  let addr := (Run.parities P a).addr
  train (J := J) (K := m^2) addr (fun t d (i : Option (Keys J a P.l) × Bool) =>
    parityBit signed i.2 (candidate r (supports P t d) i.1))
    (fun t y i =>
      let d := cache fun j => Run.table (addr (t j)) (y j)
      let s := candidate r (supports P t d) i.1
      let c := parity (flag ∘ s) (load .input)
      classify (if signed && i.2 then unary .neg c else c)) N

theorem proper_ok [Fact (4 ≤ R)] (hn : n ≤ R) (P : Bucket.Plan n)
    (signed : Bool) (r a m J N : ℕ) :
    Outputs R _ (proper P signed r a m J N) := by
  dsimp only [proper,properBatch]
  apply train_ok
  intro t y i x
  let d := fun j => Run.table ((Run.parities P a).addr (t j)) (y j)
  let s := candidate r (supports P t d) i.1
  have h := (Bits.fixed s).parity (input_ok hn x _ rfl) hn
  simp only [cache_eq,parityBit]
  split
  · exact (h.uni .neg).classify.up (by decide)
  · exact h.classify.up (by decide)

end DNF.Emit

import DNF.ChipWires

/-! Assemble a composition of gates and wire bundles in a single traversal.
The accumulator holds the emitted instructions in reverse order. Names in
a bundle remain valid as more gates are emitted, including across `fork`. -/
namespace DNF.Hardware
open Chip
variable {I : Type} {g : ℕ} {X Y Z : Port}

structure Builder (I : Type) (g : ℕ) where
  count : ℕ
  code : List (Stored.GateData I g)
  length : code.length = count

namespace Builder

def start : Builder I g := ⟨0,[],rfl⟩

def write (s : Builder I g) (t : Stored.Table) (a b c : Wire I) : Builder I g :=
  ⟨s.count+1,⟨a.ref g s.count,b.ref g s.count,c.ref g s.count,t⟩::s.code,
    congrArg Nat.succ s.length⟩

def memory (s : Builder I g) (u : I → Bool) : List Bool :=
  (s.code.reverse.map Stored.unpackGate).foldl (Boolean.runStep u) []

theorem length_memory (s : Builder I g) (u : I → Bool) :
    (s.memory u).length = s.count := by
  have aux (l : List (Boolean.Instruction I g)) (m : List Bool) :
      (l.foldl (Boolean.runStep u) m).length = m.length + l.length := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons,ih]; simp [Boolean.runStep]; omega
  rw [memory,aux,List.length_map,List.length_reverse,s.length]
  simp

theorem memory_write (s : Builder I g) (u : I → Bool) (h : s.count ≤ g)
    (t : Stored.Table) (a b c : Wire I) :
    (s.write t a b c).memory u =
      Stored.lookup t (a.read u (s.memory u)) (b.read u (s.memory u)) (c.read u (s.memory u)) ::
      s.memory u := by
  have eq (i : Wire I) : Boolean.fetch u (s.memory u) (i.ref g s.count) =
      i.read u (s.memory u) := by
    rw [← s.length_memory u]
    exact Wire.fetch _ _ ((s.length_memory u).le.trans h) _
  simp only [memory,write,List.reverse_cons,List.map_append,List.map_singleton,
    List.foldl_append,List.foldl_cons,List.foldl_nil,Stored.unpackGate,Boolean.runStep]
  simp only [memory] at eq
  rw [eq,eq,eq]

def Extends (u : I → Bool) (s t : Builder I g) (k : ℕ) :=
  t.count ≤ s.count+k ∧ ∃ v, t.memory u = v ++ s.memory u

theorem same (u : I → Bool) (s : Builder I g) (k : ℕ) : Extends u s s k :=
  ⟨Nat.le_add_right ..,[],rfl⟩

variable {u : I → Bool} {s t r : Builder I g} {j k : ℕ}

theorem Extends.seq (h : Extends u s t j) (l : Extends u t r k) :
    Extends u s r (j+k+1) := by
  obtain ⟨a,v,e⟩ := h
  obtain ⟨b,w,f⟩ := l
  exact ⟨by omega,w++v,by rw [f,e,List.append_assoc]⟩

def Holds (u : I → Bool) (s : Builder I g) (x : X.Bundle I) (a : X.Value) :=
  ∀ v, X.resolve u (v ++ s.memory u) x = a

theorem Holds.later {x : X.Bundle I} {a : X.Value} (p : Holds (X := X) u s x a)
    (h : Extends u s t k) : Holds (X := X) u t x a := by
  obtain ⟨_,v,e⟩ := h
  intro w
  rw [e,← List.append_assoc]
  apply p

theorem Holds.pair {x : X.Bundle I} {a : X.Value} {y : Y.Bundle I} {b : Y.Value}
    (h : Holds (X := X) u s x a) (k : Holds (X := Y) u s y b) :
    Holds (X := X ×ₚ Y) u s (x,y) (a,b) := by
  intro v
  rw [Port.resolve]
  exact Prod.ext (h v) (k v)

end Builder

def link {X Y : Port} (s : Builder I g) : Chip X Y → X.Bundle I → Builder I g × Y.Bundle I
  | pass, x => (s,x)
  | left, x => (s,x.1)
  | right, x => (s,x.2)
  | pipe f h, x =>
    let a := link s f x
    link a.1 h a.2
  | fork f h, x =>
    let a := link s f x
    let b := link a.1 h x
    (b.1,a.2,b.2)
  | fixed b, _ => (s,.const b)
  | logic t, x => (s.write t x.1 x.2.1 x.2.2,.result s.count)
  | lit i, _ => (s,Wire.literal i)
  | low, x => (s,x.headD (.const false))
  | drop, x => (s,x.tail)
  | shift, x => (s,.const false :: x)
  | push, x => (s,x.1 :: x.2)
  | empty, _ => (s,[])
  | head, r => (s,r.headD Wire.blank)
  | tail, r => (s,r.tail)
  | cons, x => (s,x.1 :: x.2)

open Builder

theorem link_ok (c : Chip X Y) (s : Builder I g) (u : I → Bool) (x : X.Bundle I) (a : X.Value)
    (room : s.count+c.size ≤ g) (h : Holds (X := X) u s x a) :
    Extends u s (link s c x).1 c.size ∧
    Holds (X := Y) u (link s c x).1 (link s c x).2 (c.run a) := by
  induction c generalizing s with
  | pipe f b hf hb =>
    rw [size] at room
    obtain ⟨l,w⟩ := hf s x a (by omega) h
    have k := l.1
    obtain ⟨m,v⟩ := hb _ _ _ (by omega) w
    rw [link,size,run]
    exact ⟨l.seq m,v⟩
  | fork f b hf hb =>
    rw [size] at room
    obtain ⟨l,w⟩ := hf s x a (by omega) h
    have k := l.1
    obtain ⟨m,v⟩ := hb _ _ _ (by omega) (h.later l)
    rw [link,size,run]
    exact ⟨l.seq m,(w.later m).pair v⟩
  | logic t =>
    have e := s.memory_write u (by omega) t x.1 x.2.1 x.2.2
    rw [link,run,size]
    refine ⟨⟨le_rfl,[_],e⟩,?_⟩
    intro v
    dsimp only
    rw [e,← h [],List.nil_append,Port.resolve,← s.length_memory u,Wire.last]
    rfl
  | _ =>
    rw [link]
    refine ⟨same ..,?_⟩
    intro v
    rw [← h v,run] <;> first
      | rfl
      | exact Wire.literal_ok ..
      | exact Wire.first ..
      | exact Wire.rest ..
      | exact Wire.cell ..
      | simp [Port.resolve,Wire.number,Wire.read,List.map_tail]

end DNF.Hardware

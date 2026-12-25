import DNF.Work

/-! A learner as finite data. In a stored gate, the table consists of
eight Booleans. All arrays at the interface are vectors, including the
query batch and the replies. The evaluator also accounts for traversal
of the list of previously computed bits. -/
namespace DNF.Stored
open Restriction Boolean
variable {I J : Type} {n q a g : ℕ}

abbrev Pair (α : Type) := α × α
abbrev Table := Pair (Pair (Pair Bool))

def pair {α : Type} (f : Bool → α) : Pair α := (f false,f true)
def get {α : Type} (p : Pair α) (b : Bool) : α := if b then p.2 else p.1

def table (f : Bool → Bool → Bool → Bool) : Table :=
  pair fun i => pair fun j => pair (f i j)
def lookup (t : Table) (i j k : Bool) := get (get (get t i) j) k

theorem lookup_table (f : Bool → Bool → Bool → Bool) : lookup (table f) = f := by
  funext i j k
  cases i <;> cases j <;> cases k <;> rfl

structure GateData (I : Type) (g : ℕ) where
  x : Ref I g
  y : Ref I g
  z : Ref I g
  bits : Table

def packGate (t : Instruction I g) : GateData I g := ⟨t.x,t.y,t.z,table t.table⟩
def unpackGate (p : GateData I g) : Instruction I g := ⟨p.x,p.y,p.z,lookup p.bits⟩

structure Program (I : Type) (g : ℕ) where
  body : List (GateData I g)
  out : Ref I g
  bound : body.length ≤ g

def store (p : Netlist I g) : Program I g :=
  ⟨p.body.map packGate,p.out,by simpa using p.bound⟩
def Program.load (p : Program I g) : Netlist I g :=
  ⟨p.body.map unpackGate,p.out,by simpa using p.bound⟩

@[simp] theorem load_store (p : Netlist I g) : (store p).load = p := by
  have h : (unpackGate ∘ packGate : Instruction I g → _) = id := by
    funext t; simp [unpackGate,packGate,lookup_table]
  simp [store,Program.load,List.map_map,h]

def Program.substitute (p : Program I g) (σ : I → J ⊕ Bool) : Program J g :=
  ⟨p.body.map (fun t => ⟨substRef σ t.x,substRef σ t.y,substRef σ t.z,t.bits⟩),
    substRef σ p.out,by simpa using p.bound⟩

@[simp] theorem substitute_load (p : Program I g) (σ : I → J ⊕ Bool) :
    (p.substitute σ).load = p.load.specialize σ := by
  simp only [Program.load,Program.substitute,Netlist.specialize,List.map_map]
  rfl

/-- Read a backward reference, counting the nodes visited. -/
def scan : List Bool → ℕ → Bool × ℕ
  | [], _ => (false,1)
  | b::_, 0 => (b,1)
  | _::m, i+1 => let r := scan m i; (r.1,r.2+1)

theorem scanned (m : List Bool) (i : ℕ) :
    (scan m i).1 = m[i]?.getD false ∧ (scan m i).2 ≤ i+1 := by
  induction m generalizing i with
  | nil => simp [scan]
  | cons b m ih =>
    cases i with
    | zero => simp [scan]
    | succ i => exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

def read (u : I → Bool) (m : List Bool) : Ref I g → Bool × ℕ
  | .inl i => (u i,1)
  | .inr (.inl b) => (b,1)
  | .inr (.inr j) => scan m j.val

@[simp] theorem read_value (u : I → Bool) (m : List Bool) (i : Ref I g) :
    (read u m i).1 = fetch u m i := by
  rcases i with _|_|j
  · rfl
  · rfl
  · exact (scanned m j.val).1

theorem read_cost (u : I → Bool) (m : List Bool) (i : Ref I g) :
    (read u m i).2 ≤ g+1 := by
  rcases i with _|_|j
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact (scanned m j.val).2.trans (Nat.succ_le_succ j.isLt.le)

def step (u : I → Bool) (s : List Bool × ℕ) (t : GateData I g) : List Bool × ℕ :=
  let x := read u s.1 t.x
  let y := read u s.1 t.y
  let z := read u s.1 t.z
  (lookup t.bits x.1 y.1 z.1 :: s.1,s.2 + x.2 + y.2 + z.2)

def Program.eval (p : Program I g) (u : I → Bool) : Bool × ℕ :=
  let s := p.body.foldl (step u) ([],0)
  let r := read u s.1 p.out
  (r.1,s.2+r.2)

theorem execute (u : I → Bool) (l : List (GateData I g)) (s : List Bool × ℕ) :
    (l.foldl (step u) s).1 = (l.map unpackGate).foldl (runStep u) s.1 ∧
    (l.foldl (step u) s).2 ≤ s.2 + 3*l.length*(g+1) := by
  induction l generalizing s with
  | nil => simp
  | cons t l ih =>
    obtain ⟨e,b⟩ := ih (step u s t)
    refine ⟨?_,?_⟩
    · simpa only [step,read_value,List.map_cons,List.foldl_cons,runStep,unpackGate] using e
    rw [List.foldl_cons,List.length_cons,mul_add 3 l.length 1,mul_one,add_mul]
    exact b.trans (by
      dsimp only [step]
      have := read_cost u s.1 t.x
      have := read_cost u s.1 t.y
      have := read_cost u s.1 t.z
      omega)

theorem Program.correct (p : Program I g) (u : I → Bool) :
    (p.eval u).1 = p.load.eval u ∧ (p.eval u).2 ≤ (3*g+1)*(g+1) := by
  obtain ⟨e,h⟩ := execute u p.body ([],0)
  refine ⟨(read_value ..).trans (congrArg (fun m => fetch u m p.out) e),?_⟩
  rw [add_mul,one_mul]
  simp only [zero_add] at h
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 p.bound)))
    (read_cost ..)

structure Image (n q a g : ℕ) where
  address : Vector (Vector (Program (Fin a) g) n) q
  predict : Program (Fin a ⊕ Fin q ⊕ Fin n) g

def save (d : Device n q a g) : Image n q a g :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => store (d.address i j),store d.predict⟩

def Image.load (d : Image n q a g) : Device n q a g :=
  ⟨fun i j => (d.address[i][j]).load,d.predict.load⟩

@[simp] theorem load_save (d : Device n q a g) : (save d).load = d := by
  simp [save,Image.load]

abbrev Bits (a : ℕ) := Vector Bool a
def values (z : Bits a) : Word a := fun i => z[i]

def Image.prepare (d : Image n q a g) (z : Bits a) :
    Vector (Bits n) q × Program (Fin q ⊕ Fin n) g :=
  (Vector.ofFn fun i => Vector.ofFn fun j => (d.address[i][j].eval (values z)).1,
    d.predict.substitute (Sum.elim (Sum.inr ∘ values z) Sum.inl))

def answer (p : Program (Fin q ⊕ Fin n) g) (r : Bits q) : Program (Fin n) g :=
  p.substitute (Sum.elim (Sum.inr ∘ values r) Sum.inl)

theorem Image.prepares (d : Image n q a g) (z : Bits a) :
    (fun i : Fin q => values (d.prepare z).1[i]) = (d.load.prepare (values z)).1 ∧
    (d.prepare z).2.load = (d.load.prepare (values z)).2 := by
  refine ⟨?_,substitute_load ..⟩
  funext i j
  simp [Image.prepare,values,Program.correct,Device.prepare,Image.load]

theorem Image.predicts (d : Image n q a g) (z : Bits a) (r : Bits q) (x : Bits n) :
    let p := answer (d.prepare z).2 r
    (p.eval (values x)).1 = d.load.predict.eval
      (Sum.elim (values z) (Sum.elim (values r) (values x))) ∧
    (p.eval (values x)).2 ≤ (3*g+1)*(g+1) := by
  let p := answer (d.prepare z).2 r
  refine (p.correct (values x)).imp_left (fun h => h.trans ?_)
  rw [← Device.predicts,deliver]
  simp only [p,answer,substitute_load,(d.prepares z).2]

@[simp] theorem values_ofFn (x : Word n) : values (Vector.ofFn x) = x := by
  funext i; simp [values]

def Image.points (d : Image n q a g) (z : Word a) (i : Fin q) : Word n :=
  values (d.prepare (Vector.ofFn z)).1[i]

theorem Image.points_eq (d : Image n q a g) (z : Word a) :
    d.points z = (d.load.prepare z).1 := by
  simpa only [values_ofFn] using (d.prepares (Vector.ofFn z)).1

def Image.probes (d : Image n q a g) (z : Bits a) (r : Bits q) (x : Bits n) :=
  let p := (d.prepare z).2
  a + q + ((∑ i : Fin q, ∑ j : Fin n, (d.address[i][j].eval (values z)).2) +
    (3*d.predict.body.length+1) + (3*p.body.length+1) +
    ((answer p r).eval (values x)).2)

theorem Image.probes_le (d : Image n q a g) (z : Bits a) (r : Bits q) (x : Bits n) :
    d.probes z r x ≤ work n q a g ^ 2 := by
  let c := (3*g+1)*(g+1)
  have addr : (∑ i : Fin q, ∑ j : Fin n, (d.address[i][j].eval (values z)).2) ≤ q*n*c := by
    refine le_trans (b := ∑ _ : Fin q, ∑ _ : Fin n, c) ?_ ?_
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        ((d.address[i][j]).correct _).2
    · simp [mul_assoc]
  have one : 3*g+1 ≤ c := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have sub {I : Type} (p : Program I g) : 3*p.body.length+1 ≤ c :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ p.bound)).trans one
  have last : ((answer (d.prepare z).2 r).eval (values x)).2 ≤ c := (d.predicts z r x).2
  have le : g+1 ≤ work n q a g := by unfold work; rw [add_mul]; omega
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul_left (work n q a g) le)
  dsimp only [work,Image.probes]
  rw [add_mul (a+q),mul_assoc (q*n+3),add_mul (q*n)]
  have h := sub d.predict
  have k := sub (d.prepare z).2
  have v : a+q ≤ (a+q)*(g+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold c at *
  omega

noncomputable section

def hypothesis (p : Program (Fin n) g) : Hyp (Word n) :=
  ⟨fun x => signOf (p.eval x).1,fun x => by cases h : (p.eval x).1 <;> simp [signOf,h]⟩

theorem hypothesis_eq (p : Program (Fin n) g) : hypothesis p = computed p.load := by
  apply Subtype.ext
  funext x
  exact congrArg signOf (p.correct x).1

def Image.train (d : Image n q a g) (y : Score (Word n)) :=
  (uniform (Word a)).bind fun z =>
    (Oracle.oracle y (d.points z)).map fun r =>
      hypothesis (answer (d.prepare (Vector.ofFn z)).2 (Vector.ofFn r))

theorem Image.train_eq (d : Image n q a g) (y : Score (Word n)) :
    d.train y = (uniform _).bind fun z => query (d.load.prepare z) y := by
  have prep (z : Word a) :
      (d.prepare (Vector.ofFn z)).2.load = (d.load.prepare z).2 := by
    simpa only [values_ofFn] using (d.prepares (Vector.ofFn z)).2
  simp only [train,query,points_eq,hypothesis_eq,answer,substitute_load,prep,values_ofFn,deliver]

end
end DNF.Stored

namespace DNF.Cost
open Restriction Stored

/-- Every device bound in the learning theorems also yields a stored
learner with the same output distribution. The squared bound includes
sequential lookups of intermediate bits, even on unsuccessful runs. -/
theorem RunsWithin.stored {Y : Type} {n q t : ℕ} {label : Y → Score (Word n)}
    {μ : Y → Law (Hyp (Word n))} (h : RunsWithin q t label μ) :
    ∃ a g, work n q a g ≤ t ∧ ∃ d : Image n q a g,
      (∀ i f, (uniform _).avg (fun z => f (d.points z i)) = (uniform _).avg f) ∧
      (∀ y, d.train (label y) = μ y) ∧ ∀ z r x, d.probes z r x ≤ t^2 := by
  obtain ⟨a,g,le,d,u,e⟩ := h
  refine ⟨a,g,le,save d,?_,?_,fun z r x =>
    ((save d).probes_le z r x).trans (Nat.pow_le_pow_left le _)⟩
  · simpa only [Image.points_eq,load_save] using u
  · intro y
    rw [Image.train_eq,load_save,e]

end DNF.Cost

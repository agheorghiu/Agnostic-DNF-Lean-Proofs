import DNF.Counts

/-! Uniform programs on a binary stack machine. A cell holds two pointers;
`cat` is a second tag for a pair. Numbers are little-endian stacks with
implicit high zeros. The only digit operations read, pop or push ONE bit.
Sharing an immutable tail never traverses it. `scan` traverses a tree of
concatenations, including every repeated occurrence of a shared subtree.

The two counter instructions are costed with quadratic overhead: counting
the bits on a stack of length k, and running a loop of length k with a
binary index. No arithmetic on learner data is a machine instruction. -/
namespace DNF.Uniform

inductive Data
  | num (n : ℕ)
  | pair (a b : Data)
  | cat (a b : Data)
  deriving Repr, DecidableEq

namespace Data
def fst : Data → Data
  | pair a _ | cat a _ => a
  | num _ => num 0
def snd : Data → Data
  | pair _ b | cat _ b => b
  | num _ => num 0
def val : Data → ℕ
  | num n => n
  | _ => 0
def yes : Data → Bool
  | num 0 => false
  | _ => true
def bit (b : Bool) := num b.toNat
@[simp] theorem yes_bit (b : Bool) : (bit b).yes = b := by cases b <;> rfl

abbrev Job := Data × ℕ
def repeatStep (f : Data → Job) (env : Data) : ℕ → Job → Job
  | 0,z => z
  | i+1,z =>
    let a := repeatStep f env i z
    let b := f (pair (num i) (pair a.1 env))
    (b.1,a.2+b.2+1)

def visit (f : Data → Job) (env : Data) : Data → Data → Job
  | cat a b,x =>
    let y := visit f env a x
    let z := visit f env b y.1
    (z.1,y.2+z.2+1)
  | a,x => let y := f (pair a (pair x env)); (y.1,y.2+1)
end Data

inductive Instr
  | fst | snd | pop | low | push (b : Bool) | length
  deriving Repr

open Data
def Instr.exec (x : Data) : Instr → Job
  | .fst => (x.fst,1)
  | .snd => (x.snd,1)
  | .pop => (num (x.val/2),1)
  | .low => (num (x.val%2),1)
  | .push b => (num (2*x.val+b.toNat),1)
  | .length => (num (Cost.lg x.val),(Cost.lg x.val+1)^2)

inductive Prog
  | arg | zero
  | act (i : Instr) (a : Prog)
  | pair (a b : Prog)
  | cat (a b : Prog)
  | branch (test yes no : Prog)
  | seq (a b : Prog)
  | loop (count start step : Prog)
  | scan (tree start step : Prog)
  deriving Repr

def Prog.run : Prog → Data → Job
  | .arg,x => (x,1)
  | .zero,_ => (num 0,1)
  | .act i a,x =>
    let u := run a x
    let v := i.exec u.1
    (v.1,u.2+v.2+1)
  | .pair a b,x =>
    let u := run a x
    let v := run b x
    (.pair u.1 v.1,u.2+v.2+1)
  | .cat a b,x =>
    let u := run a x
    let v := run b x
    (.cat u.1 v.1,u.2+v.2+1)
  | .branch a b c,x =>
    let u := run a x
    let v := if u.1.yes then run b x else run c x
    (v.1,u.2+v.2+1)
  | .seq a b,x =>
    let u := run a x
    let v := run b u.1
    (v.1,u.2+v.2+1)
  | .loop a b c,x =>
    let u := run a x
    let v := repeatStep (run c) x u.1.val (run b x)
    (v.1,u.2+v.2+(u.1.val+1)^2)
  | .scan a b c,x =>
    let u := run a x
    let v := run b x
    let w := visit (run c) x u.1 v.1
    (w.1,u.2+v.2+w.2+1)

/-- A domain of inputs and the quantity in which time is polynomial.
The machine only gets `input`. In particular it does not see the scale. -/
structure Domain where
  points : Type
  scale : points → ℕ
  input : points → Data
instance : CoeSort Domain Type := ⟨Domain.points⟩

variable {X Y Z : Domain}
def Poly (X : Domain) (v : X → ℕ) := ∃ k : ℕ, ∀ x, v x ≤ (X.scale x + 2)^k

namespace Poly
variable {a b : X → ℕ}
theorem const (n : ℕ) : Poly X (fun _ => n) :=
  ⟨n,fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) n)⟩
theorem scale (X : Domain) : Poly X X.scale := ⟨1,fun x => by simp⟩
theorem mono (h : Poly X a) (e : ∀ x, b x ≤ a x) : Poly X b := by
  obtain ⟨k,h⟩ := h; exact ⟨k,fun x => (e x).trans (h x)⟩
theorem mul (h : Poly X a) (g : Poly X b) : Poly X (fun x => a x * b x) := by
  obtain ⟨k,h⟩ := h; obtain ⟨l,g⟩ := g
  exact ⟨k+l,fun x => by rw [pow_add]; exact Nat.mul_le_mul (h x) (g x)⟩
theorem pow (h : Poly X a) (m : ℕ) : Poly X (fun x => a x ^ m) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k*m,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (h x) _⟩
theorem add (h : Poly X a) (g : Poly X b) : Poly X (fun x => a x + b x) := by
  obtain ⟨k,h⟩ := h; obtain ⟨l,g⟩ := g
  refine ⟨k+l+1,fun x => ?_⟩
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show 2 ≤ X.scale x + 2 by omega))
  rw [mul_two]
  exact Nat.add_le_add ((h x).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    ((g x).trans (Nat.pow_le_pow_right (by omega) (by omega)))
theorem succ (h : Poly X a) : Poly X (fun x => a x+1) := h.add (.const 1)
end Poly

/-- The quantifiers are essential: one finite piece of syntax, one
polynomial degree, then *all* input lengths and data. -/
def Fast (X : Domain) (f : X → Data) :=
  ∃ p : Prog, (∀ x, (p.run (X.input x)).1 = f x) ∧
    Poly X (fun x => (p.run (X.input x)).2)

structure Map (Y X : Domain) where
  fn : Y → X
  size : ∀ y, X.scale (fn y) = Y.scale y
  get : Fast Y (fun y => X.input (fn y))
instance : CoeFun (Map Y X) (fun _ => Y → X) := ⟨Map.fn⟩

variable {a b c : X → Data}
theorem Poly.onMap {n : X → ℕ} (h : Poly X n) (r : Map Y X) :
    Poly Y (fun y => n (r y)) := by
  obtain ⟨k,h⟩ := h; exact ⟨k,fun y => by rw [← r.size]; exact h _⟩

namespace Fast
theorem input (X : Domain) : Fast X X.input := ⟨.arg,fun _ => rfl,.const 1⟩
theorem zero : Fast X (fun _ => num 0) := ⟨.zero,fun _ => rfl,.const 1⟩
theorem eq (h : Fast X a) (e : ∀ x, a x = b x) : Fast X b := funext e ▸ h
theorem onMap (h : Fast X a) (r : Map Y X) : Fast Y (fun y => a (r y)) := by
  obtain ⟨p,hp,tp⟩ := h
  obtain ⟨q,hq,tq⟩ := r.get
  refine ⟨.seq q p,fun y => by simp only [Prog.run,hq,hp],?_⟩
  simp only [Prog.run,hq]
  exact (tq.add (tp.onMap r)).succ
theorem pair (h : Fast X a) (g : Fast X b) : Fast X (fun x => Data.pair (a x) (b x)) := by
  obtain ⟨p,hp,tp⟩ := h; obtain ⟨q,hq,tq⟩ := g
  exact ⟨.pair p q,fun x => by simp only [Prog.run,hp,hq],(tp.add tq).succ⟩
theorem cat (h : Fast X a) (g : Fast X b) : Fast X (fun x => Data.cat (a x) (b x)) := by
  obtain ⟨p,hp,tp⟩ := h; obtain ⟨q,hq,tq⟩ := g
  exact ⟨.cat p q,fun x => by simp only [Prog.run,hp,hq],(tp.add tq).succ⟩
theorem op (h : Fast X a) (i : Instr) (g : Poly X (fun x => (i.exec (a x)).2)) :
    Fast X (fun x => (i.exec (a x)).1) := by
  obtain ⟨p,hp,tp⟩ := h
  refine ⟨.act i p,fun x => by simp only [Prog.run,hp],?_⟩
  simp only [Prog.run,hp]; exact (tp.add g).succ
theorem fst (h : Fast X a) : Fast X (fun x => (a x).fst) := h.op .fst (.const 1)
theorem snd (h : Fast X a) : Fast X (fun x => (a x).snd) := h.op .snd (.const 1)
theorem lit (n : ℕ) : Fast X (fun _ => num n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact zero
    | succ n =>
      apply ((ih ((n+1)/2) (by omega)).op (.push (decide ((n+1)%2 = 1))) (.const 1)).eq
      intro x
      by_cases h : (n+1)%2 = 1 <;> simp [Instr.exec,Data.val,h] <;> omega
theorem const (v : Data) : Fast X (fun _ => v) := by
  induction v with
  | num n => exact lit n
  | pair _ _ h g => exact h.pair g
  | cat _ _ h g => exact h.cat g
end Fast

def Map.comp (r : Map Y X) (s : Map Z Y) : Map Z X :=
  ⟨fun z => r (s z),fun z => (r.size _).trans (s.size z),r.get.onMap s⟩

def restrict (X : Domain) (p : X → Prop) : Domain :=
  ⟨Subtype p,fun x => X.scale x.val,fun x => X.input x.val⟩
def sub (X : Domain) (p : X → Prop) : Map (restrict X p) X := ⟨Subtype.val,fun _ => rfl,.input _⟩

theorem Fast.cases (h : Fast X a) {p : X → Prop} (e : ∀ x, (a x).yes = true ↔ p x)
    (l : ∀ {Y} (r : Map Y X), (∀ y, p (r y)) → Fast Y (fun y => b (r y)))
    (k : ∀ {Y} (r : Map Y X), (∀ y, ¬p (r y)) → Fast Y (fun y => b (r y))) : Fast X b := by
  obtain ⟨f,hf,tf⟩ := h
  obtain ⟨g,hg,d,tg⟩ := l (sub X p) (fun x => x.property)
  obtain ⟨j,hj,m,tj⟩ := k (sub X (fun x => ¬p x)) (fun x => x.property)
  have test (x) : (f.run (X.input x)).1.yes = true ↔ p x := by rw [hf]; exact e x
  refine ⟨.branch f g j,fun x => ?_,?_⟩
  · simp only [Prog.run,hf,e]; split
    · exact hg ⟨x,by first | assumption | exact (test x).mp (by assumption)⟩
    · exact hj ⟨x,by first | assumption | exact mt (test x).mpr (by assumption)⟩
  have a : Poly X (fun x => (X.scale x+2)^d) := ⟨d,fun _ => le_rfl⟩
  have z : Poly X (fun x => (X.scale x+2)^m) := ⟨m,fun _ => le_rfl⟩
  apply (tf.add (a.add z)).succ.mono
  intro x
  simp only [Prog.run,hf,e]
  apply Nat.succ_le_succ; apply Nat.add_le_add_left
  split
  · exact le_trans (tg ⟨x,by first | assumption | exact (test x).mp (by assumption)⟩) (Nat.le_add_right _ _)
  · exact le_trans (tj ⟨x,by first | assumption | exact mt (test x).mpr (by assumption)⟩) (Nat.le_add_left _ _)

/-- `Count` bounds the *value* of a loop count. Values stored in
binary registers can be exponentially larger. -/
structure Count (X : Domain) (n : X → ℕ) : Prop where
  code : Fast X (fun x => num (n x))
  bound : Poly X n

variable {n : X → ℕ}
theorem Count.const (m : ℕ) : Count X (fun _ => m) := ⟨.lit _,.const _⟩
theorem Count.onMap (h : Count X n) (r : Map Y X) : Count Y (fun y => n (r y)) :=
  ⟨h.code.onMap r,h.bound.onMap r⟩

def steps (X : Domain) (n : X → ℕ) (v : X → ℕ → Data) : Domain :=
  ⟨Σ x, Fin (n x),fun y => X.scale y.1,fun y =>
    pair (num y.2.val) (pair (v y.1 y.2.val) (X.input y.1))⟩

theorem Fast.loop (hn : Count X n) (v : X → ℕ → Data)
    (init : Fast X (fun x => v x 0))
    (step : ∀ {Y} (r : Map Y X) (j : Y → ℕ), Count Y j → (∀ y, j y < n (r y)) →
      Fast Y (fun y => v (r y) (j y)) → Fast Y (fun y => v (r y) (j y+1))) :
    Fast X (fun x => v x (n x)) := by
  let Y := steps X n v
  let r : Map Y X := ⟨Sigma.fst,fun _ => rfl,(input Y).snd.snd⟩
  let j : Y → ℕ := fun y => y.2.val
  have hj : Count Y j :=
    ⟨(input Y).fst,(hn.bound.onMap r).mono fun y => y.2.isLt.le⟩
  obtain ⟨f,hf,k,tf⟩ := step r j hj (fun y => y.2.isLt) (input Y).snd.fst
  obtain ⟨g,hg,tg⟩ := hn.code
  obtain ⟨a,ha,ta⟩ := init
  let u (x : X) (i : ℕ) := repeatStep f.run (X.input x) i (a.run (X.input x))
  have ok (x : X) (i : ℕ) (hi : i ≤ n x) :
      (u x i).1 = v x i ∧ (u x i).2 ≤ (a.run (X.input x)).2+i*((X.scale x+2)^k+1) := by
    induction i with
    | zero => exact ⟨ha x,by simp [u,repeatStep]⟩
    | succ i ih =>
      obtain ⟨e,t⟩ := ih (by omega)
      let z : Y := ⟨x,i,hi⟩
      simp only [u,repeatStep] at e t ⊢
      rw [e]
      refine ⟨hf z,?_⟩
      rw [Nat.succ_mul,← add_assoc,← add_assoc]
      exact Nat.succ_le_succ (Nat.add_le_add t (tf z))
  refine ⟨.loop g a f,fun x => ?_,?_⟩
  · simp only [Prog.run,hg,val]; exact (ok x _ le_rfl).1
  have p : Poly X (fun x => (X.scale x+2)^k) := ⟨k,fun _ => le_rfl⟩
  apply ((tg.add (ta.add (hn.bound.mul p.succ))).add (hn.bound.succ.pow 2)).mono
  intro x; simp only [Prog.run,hg,val]
  exact Nat.add_le_add_right (Nat.add_le_add_left (ok x _ le_rfl).2 _) _

end DNF.Uniform

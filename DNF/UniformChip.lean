import DNF.Uniform
import DNF.ChipTotal

/-! Serialize a Boolean circuit as a sequence of elementary wiring and
gate instructions. The dispatcher is a *single* machine program, including
for widths and lengths chosen at run time. -/
namespace DNF.Uniform
open Data Hardware
variable {X Y : Domain} {a b c : X → Data}

theorem Fast.cond (h : Fast X a) (g : Fast X b) (k : Fast X c) :
    Fast X (fun x => if (a x).yes then b x else c x) := by
  apply h.cases (p := fun x => (a x).yes) (fun _ => Iff.rfl)
  · exact fun r t => (g.onMap r).eq fun y => (if_pos (t y)).symm
  · exact fun r t => (k.onMap r).eq fun y => (if_neg (t y)).symm

def cells {A : Type} (f : A → Data) : List A → Data
  | [] => num 0
  | a::l => pair (f a) (cells f l)

def frac (v : Fraction) := pair (num v.1) (pair (num v.2.1) (num v.2.2))
def bus : (P : Port) → P.Value → Data
  | .pin,v => bit v
  | .digits,v => num v
  | .row,v => cells frac v
  | .pair u v,x => pair (bus u x.1) (bus v x.2)

def two {A : Type} (f : A → Data) (v : Stored.Pair A) := pair (f v.1) (f v.2)
def table := two (two (two bit))
def tag : ℕ → Data
  | 0 => num 0
  | n+1 => pair (num 0) (tag n)
def inst (i : ℕ) (d : Data := num 0) := pair (tag i) d
def pick (d b : Data) := if b.yes then d.snd else d.fst
def tree (x p : Data) := pick (pick (pick p x.fst) x.snd.fst) x.snd.snd

def choices (s d : Data) : List Data :=
  let x := s.fst
  let a := s.snd
  [s, pair x.fst a, pair x.snd a, pair d a, pair (tree x d) a,
   pair (num (x.val%2)) a, pair (num (x.val/2)) a, pair (num (2*x.val)) a,
   pair (if x.fst.yes then num (2*x.snd.val+1) else num (2*x.snd.val+0)) a,
   pair (num 0) a, pair (if x.yes then x.fst else frac (0,0,1)) a,
   pair (if x.yes then x.snd else num 0) a,
   pair x s, pair a.fst (pair x a.snd), pair (pair a.fst x) a.snd]

def choose : List Data → Data → Data
  | [], _ => num 0
  | x::l, t => if t.yes then choose l t.snd else x

def dispatch (x : Data) := choose (choices x.snd.fst x.fst.snd) x.fst.fst

private theorem pick_fast (h : Fast X a) (g : Fast X b) :
    Fast X (fun x => pick (a x) (b x)) := g.cond h.snd h.fst

private theorem dispatch_fast (X : Domain) : Fast X (fun x => dispatch (X.input x)) := by
  have i := Fast.input X
  have s := i.snd.fst
  have d := i.fst.snd
  have x := s.fst
  have u := s.snd
  have t := i.fst.fst
  have tr := pick_fast (pick_fast (pick_fast d x.fst) x.snd.fst) x.snd.snd
  have g := x.fst.cond (x.snd.op (.push true) (.const 1)) (x.snd.op (.push false) (.const 1))
  have w := x.cond x.fst (Fast.const (frac (0,0,1)))
  have v := x.cond x.snd Fast.zero
  exact t.cond (t.snd.cond (t.snd.snd.cond (t.snd.snd.snd.cond
    (t.snd.snd.snd.snd.cond (t.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.cond (t.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
    (t.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.cond
      Fast.zero ((u.fst.pair x).pair u.snd)) (u.fst.pair (x.pair u.snd))) (x.pair s))
      (v.pair u)) (w.pair u)) (Fast.zero.pair u)) (g.pair u))
      ((x.op (.push false) (.const 1)).pair u)) ((x.op .pop (.const 1)).pair u))
      ((x.op .low (.const 1)).pair u)) (tr.pair u)) (d.pair u)) (x.snd.pair u))
      (x.fst.pair u)) s

def execute : Data → Data → Data
  | cat f g,s => execute g (execute f s)
  | t,s => dispatch (pair t (pair s (num 0)))
def leaves : Data → ℕ
  | cat f g => leaves f + leaves g
  | _ => 1

private theorem visit_ok (p : Prog) (k : ℕ) (h : ∀ x, (p.run x).1 = dispatch x)
    (t : ∀ x, (p.run x).2 ≤ k) (x e s : Data) :
    let a := visit p.run e x s
    a.1 = execute x s ∧ a.2+1 ≤ leaves x * (k+2) := by
  induction x generalizing s with
  | cat f g i j =>
    simp only [visit,execute,leaves,add_mul]
    obtain ⟨a,b⟩ := i s
    obtain ⟨c,d⟩ := j (visit p.run e f s).1
    exact ⟨c.trans (congrArg _ a),by omega⟩
  | _ =>
    simp only [visit,execute,leaves,one_mul,h]
    exact ⟨rfl,Nat.succ_le_succ (Nat.succ_le_succ (t _))⟩

theorem Fast.exec (h : Fast X a) (g : Fast X b) (k : Poly X (fun x => leaves (a x))) :
    Fast X (fun x => execute (a x) (b x)) := by
  obtain ⟨p,hp,m,tp⟩ := dispatch_fast ⟨Data,fun _ => 0,id⟩
  obtain ⟨f,hf,tf⟩ := h
  obtain ⟨z,hz,tz⟩ := g
  have v := visit_ok p (2^m) hp tp
  refine ⟨.scan f z p,fun x => ?_,?_⟩
  · simp only [Prog.run,hf,hz]; exact (v ..).1
  apply ((tf.add tz).add (k.mul (.const (2^m+2)))).mono
  intro x
  simp only [Prog.run,hf,hz,add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (v _ _ _).2 _) _

def image {P Q : Port} : Chip P Q → Data
  | .pass | .cons => inst 0
  | .left => inst 1
  | .right => inst 2
  | .pipe f g => cat (image f) (image g)
  | .fork f g => cat (inst 12) (cat (image f) (cat (inst 13) (cat (image g) (inst 14))))
  | .fixed b => inst 3 (bit b)
  | .logic t => inst 4 (table t)
  | .lit i => inst 3 (num i)
  | .low => inst 5
  | .drop => inst 6
  | .shift => inst 7
  | .push => inst 8
  | .empty => inst 9
  | .head => inst 10
  | .tail => inst 11

variable {P Q R : Port}
theorem image_size (c : Chip P Q) : leaves (image c) ≤ 3*c.size := by
  induction c <;> simp only [image,leaves,inst,Chip.size] <;> omega

private theorem readPair {A : Type} (f : A → Data) (p : Stored.Pair A) (b : Bool) :
    pick (two f p) (bit b) = f (Stored.get p b) := by cases b <;> rfl

set_option maxRecDepth 4000 in
theorem image_ok (c : Chip P Q) (x : P.Value) (s : Data) :
    execute (image c) (pair (bus P x) s) = pair (bus Q (c.run x)) s := by
  induction c generalizing s with
  | pipe f g a b => rw [image,execute,a,b,Chip.run]
  | fork f g a b =>
    change execute (inst 14) (execute (image g) (execute (inst 13)
      (execute (image f) (pair (bus _ x) (pair (bus _ x) s))))) = _
    rw [a]
    change execute (inst 14) (execute (image g) (pair (bus _ x) (pair (bus _ (f.run x)) s))) = _
    rw [b]; rfl
  | logic t =>
    change pair (pick (pick (pick (two (two (two bit)) t) (bit x.1)) (bit x.2.1))
      (bit x.2.2)) s = _
    rw [readPair,readPair,readPair]; rfl
  | low =>
    change pair (num ((x:ℕ)%2)) s = pair (num (decide ((x:ℕ)%2 = 1)).toNat) s
    rw [Chip.digit]
  | push => rcases x with ⟨_|_,n⟩ <;> rfl
  | head => cases x <;> rfl
  | tail => cases x <;> rfl
  | _ => rfl

/-- A certificate for the uniform generation of a circuit. -/
def Generates (X : Domain) {P Q : Port} (c : X → Chip P Q) :=
  Fast X (fun x => image (c x))

namespace Generates
variable {u : X → Chip P Q} {v : X → Chip Q R} {z : X → Chip P R}
theorem const (c : Chip P Q) : Generates X (fun _ => c) := Fast.const _
theorem onMap (h : Generates X u) (r : Map Y X) :
    Generates Y (fun y => u (r y)) := Fast.onMap h r
theorem pipe (h : Generates X u) (g : Generates X v) :
    Generates X (fun x => .pipe (u x) (v x)) := Fast.cat h g
theorem fork (h : Generates X u) (g : Generates X z) :
    Generates X (fun x => .fork (u x) (z x)) :=
  (Fast.const _).cat (Fast.cat h ((Fast.const _).cat (Fast.cat g (.const _))))
theorem run (h : Generates X u) (len : Poly X (fun x => (u x).size))
    {w : X → P.Value} (g : Fast X (fun x => bus P (w x))) :
    Fast X (fun x => bus Q ((u x).run (w x))) :=
  (Fast.exec h (g.pair Fast.zero) (((Poly.const 3).mul len).mono fun x =>
    image_size (u x))).fst.eq fun x => by rw [image_ok]; rfl
end Generates
end DNF.Uniform

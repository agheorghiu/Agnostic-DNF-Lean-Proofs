import DNF.UniformBatch

/-! A public interface for uniform learning. The four finite programs
compute the tape lengths, write all addresses, return the selected
code, and evaluate it. The last program receives only the returned
code, the dimension and a new word. -/
namespace DNF.Uniform
open Restriction Data

def word {n : ℕ} (x : Word n) := num (rank x)
def addresses {n q : ℕ} (a : Fin q → Word n) := array q (word ∘ a)
def lookup : Data → ℕ → Data
  | a,0 => a.fst
  | a,i+1 => lookup a.snd i
def decode (n : ℕ) (u : Data) : Word n :=
  if h : u.val < Numbered.size (Word n) then Numbered.code.symm ⟨u.val,h⟩ else fun _ => false

theorem decode_word {n : ℕ} (u : Word n) : decode n (word u) = u := by
  rw [decode,dif_pos (show (word u).val < _ from (Numbered.code u).isLt)]
  exact Numbered.code.symm_apply_apply _

theorem lookup_array {q : ℕ} (a : Fin q → Data) (j : Fin q) :
    lookup (array q a) j.val = a j := by
  have h (l : List Data) (k : ℕ) (e : k < l.length) : lookup (cells id l) k = l[k] := by
    induction l generalizing k with
    | nil => simp at e
    | cons x l ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih _ (Nat.lt_of_succ_lt_succ e)
  simpa [array] using h (List.ofFn a) j.val (by simp)

structure Machine where
  lengths : Prog
  prepare : Prog
  train : Prog
  predict : Prog

namespace Machine
variable {n c q T : ℕ} (M : Machine) (u : Data)

def sites (n q : ℕ) (z : Word c) (i : Fin q) :=
  decode n (lookup (M.prepare.run (pair (word z) u)).1 i.val)
def build (z : Word c) (r : Word q) := M.train.run (pair (word r) (pair (word z) u))
def evaluate (a : Data) (x : Word n) := M.predict.run (pair a (pair (num n) (word x)))
def time (z : Word c) (r : Word q) (x : Word n) :=
  (M.lengths.run u).2 + (M.prepare.run (pair (word z) u)).2 +
    (M.build u z r).2 + (M.evaluate (M.build u z r).1 x).2 + c + q*(n+1) + n

structure Implements (d : Run.Learner n) (T : ℕ) : Prop where
  schedule : (M.lengths.run u).1 = pair (num d.coins) (num d.queries)
  batch : ∀ z, (M.prepare.run (pair (word z) u)).1 = addresses (d.prepare z).1
  correct : ∀ z r x, (M.evaluate (M.build u z r).1 x).1 = bit ((d.prepare z).2 r x)
  bound : ∀ (z : Word d.coins) (r : Word d.queries) (x : Word n), M.time u z r x ≤ T
  circuit : ∀ (z : Word d.coins) (r : Word d.queries), ∃ a : Hardware.Predictor,
    (M.build u z r).1 = image a ∧ a.size ≤ T ∧ ∀ x, Hardware.predict a x = (d.prepare z).2 r x

noncomputable def output (c q : ℕ) (y : Score (Word n)) : Law Data :=
  (uniform (Word c)).bind fun z => (Oracle.oracle y (M.sites u n q z)).map
    (fun r => (M.build u z r).1)
noncomputable def model (n : ℕ) (a : Data) : Hyp (Word n) :=
  Run.hypothesis fun x => (M.evaluate a x).1.yes

variable {M u} {d : Run.Learner n}
theorem Implements.address (h : M.Implements u d T) (z : Word d.coins) :
    M.sites u n d.queries z = (d.prepare z).1 := by
  funext i; rw [sites,h.batch,addresses,lookup_array]; exact decode_word _

theorem Implements.law (h : M.Implements u d T) (y : Score (Word n)) :
    (M.output u d.coins d.queries y).map (M.model n) = d.train y := by
  apply Law.same
  intro f
  simp only [output,Run.Learner.train,Law.avg_bind,Law.avg_map,h.address,Function.comp_apply]
  apply Law.congr; intro z; apply Law.congr; intro r
  apply congrArg f
  apply congrArg Run.hypothesis
  funext x; rw [h.correct,yes_bit]

theorem Implements.more (h : M.Implements u d T) {t : ℕ} (e : T ≤ t) : M.Implements u d t := by
  refine ⟨h.schedule,h.batch,h.correct,fun z r x => (h.bound z r x).trans e,fun z r => ?_⟩
  obtain ⟨a,g,b,c⟩ := h.circuit z r
  exact ⟨a,g,b.trans e,c⟩
end Machine

variable {X : Domain} {n : X → ℕ} {d : ∀ x, Run.Learner (n x)}

def append (X : Domain) (n : X → ℕ) : Domain :=
  ⟨Σ x, Word (n x),fun a => X.scale a.1,fun a => pair (word a.2) (X.input a.1)⟩
def drop (X : Domain) (n : X → ℕ) : Map (append X n) X :=
  ⟨Sigma.fst,fun _ => rfl,(Fast.input _).snd⟩
theorem received (c : Count X n) : Idx (append X n) (fun y => y.2) :=
  .ofCode (c.word.onMap (drop X n)) (Fast.input _).fst

/-- The evaluator's input has no reference to the training environment.
The evidence about its code and the time scale stays in the domain. -/
def prediction (X : Domain) (n : X → ℕ) (a : X → Hardware.Predictor) : Domain :=
  ⟨Σ x, Word (n x),fun y => X.scale y.1,fun y =>
    pair (image (a y.1)) (pair (num (n y.1)) (word y.2))⟩

theorem evaluator (c : Count X n) {a : X → Hardware.Predictor}
    (h : Poly X (fun x => (a x).size)) :
    Fast (prediction X n a) (fun y => bit (Hardware.predict (a y.1) y.2)) := by
  let Y := prediction X n a
  have g : Generates Y (fun y => a y.1) := (Fast.input Y).fst
  have s : Count Y (fun y => n y.1) :=
    ⟨(Fast.input Y).snd.fst,c.bound.onMap (drop X n)⟩
  have u : Idx Y (fun y => y.2) := .ofCode s.word (Fast.input Y).snd.snd
  exact (g.predict (h.onMap (drop X n)) s u).bool.bitCode

set_option maxHeartbeats 700000 in
theorem Trains.uniform (h : Trains X d) :
    ∃ M : Machine, ∃ k : ℕ, ∀ x, M.Implements (X.input x) (d x) ((X.scale x + 2)^k) := by
  let c (x : X) := (d x).coins
  let Y := append X c
  let u := drop X c
  let q (y : Y) := (d y.1).queries
  let Z := append Y q
  let v := drop Y q
  let f := u.comp v
  have seed := received h.coins
  have count := h.queries.onMap u
  have sites : Tab Y (fun y => word ∘ ((d y.1).prepare y.2).1) := by
    apply Tab.make count
    intro A r i ci
    exact (h.sites (u.comp r) _ i (seed.onMap r) (.fin ci.big)).codeFast
  obtain ⟨a,hg,hs,ha⟩ := h.fit f (seed.onMap v) (received count)
  obtain ⟨p,hp,tp⟩ := h.coins.code.pair h.queries.code
  obtain ⟨b,hb,tb⟩ := sites
  obtain ⟨t,ht,tt⟩ := hg
  obtain ⟨e,he,te⟩ := evaluator (h.dim.onMap f) hs
  let M : Machine := ⟨p,b,t,e⟩
  let A := append Z (fun z => n (f z))
  let r := drop Z (fun z => n (f z))
  let l := f.comp r
  have time : Poly A (fun x => M.time (X.input x.1.1.1) x.1.1.2 x.1.2 x.2) := by
    have s := (tp.onMap l).add (tb.onMap (v.comp r))
    have m := ((s.add (tt.onMap r)).add
      (show Poly A (fun x => (e.run (pair (image (a x.1)) (pair (num (n (f x.1))) (word x.2)))).2)
        from te))
    apply (((m.add (h.coins.bound.onMap l)).add
      ((h.queries.bound.mul h.dim.bound.succ).onMap l)).add (h.dim.bound.onMap l)).mono
    intro x
    have w : (M.build (X.input x.1.1.1) x.1.1.2 x.1.2).1 = image (a x.1) := ht x.1
    rw [Machine.time,w]; exact le_rfl
  obtain ⟨k,hk⟩ := time.add (hs.onMap r)
  refine ⟨M,k,fun x => ⟨hp x,fun z => hb ⟨x,z⟩,?_,fun z i j =>
    (Nat.le_add_right ..).trans (hk ⟨⟨⟨x,z⟩,i⟩,j⟩),?_⟩⟩
  · intro z i j
    let s : Z := ⟨⟨x,z⟩,i⟩
    have w : (M.build (X.input x) z i).1 = image (a s) := ht s
    rw [w]; exact (he ⟨s,j⟩).trans (congrArg bit (ha s j))
  intro z i
  let s : Z := ⟨⟨x,z⟩,i⟩
  exact ⟨a s,ht s,(Nat.le_add_left ..).trans (hk ⟨s,fun _ => false⟩),ha s⟩
end DNF.Uniform

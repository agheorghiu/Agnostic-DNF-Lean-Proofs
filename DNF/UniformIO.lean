import DNF.UniformMachine

/-! The external words have ordinary binary coordinates. Bound the
serialized predictor even if every shared subtree is copied out. -/
namespace DNF.Uniform
open Data Restriction Hardware
variable {n t : ℕ}

theorem word_bits (x : Word n) : Cost.lg (word x).val ≤ n :=
  Cost.c2 (Numbered.code x).isLt

theorem word_digit (x : Word n) (j : Fin n) : (word x).val.testBit j.val = x j := by
  let f (i : Fin n) : Fin 2 := Numbered.code (x i)
  have a : (word x).val / 2^j.val % 2 = (finTwoEquiv.symm (x j)).val :=
    congrArg (fun u => (u j).val) (finFunctionFinEquiv.symm_apply_apply f)
  rw [Nat.testBit_to_div_mod,a]; cases x j <;> rfl

theorem Machine.Implements.queryBit {M : Machine} {u : Data} {d : Run.Learner n}
    (h : M.Implements u d t) (z : Word d.coins) (i : Fin d.queries) (j : Fin n) :
    (lookup (M.prepare.run (pair (word z) u)).1 i.val).val.testBit j.val =
      (d.prepare z).1 i j := by
  rw [h.batch,addresses,lookup_array]; exact word_digit ..

/-- Two bits per constructor. A binary integer of length `l` is prefixed
by `l` ones and a zero. The measure counts the entire unshared tree. -/
def volume : Data → ℕ
  | num i => 2*Cost.lg i+3
  | pair x y | cat x y => volume x + volume y + 2

private theorem dataBit (b : Bool) : volume (bit b) ≤ 5 := by
  have a : b.toNat ≤ 1 := by cases b <;> decide
  have := (Cost.lg_le _).trans a
  rw [bit,volume]; omega
private theorem dataTable (v : Stored.Table) : volume (table v) ≤ 54 := by
  have bound {A : Type} {f : A → Data} {k : ℕ} (h : ∀ a, volume (f a) ≤ k)
      (x : Stored.Pair A) : volume (two f x) ≤ k+k+2 :=
    Nat.add_le_add_right (Nat.add_le_add (h _) (h _)) _
  exact bound (bound (bound dataBit)) v

private theorem dataTag (i : ℕ) : volume (tag i) = 5*i+3 := by
  have e := Nat.eq_zero_of_le_zero (Cost.lg_le 0)
  induction i with
  | zero => rw [tag,volume,e]
  | succ i ih =>
    rw [tag,volume,ih,volume,e]
    omega

theorem image_bits {P Q : Port} (c : Chip P Q) : volume (image c) ≤ 256*c.size := by
  have e := Nat.eq_zero_of_le_zero (Cost.lg_le 0)
  induction c with
  | fixed b =>
    have := dataBit b
    simp only [image,inst,volume,dataTag,Chip.size]; omega
  | logic v =>
    have := dataTable v
    simp only [image,inst,volume,dataTag,Chip.size]; omega
  | lit i =>
    have := Cost.lg_le i
    simp only [image,inst,volume,dataTag,Chip.size]; omega
  | _ => simp only [image,inst,e,volume,dataTag,Chip.size]; omega

theorem Machine.Implements.outputBits {M : Machine} {u : Data} {d : Run.Learner n}
    (h : M.Implements u d t) (z : Word d.coins) (r : Word d.queries) :
    volume (M.build u z r).1 ≤ 256*t := by
  obtain ⟨a,g,b,_⟩ := h.circuit z r
  rw [g]; exact (image_bits a).trans (Nat.mul_le_mul_left _ b)

/-- The returned image represents a circuit with at most `t` ordinary
three-input gates, even when all the wiring is resolved. -/
theorem Machine.Implements.gates {M : Machine} {u : Data} {d : Run.Learner n}
    (h : M.Implements u d t) (z : Word d.coins) (r : Word d.queries) :
    ∃ a : Predictor, (M.build u z r).1 = image a ∧ a.size ≤ t ∧
      (save n t a).body.length ≤ t ∧
      ∀ x : Word n, (M.evaluate (M.build u z r).1 x).1 = bit (((save n t a).eval x).1) := by
  obtain ⟨a,g,b,v⟩ := h.circuit z r
  refine ⟨a,g,b,(save n t a).bound,fun x => ?_⟩
  rw [h.correct,save_ok a b,v]

theorem word_volume (v : Word n) : volume (word v) ≤ 2*n+3 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (word_bits v)) 3

theorem address_volume {q : ℕ} (a : Fin q → Word n) :
    volume (addresses a) ≤ 5*(q*(n+1))+3 := by
  have aux (l : List (Word n)) : volume (cells word l) ≤ 5*(l.length*(n+1))+3 := by
    induction l with
    | nil => simp [cells,volume,Nat.eq_zero_of_le_zero (Cost.lg_le 0)]
    | cons v l ih =>
      rw [cells,volume,List.length_cons,Nat.add_mul l.length 1,one_mul]
      have := word_volume v
      omega
  have map (l : List (Word n)) : cells id (l.map word) = cells word l := by
    induction l <;> simp_all only [List.map_nil,List.map_cons,cells,id_eq]
  simpa only [addresses,array,← List.map_ofFn,map,List.length_ofFn] using
    aux (List.ofFn a)

/-- In addition to machine steps and the raw oracle traffic, charge one
unit per bit of every input and output of the four programs. This counts
the predictor both when written and when read back, with no sharing. -/
def Machine.total {c q : ℕ} (M : Machine) (u : Data) (z : Word c) (r : Word q) (x : Word n) :=
  let seed := pair (word z) u
  let code := (M.build u z r).1
  M.time u z r x +
    volume u + volume (M.lengths.run u).1 +
    volume seed + volume (M.prepare.run seed).1 +
    volume (pair (word r) seed) + volume code +
    volume (pair code (pair (num n) (word x))) + volume (M.evaluate code x).1

theorem Machine.Implements.total_le {M : Machine} {u : Data} {d : Run.Learner n}
    (h : M.Implements u d t) (z : Word d.coins) (r : Word d.queries) (x : Word n) :
    M.total u z r x ≤ 1024*(t + volume u + 1) := by
  have b := h.bound z r x
  have s : d.coins + d.queries*(n+1) + n ≤ t := by
    rw [Machine.time] at b; omega
  have hr : d.queries ≤ d.queries*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have a := address_volume ((d.prepare z).1)
  have v := dataBit ((d.prepare z).2 r x)
  have o := h.outputBits z r
  have l := Cost.lg_le d.coins
  have m := Cost.lg_le d.queries
  have k := Cost.lg_le n
  have i := word_volume z
  have j := word_volume r
  have y := word_volume x
  simp only [Machine.total,h.schedule,h.batch,h.correct,volume]
  omega

end DNF.Uniform

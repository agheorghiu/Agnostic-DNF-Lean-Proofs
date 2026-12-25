import DNF.EmitBits

/-! Generate the expressions for a candidate on a line. The bucket signs
depend on the values in the data registers. In a description, membership
and rank in the union of the decoded supports determine the wiring. -/
namespace DNF.Emit
open Restriction Run Bucket
variable {n d l q b k r B t R : ℕ} {m : Memory} {I S P J : Type}

def coefficient (y : Word l → Code) (a : Word l) :=
  Code.gate .div (sum fun z => Code.gate .mul (y z) (parity (flag ∘ a) (flag ∘ z)))
    (.num (2^l))

def recover (addr : Fin n ↪ Word d) (c : Bins n q) (y : Index q d → Word l → Code)
    (a : Word l) : Fin n → Code :=
  let f := fun i => coefficient (y i) a
  let v := fun i => Code.gate .lt (.gate .mul (f i) (f none)) (.num 0)
  fun i => both (v (some (c i,none))) (equal (fun j => v (some (c i,some j))) (addr i))

def union (E : J → Fin n → Code) (v : Fin t → Option J) (i : Fin n) :=
  someBit fun j => (v j).elim (flag false) (fun a => E a i)

def ranked (u : Fin n → Code) (i : Fin k) (j : Fin n) :=
  both (u j) (.gate .eq (sum fun a => both (u a) (flag (decide (a < j)))) (.num i.val))

def wire (u : Fin n → Code) (w : Local.Wire k k) (x : Fin n → Code) (i : Fin k) :=
  (w i).elim flag fun j => someBit fun a => both (ranked u j a) (x a)

abbrev Search (n : ℕ) (S P I : Type) :=
  S → (P → Code) → I → (Fin n → Code) → Code → Code

def Correct (R : ℕ) (a : Finder n S P I) (p : Search n S P I) :=
  ∀ (m : Memory) s y d i z x g v, (∀ j, Good m R 4 (y j) (d j)) →
    Bits m R 2 z x → Good m R 2 g v → Good m R 60 (p s y i z g) (a.value s d i x v)

def parities (p : Plan n) (r : ℕ) :
    Search n (Fin r → Tape p) (Parity.Addresses p r) (Parity.Candidates p r) :=
  fun s d i x _ => parity
    (i.elim (fun _ => flag false) (fun j => recover p.addr (s j.1).1 (fun a z => d (j.1,a,z)) j.2)) x

def descriptions (p : Plan n) (b k t r B : ℕ) [NeZero b] :
    Search n (Fin r → Local.Trial p b) (Fin r × Position p)
      (Local.Index (Naming.Templates k) p k t r B) :=
  let book := library n k
  fun s d =>
    let E := fun j : Fin r × Word p.l =>
      recover p.addr (s j.1).2.2.1 (fun i z => d (j.1,i,z)) j.2
    Sum.elim (fun i _ w => i.elim (unary .neg (.num 1)) (fun j =>
      unary .sign (.gate .add (.gate .sub (.gate .mul w (.num B)) (.num j.val)) (.num B))))
      (fun i x _ => Code.gate .mul (parity (E i.2.1) x)
        (table (book i.2.2.1) (wire (union E i.1) i.2.2.2 x)))

variable [hr : Fact (4 ≤ R)]

theorem coefficient_ok {y : Word l → Code} {v : Word l → ℚ} (hl : 2^l ≤ R)
    (h : ∀ z, Good m R 4 (y z) (v z)) (a : Word l) :
    Good m R 10 (coefficient y a) (Run.coefficient v a) := by
  have hc : Fintype.card (Word l) ≤ R := by simpa [Word,Fintype.card_fun] using hl
  apply ((Good.sum hc fun z => (h z).two .mul ((Bits.fixed a).parity (.fixed z)
    (Nat.lt_two_pow_self.le.trans hl))).two .div (Good.num hl)).revalue
  simp only [Run.coefficient,Arithmetic.Op.apply,Nat.cast_pow,Nat.cast_ofNat]

theorem recover_ok (addr : Fin n ↪ Word d) (c : Bins n q) (hd : d ≤ R) (hl : 2^l ≤ R)
    {y : Index q d → Word l → Code} {v : Index q d → Word l → ℚ}
    (h : ∀ i z, Good m R 4 (y i z) (v i z)) (a : Word l) :
    Bits m R 17 (recover addr c y a) (Run.recover addr c v a) := by
  let f := fun i => coefficient (y i) a
  let g := fun i => Run.coefficient (v i) a
  let w := fun i => Code.gate .lt (.gate .mul (f i) (f none)) (.num 0)
  let u := fun i => decide (g i * g none < 0)
  have hw (i) : Good m R 12 (w i) (bit (u i)) :=
    ((coefficient_ok hl (h i) a).two .mul (coefficient_ok hl (h none) a)).lt .zero
  rw [Run.recover,cache_eq]
  intro i
  have hs : Bits m R 12 (fun j => w (some (c i,some j))) (fun j => u (some (c i,some j))) :=
    fun _ => hw _
  exact (hw (some (c i,none))).both (hs.equal hd (addr i))

theorem union_ok {E : J → Fin n → Code} {V : J → Word n} (h : ∀ j, Bits m R 17 (E j) (V j))
    (ht : t ≤ R) (v : Fin t → Option J) (i : Fin n) :
    Good m R 22 (union E v i) (bit (decide (i ∈ Local.unionOf (support ∘ V) v))) := by
  let p := fun j => i ∈ ((v j).map (support ∘ V)).getD ∅
  refine (Good.any (by simpa using ht : Fintype.card (Fin t) ≤ R) (p := p)
    (t := fun j => (v j).elim (flag false) (fun a => E a i)) ?_).revalue ?_
  · intro j
    simp only [p]
    cases v j with
    | none => simpa using (Good.bool (R := R) (m := m) false).up (by decide : 1 ≤ 17)
    | some a => simpa [support] using h a i
  · simp [bit,Local.unionOf,p]

theorem ranked_ok {u : Fin n → Code} {U : Description.Names n}
    (h : ∀ j, Good m R 22 (u j) (bit (decide (j ∈ U))))
    (hn : n ≤ R) (hk : k ≤ R) (i : Fin k) (j : Fin n) :
    Good m R 27 (ranked u i j) (bit (decide (Local.labels k U i = some j))) := by
  have count : Good m R 25 (sum fun a => both (u a) (flag (decide (a < j))))
      (U.filter (· < j)).card := by
    apply (Good.sum (I := Fin n) (by simpa using hn) fun a =>
      (h a).both (.bool (decide (a < j)))).revalue
    have e : (Finset.univ.filter fun a => a ∈ U ∧ a < j) = U.filter (· < j) := by ext; simp
    simp [bit,Finset.sum_boole,e]
  apply ((h j).both (count.eq (Good.num (i.isLt.le.trans hk)))).revalue
  simp [bit,Arithmetic.label_iff]

theorem wire_ok {u x : Fin n → Code} {U : Description.Names n} {z : Word n}
    (h : ∀ j, Good m R 22 (u j) (bit (decide (j ∈ U)))) (hx : Bits m R 2 x z)
    (hn : n ≤ R) (hk : k ≤ R) (w : Local.Wire k k) :
    Bits m R 33 (wire u w x) (Local.applyWire k U w z) := by
  intro i
  simp only [wire,Local.applyWire]
  cases w i with
  | inl y => exact (Good.bool y).up (by decide)
  | inr j =>
    refine (Good.any (I := Fin n) (by simpa using hn)
      (p := fun a => Local.labels k U j = some a ∧ z a = true)
      (t := fun a => both (ranked u j a) (x a)) ?_).revalue ?_
    · intro a
      exact ((ranked_ok h hn hk j a).both (hx a)).revalue (by simp)
    · cases e : Local.labels k U j <;> simp [e]

theorem parities_ok (p : Plan n) (hn : n ≤ R) (hd : p.d ≤ R) (hl : 0 < r → 2^p.l ≤ R) :
    Correct R (Run.parities p r) (parities p r) := by
  intro m s y v i z x g w h hz _
  cases i with
  | none => exact ((Bits.fixed (fun _ => false)).parity hz hn).up (by decide)
  | some j =>
    have h' := recover_ok p.addr (s j.1).1 hd (hl (Nat.zero_lt_of_lt j.1.isLt))
      (y := fun a u => y (j.1,a,u)) (v := fun a u => v (j.1,a,u)) (fun _ _ => h _) j.2
    exact (h'.parity hz hn).up (by decide)

theorem descriptions_ok (p : Plan n) [NeZero b] (hn : n ≤ R) (hd : p.d ≤ R)
    (hl : 0 < r → 2^p.l ≤ R) (hk : 2^k ≤ R) (hb : 2*B ≤ R) :
    Correct R (Run.descriptions p b k t r B) (descriptions p b k t r B) := by
  intro m s y v i z x g w h hz hw
  rcases i with (_|j)|i
  · exact (Good.one.uni .neg).up (by decide)
  · have num := Good.num (m := m) (show B ≤ R by omega)
    have a := Good.num (m := m) (show j.val ≤ R by omega)
    exact ((((hw.two .mul num).two .sub a).two .add num).uni .sign).up (by decide)
  let E := fun j : Fin r × Word p.l =>
    recover p.addr (s j.1).2.2.1 (fun i u => y (j.1,i,u)) j.2
  let V := fun j : Fin r × Word p.l =>
    Run.recover p.addr (s j.1).2.2.1 (fun i u => v (j.1,i,u)) j.2
  have hv (j) : Bits m R 17 (E j) (V j) :=
    recover_ok _ _ hd (hl (Nat.zero_lt_of_lt j.1.isLt)) (fun _ _ => h _) _
  have kR := Nat.lt_two_pow_self.le.trans hk
  have u := union_ok hv ((Nat.div_le_self k t).trans kR) i.1
  have w' := (wire_ok u hz hn kR i.2.2.2).table hk (library n k i.2.2.1)
  have freq : Local.freq (support (V i.2.1)) = V i.2.1 := by funext; simp [Local.freq,support]
  apply (((hv i.2.1).parity hz hn).two .mul w').up (by decide) |>.revalue
  change character (V i.2.1) x * bit _ = character (Local.freq (support (V i.2.1))) x * _
  rw [freq]
  rfl

end DNF.Emit

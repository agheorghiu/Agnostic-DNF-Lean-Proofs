import DNF.RandomInput

/-! The affine subspaces, hash bins, and restrictions are input bits.
Both the actual query points and decoding are charged to the circuit. -/
noncomputable section
namespace DNF.Dynamic
open Finset Restriction Arithmetic Bucket Update
variable {X C U I J : Type} {S V : Set (X → ℝ)} {R n q d k r a b B t l : ℕ}

theorem pair_le [hr : Fact (4 ≤ R)] {u v : ℕ} (hu : u ≤ R^a) (hv : v ≤ R^a) :
    u+v ≤ R^(a+1) :=
  (Nat.add_le_add hu hv).trans ((by omega : R^a+R^a ≤ 2*R^a+1).trans (Small.cap _ _))

theorem times_le {u v : ℕ} (hu : u ≤ R) (hv : v ≤ R^a) : u*v ≤ R^(a+1) :=
  (Nat.mul_le_mul hu hv).trans_eq (pow_succ' _ _).symm

theorem raise [hr : Fact (4 ≤ R)] {u : ℕ} (hu : u ≤ R) (ha : 1 ≤ a) : u ≤ R^a :=
  hu.trans (le_self_pow₀ (by have := hr.out; omega) (by omega))

variable [Fact (4 ≤ R)]

theorem xor_bits {u v : X → Word n} (h : Bits S R a u) (k : Bits S R b v) :
    Bits S R (max a b+2) (fun x => plus (u x) (v x)) := by
  intro i
  refine (((h i).two .sub (k i)).one .abs).rewire ?_
  intro x
  change _ = event (xor (u x i) (v x i) = true)
  cases u x i <;> cases v x i <;> norm_num

structure Hash (R : ℕ) (p : Bucket.Plan n) (S : Set (X → ℝ)) (u : X → Tape p) : Prop where
  bin : ∀ i, Index R S (fun x => (u x).1 i)
  sites : ∀ j, Bits S R 12 (fun x => Bucket.query p (u x) j)

theorem affine (p : Bucket.Plan n) (h : Dyadic p.q) (hq : p.q ≤ R)
    (hn : n ≤ R) (hl : 2^p.l ≤ R) :
    Draw R (R^4) (uniform (Tape p)) (Hash R p) := by
  have pl := Nat.lt_two_pow_self.le.trans hl
  have e := ((fin h hq).array n).prod (((word R n).array p.l).prod (word R n))
  obtain ⟨f,eq,ok⟩ := e.up (show n*R+(p.l*n+n) ≤ R^4 from
    pair_le (times_le hn (raise le_rfl (by decide)))
      (pair_le (times_le pl (raise hn (by decide))) (raise hn (by decide))))
  refine ⟨f,eq,?_⟩
  intro X S z hz
  let u := f ∘ z
  obtain ⟨bins,rows,base⟩ := ok z hz
  refine ⟨bins,?_⟩
  rintro ⟨i,v⟩
  have s : Bits S R 7 (fun x => shift p.addr (u x).1 i) := by
    intro j
    have sig (c : Fin p.q) (w : Word n) :
        Small S R 7 (fun x => event (signal (u x).1 c w j = true)) := by
      refine ((bins j c).mux (.lit _ (Fits.indicator (w j = true))) (.lit 0 Fits.zero)).rewire ?_
      intro x; dsimp [signal,u]; split <;> simp_all only [event_false, Bool.false_eq_true,not_false_eq_true]
    rcases i with _|⟨c,_|m⟩
    · exact (fixed (R := R) (fun _ : Fin n => false) j).up (by decide)
    · exact sig c (fun _ => true)
    · exact sig c (fun a => p.addr a m)
  have m : Bits S R 8 (fun x => mat (u x).2.1 v) := by
    intro j
    have t : Bits S R 0 (fun x i => (u x).2.1 i j) := fun i => rows i j
    simpa only [mat,code,decide_eq_true_eq] using
      (Arithmetic.parity (fixed v) t pl).two .eq (.lit (-1) Fits.one.neg)
  exact xor_bits base (xor_bits s m)

theorem decode {p : Bucket.Plan n} {u : X → Tape p} (hu : Hash R p S u) (sub : S ⊆ V)
    (hd : p.d ≤ R) (hq : p.q ≤ R) (hl : 2^p.l ≤ R)
    {v : X → Bucket.Index p.q p.d → Word p.l → ℝ}
    (hv : ∀ i z, Small V R a (fun x => v x i z)) (y : Word p.l) :
    Bits V R (a+13) (fun x => attempt p.addr (u x).1 (v x) y) := by
  intro i
  let g (x : X) (j : Fin p.q) := attempt p.addr (fun _ => j) (v x) y i
  have c (j) : Small V R (a+10) (fun x => event (g x j = true)) :=
    decode_cost p.addr (fun _ => j) hd hl hv y i
  exact (Small.select (by simpa using hq) (idx := fun x => (u x).1 i)
    (u := fun x j => event (g x j = true)) (fun j => (hu.bin i j).weaken sub) c).up (by omega)

structure SearchCost (R : ℕ) (A : Search (Word n) U J I)
    (S : Set (X → ℝ)) (s : X → U) : Prop where
  points : ∀ j, Bits S R 16 (fun x => A.site (s x) j)
  list : ∀ {V : Set (X → ℝ)}, S ⊆ V → ∀ (v : X → Score (Word n)) (y : X → J → ℝ)
    (z : X → Word n), Bits V R 32 z → Small V R 0 (fun x => (v x).val (z x)) →
    (∀ j, Small V R 2 (fun x => y x j)) →
    ∀ i, Small V R 45 (fun x => (A.list (s x) (v x) (y x) i).val (z x))

theorem paritySearch (p : Bucket.Plan n) (h : Dyadic p.q) (hq : p.q ≤ R)
    (hn : n ≤ R) (hd : p.d ≤ R) (hl : 2^p.l ≤ R) (hr : r ≤ R) :
    Draw R (R^5) (Parity.finder p r).draw (SearchCost R (Parity.finder p r)) := by
  obtain ⟨f,eq,ok⟩ := ((affine p h hq hn hl).array r).up (times_le hr le_rfl)
  refine ⟨f,eq,?_⟩
  intro X S z hz
  have c := ok z hz
  refine ⟨fun j => grow ((c j.1).sites j.2) (by decide),?_⟩
  intro V sub v y w hw _ hy i
  have e : Bits V R 15 (fun x => Parity.enumerate p (f (z x)) (y x) i) := by
    rcases i with _|⟨j,m⟩
    · exact grow (fixed (Walsh.cube n).dc) (by decide)
    · exact decode (c j) sub hd hq hl (v := fun x i u => y x (j,i,u)) (fun _ _ => hy _) m
  exact (Arithmetic.parity e hw hn).up (by decide)

theorem localSearch (book : Local.Book C k) (p : Bucket.Plan n) [NeZero b]
    (h : Dyadic p.q) (hq : p.q ≤ R) (hb : Dyadic b) (le : b ≤ R)
    (hn : n ≤ R) (hd : p.d ≤ R) (hl : 2^p.l ≤ R) (hr : r ≤ R)
    (hk : 2^k ≤ R) (hc : 2*B ≤ R) :
    let A := Local.search book p b t r B
    Draw R (R^7) A.draw (SearchCost R A) := by
  let e := ((fin hb le).array n).prod ((word R n).prod (affine p h hq hn hl))
  have le' : n*R+(n+R^4) ≤ R^6 :=
    pair_le (times_le hn (raise le_rfl (by decide))) (pair_le (raise hn (by decide)) le_rfl)
  obtain ⟨f,eq,ok⟩ := ((e.up le').array r).up (times_le hr le_rfl)
  refine ⟨f,eq,?_⟩
  intro X S z hz
  have c := ok z hz
  refine ⟨?_,?_⟩
  · rintro ⟨j,i⟩ a
    obtain ⟨u,w,s⟩ := c j
    refine ((u a 0).mux (s.sites i a) (w a)).rewire ?_
    intro x
    simp only [Local.search,Local.sites,Local.point,Local.maskBit,Local.free,mem_filter,
      mem_univ,true_and,Function.comp_apply]
    split <;> rfl
  intro V sub v y w hw hv hy i
  rcases i with _|i
  · rename_i i
    cases i with
    | none => exact (Small.lit (R := R) (-1) Fits.one.neg).up (by decide)
    | some j =>
      exact (((hv.two .mul (.lit B (natural (by omega)))).two .sub
        (.lit j.val (natural (by omega)))).two .add (.lit B (natural (by omega))) |>.one .sign).up
          (by decide)
  let E (x : X) := Local.entry p (f (z x)) (y x)
  have d (a : Fin n) (j) : Small V R 15 (fun x => event (a ∈ E x j)) := by
    simp only [E,Local.entry,support,mem_filter,mem_univ,true_and]
    exact decode (c j.1).2.2 sub hd hq hl (v := fun x i u => y x (j.1,i,u))
      (fun _ _ => hy _) _ a
  have m : Bits V R 15 (fun x => Local.freq (E x i.2.1)) := by
    intro a; simp only [Local.freq,decide_eq_true_eq]; exact d a _
  have kR := Nat.lt_two_pow_self.le.trans hk
  have s (a : Fin n) : Small V R 19 (fun x => event (a ∈ Local.unionOf (E x) i.1)) := by
    simp only [Local.unionOf,mem_biUnion,mem_univ,true_and]
    apply Small.any (by simpa using (Nat.div_le_self k t).trans kR)
    intro j
    cases i.1 j with
    | none => exact (Small.lit (R := R) (event (a ∈ (∅ : Description.Names n))) (Fits.indicator _)).up (by decide)
    | some j => exact d _ j
  have v' : Bits V R 37 (fun x => Local.applyWire k (Local.unionOf (E x) i.1) i.2.2.2 (w x)) := by
    intro j; simp only [Local.applyWire]
    cases i.2.2.2 j with
    | inl y => exact (Small.lit (R := R) (event (y = true)) (Fits.indicator _)).up (by decide)
    | inr a =>
      refine (Small.any (I := Fin n) (by simpa using hn)
        (fun u => (ranked s hn kR a u).both (hw u))).rewire ?_
      intro x; cases e : Local.labels k (Local.unionOf (E x) i.1) a <;> simp [e]
  exact ((Arithmetic.parity m hw hn).two .mul (template v' hk (book i.2.2.1))).up (by decide)

end DNF.Dynamic

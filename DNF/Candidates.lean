import DNF.Lookup

/-! The cost of a candidate includes decoding every support it uses
from the residual observations, including entries irrelevant to recovery. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Update Restriction Local Description Bucket
variable {X C U P I : Type} {S : Set (X → ℝ)} {n k q r B b t R : ℕ}

def Lists (R : ℕ) (A : Search (Word n) U P I) :=
  ∀ {X : Type} {S : Set (X → ℝ)} (tape : U) (v : X → Score (Word n)) (y : X → P → ℝ)
    (z : X → Word n), Bits S R 0 z → Small S R 0 (fun x => (v x).val (z x)) →
    (∀ j, Small S R 2 (fun x => y x j)) →
    ∀ i, Small S R 40 (fun x => (A.list tape (v x) (y x) i).val (z x))

variable [Fact (4 ≤ R)]

theorem union {J : Type} (E : X → J → Names n)
    (h : ∀ i j, Small S R 12 (fun x => event (i ∈ E x j)))
    (u : Fin b → Option J) (hb : b ≤ R) (i : Fin n) :
    Small S R 16 (fun x => event (i ∈ unionOf (E x) u)) := by
  simp only [unionOf,mem_biUnion,mem_univ,true_and]
  apply Small.any (by simpa using hb)
  intro j
  cases u j with
  | none => exact (Small.lit (R := R) (event (i ∈ (∅ : Names n))) (Fits.indicator _)).up (Nat.zero_le _)
  | some j => exact h _ j

theorem local_lists [NeZero b] (book : Book C k) (p : Plan n) (hn : n ≤ R)
    (hd : p.d ≤ R) (hl : 2^p.l ≤ R) (hk : 2^k ≤ R) (hc : 2*B ≤ R) :
    Lists R (Local.search book p b t r B) := by
  intro X S u v y z hz hv hy i
  cases i with
  | inl i =>
    cases i with
    | none => exact (Small.lit (R := R) (-1) Fits.one.neg).up (by decide)
    | some j =>
      have h := natural (show B ≤ R by omega)
      exact (((hv.two .mul (.lit B h)).two .sub (.lit j.val (natural (by omega)))).two .add
        (.lit B h) |>.one .sign).up (by decide)
  | inr i =>
    let E (x : X) := entry p u (y x)
    have e (a : Fin n) (j) : Small S R 12 (fun x => event (a ∈ E x j)) := by
      simp only [E,entry,support,mem_filter,mem_univ,true_and]
      exact decode p.addr _ hd hl (v := fun x i z => y x (j.1,i,z)) (fun _ _ => hy _) _ a
    have m : Bits S R 12 (fun x => freq (E x i.2.1)) := by
      intro a; simp only [freq,decide_eq_true_eq]; exact e a _
    have s := union E e i.1 ((Nat.div_le_self _ _).trans (Nat.lt_two_pow_self.le.trans hk))
    have a := template (lookup s hn (Nat.lt_two_pow_self.le.trans hk) i.2.2.2 hz) hk (book i.2.2.1)
    exact ((parity m hz hn).two .mul a).up (by decide)

theorem parity_lists (p : Plan n) (hn : n ≤ R) (hd : p.d ≤ R) (hl : 2^p.l ≤ R) :
    Lists R (Parity.finder p r) := by
  intro X S u v y z hz _ hy i
  have h : Bits S R 12 (fun x => Parity.enumerate p u (y x) i) := by
    rcases i with _|⟨j,a⟩
    · exact fun _ => (Small.lit (R := R) (event (false = true)) (Fits.indicator _)).up (by decide)
    · exact decode p.addr _ hd hl (v := fun x i z => y x (j,i,z)) (fun _ _ => hy _) _
  exact (parity h hz hn).up (by decide)

end DNF.Arithmetic

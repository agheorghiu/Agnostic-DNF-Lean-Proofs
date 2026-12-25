import DNF.Prediction
import DNF.Storage
import DNF.ProperCost

/-! Executing a line, grid or parity search on rational answers. For each
tape and precision bound, the same program handles all admissible values. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Restriction Cost Color
variable {I : Type} {n k l t κ R a b m : ℕ}

theorem Sized.fits {u : ℚ} (h : Sized a u) : Fits a (u:ℝ) := by
  refine ⟨u.num,u.den,?_,?_,by exact_mod_cast u.den_nz,?_⟩
  · rw [← Int.natCast_natAbs]; exact_mod_cast h.1
  · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h.2
  · simp [Rat.cast_def]

def packet (a : ℕ) (I : Type) := {v : I → ℚ // ∀ i, Sized a (v i)}
def answer (x : packet a I × Word n) : I ⊕ Fin n → ℚ :=
  Sum.elim x.1.val (fun i => encode (inputs x.2 i))

def Evaluates (R c : ℕ) (F : (I → ℝ) → Word n → ℝ) :=
  ∀ a, Compiled (answer (a := a) (I := I) (n := n)) (16*R+a) (R^c)
    (fun x => F (fun i => x.1.val i) x.2)

theorem evaluation {F : (I → ℝ) → Word n → ℝ} {c : ℕ}
    (h : ∀ {X : Type} {S : Set (X → ℝ)} (data : X → I → ℝ) (z : X → Word n),
      (∀ j, Small S R 0 (fun x => data x j)) → Bits S R 0 z →
      Small S R c (fun x => F (data x) (z x))) : Evaluates R c F := by
  intro a
  let X := packet a I × Word n
  let v := answer (a := a) (I := I) (n := n)
  let S := Set.range fun i x => (v x i : ℝ)
  have bit (x : X) (i) : (v x (.inr i) : ℝ) = event (x.2 i = true) := by
    change (encode (inputs x.2 i) : ℝ) = _
    cases e : x.2 i <;> norm_num [encode,inputs,e]
  apply Build.compile (R := R) v _ (Nat.le_add_right _ _)
  · rintro (i|i) x
    · exact (x.1.property i).fits.up (Nat.le_add_left _ _)
    · rw [bit]; exact Fits.indicator _
  · exact h (S := S) (fun x : X => fun i => x.1.val i) Prod.snd
      (fun j => Small.source ⟨.inl j,rfl⟩)
      (fun i => Small.source ⟨.inr i,funext fun x => bit x i⟩)

theorem Kernel.program {L : Line (Word n) κ} (h : Kernel R L) :
    Evaluates R 70 L.eval := evaluation h.2

theorem Ready.program {A : Algorithm n} [NeZero b] [NeZero m] (h : Ready A b m R) :
    (tapes A.tape b m).Supports (fun t => Evaluates R 76 (calcGrid A.tape t)) :=
  fun f g e => h.cost f g fun _ ht => e _ (evaluation ht)

/-- Standalone local matching. The dimension enters the exponent only
through `dim n`, while `κ` uses `over n` instead. -/
theorem local_program (n : ℕ) (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) (le : l ≤ k) :
    let A := Reduction.line n k l
    A.κ ≤ 2^(32*l+2*over n+64) ∧
    A.tape.Supports (fun v => Evaluates (bound n (lg k*k) 1) 70 v.eval ∧
      ∀ data, Local.Grid (2^(2+l*2)) (v.eval data)) := by
  have u := Cost.line n hk hl
  obtain ⟨hn,ha⟩ := room n (lg k*k) 1
  have h : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have p := Nat.le_mul_of_pos_left k (lg_pos hk)
  have q := local_line (k := k) (l := l) n hn ha (pow2 (by omega)) (pow2 (by omega))
    (grow (pool_cap n hk hl) (by omega)) (grow u (by omega))
  refine ⟨u,fun f g e => together q (Oracle.local_precision n k l) f g fun v hv => ?_⟩
  exact e v ⟨hv.1.program,by rw [← den]; exact hv.2⟩

/-- The step is half the chosen dyadic tolerance. Any positive requested
tolerance can be rounded down before applying this theorem. -/
theorem parity_program (n t u : ℕ) (ht : t ≤ 2^u) :
    let A := Parity.line n t (Local.tol u)
    A.Supports (fun v => Evaluates (bound n (u+1) 1) 70 v.eval) := by
  obtain ⟨hn,ha⟩ := room n (u+1) 1
  have h : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have d : Local.tol u/2 = 1/((2^(u+1) : ℕ):ℝ) := by
    rw [Local.tol,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_div]
  have q := parity_line n t hn ha (pow2 (by omega : 9*u+over n+22 ≤ _))
    (Local.tol_pos _) ht (tol_inv u).le d (pow2 (by omega))
  exact fun f g e => q f g fun _ hv => e _ hv.program

open Bucket in
theorem bucket_program [Fact (4 ≤ R)] (P : Bucket.Plan n) (u : Bucket.Tape P)
    (hd : P.d ≤ R) (hl : 2^P.l ≤ R) (hn : n ≤ R) (L a : ℕ)
    (z : Word P.l) :
    let s := fun x : packet a (Position P) =>
      attempt P.addr u.1 (fun i t => (x.val (i,t):ℝ)) z
    (∀ i, Compiled Subtype.val (16*R+a) (R^10) (fun x => event (s x i = true))) ∧
    Compiled Subtype.val (16*R+a) (R^13) (fun x => event ((support (s x)).card ≤ L)) := by
  let X := packet a (Position P)
  let S := Set.range fun i (x : X) => (x.val i : ℝ)
  have q := bucket_entry (S := S) P u hd hl hn L (y := fun x : X => fun i => x.val i)
    (fun i => Small.source ⟨i,rfl⟩) z
  have f (i) (x : X) : Fits (16*R+a) (x.val i : ℝ) := (x.property i).fits.up (Nat.le_add_left _ _)
  exact ⟨fun i => Build.compile _ (q.1 i) (Nat.le_add_right _ _) f,
    Build.compile _ q.2 (Nat.le_add_right _ _) f⟩

end DNF.Arithmetic

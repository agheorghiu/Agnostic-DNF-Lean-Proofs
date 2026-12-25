import DNF.Codec
import DNF.Local

/-! One library for every width, plus ordinary CNFs. In a raw CNF the
literal occurrences are numbered by slots. Each used slot gives its
clause number and polarity; the wire selects the actual coordinate.
Unused clause numbers have no effect. The empty clause is represented
by the constant false template. -/
noncomputable section
open Finset
namespace DNF.Naming
open Restriction Description Local
variable {n k D l : ℕ}

abbrev Raw (k : ℕ) := Fin k → Option (Fin k × Bool)
def raw : Book (Raw k) k := by
  classical
  exact fun v x => decide (∀ j : Fin k, (∃ i b, v i = some (j,b)) →
    ∃ i, v i = some (j,x i))

abbrev Templates (k : ℕ) := Raw k ⊕ (Fin k × Option (Code k))

def canonical (n D : ℕ) := byName (lexicon n D)
def all (n k : ℕ) : Book (Templates k) k :=
  Sum.elim raw (fun j => book (canonical n (j.1.val+1)) k j.2)

theorem count_templates (k : ℕ) :
    Fintype.card (Templates k) ≤ (k*2+1)^k + k*((3*(k*2+1))^k+1) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add (by simp [Raw,Fintype.card_fun]) (Nat.mul_le_mul_left _ (code_bound k))

theorem short_test (hd : 1 ≤ D) (hk : D ≤ k) {Q : Region n}
    (hq : Short (canonical n D) k Q) : Encoded (all n k) (fun x => event (Q x)) := by
  cases D with
  | zero => omega
  | succ d =>
    obtain ⟨u,w,e⟩ := express (lexicon n (d+1)) hq
    exact ⟨.inr ⟨⟨d,hk⟩,u⟩,w,e⟩

theorem includes (hd : 1 ≤ D) (hk : D ≤ k) (q : Word n → ℝ)
    (h : Reduction.dictionary (canonical n D) k q) : Encoded (all n k) q := by
  obtain ⟨Q,hq,rfl⟩ := h
  exact short_test hd hk (shorter hq)

theorem ordinary (v : Raw k) (w : Wire k n) :
    Encoded (all n k) (fun x => event (raw v (input w x) = true)) :=
  ⟨.inl v,w,rfl⟩

def tape (n k l : ℕ) := line (all n k) n l

theorem descriptions (hd : 1 ≤ D) (hk : D ≤ k) (hl : k+1 ≤ 2^l) :
    Matches (tape n k l) (Reduction.dictionary (canonical n D) k) (tol l) :=
  matching _ (hd.trans hk) hl (includes hd hk)

theorem self (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) :
    Calibrates (tape n k l) (tol l) := calibrated _ hk hl

theorem uniform (n k l : ℕ) : UniformList (tape n k l) := marginal _

/-- Short descriptions on unknown variables, all widths simultaneously. -/
theorem local_line (hk : 1 ≤ k) (hl : k+1 ≤ 2^l) {h : Word n → ℝ} (hh : Bounded h) :
    (tape n k l).prob (fun a => ¬(Line.Matches (Encoded (all n k)) (tol l) h a ∧
      Line.Calibrated (tol l) h a)) ≤ tol l := joint _ hk hl hh

end DNF.Naming

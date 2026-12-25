import DNF.LineProgram

/-! Section 10. Each potential output of the search (including any
irrelevant extras) can be scored on the same independent sample. -/
noncomputable section
open Finset
namespace DNF
open Update Restriction

variable {X : Type} [Fintype X] [Nonempty X] {η γ : ℝ}

def Match (Q : (X → ℝ) → Prop) (η : ℝ) (h v : X → ℝ) :=
  ∀ q, Q q → |corr (h-v) q| ≤ η

theorem violation {Q : (X → ℝ) → Prop} {h : X → ℝ} {v : Score X}
    (bad : ¬Match Q η h v.val) :
    ∃ q, Q q ∧ η/2 < |corr (residual h v) q| := by
  unfold Match at bad
  push_neg at bad
  obtain ⟨q,hq,h⟩ := bad
  refine ⟨q,hq,?_⟩
  simp only [corr,residual,div_mul_eq_mul_div,Law.div,abs_div]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_lt_div_of_pos_right h (by norm_num)

namespace Parity
open Bucket Walsh
variable {n t k : ℕ}

def short (t : ℕ) (q : Word n → ℝ) := ∃ s : Word n, (support s).card ≤ t ∧ q = χ s

abbrev Addresses (P : Plan n) (k : ℕ) := Fin k × Position P
abbrev Candidates (P : Plan n) (k : ℕ) := Option (Fin k × Word P.l)

def enumerate (P : Plan n) (v : Fin k → Tape P) (data : Addresses P k → ℝ) :
    Candidates P k → Word n
  | none => (cube n).dc
  | some (i,a) => attempt P.addr (v i).1 (fun j z => data (i,j,z)) a

theorem covers (P : Plan n) (v : Fin k → Tape P) (data : Addresses P k → ℝ) {s : Word n}
    (h : s ∈ search P t v data) : ∃ i, enumerate P v data i = s := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨a,_,ha⟩ := mem_image.mp (mem_filter.mp hi).1
  exact ⟨some (i,a),ha⟩

def finder (P : Plan n) (k : ℕ) :
    Search (Word n) (Fin k → Tape P) (Addresses P k) (Candidates P k) where
  draw := uniform _
  site := sites P
  list v _ data i := ⟨χ (enumerate P v data i), ((cube n).sign _).bounded⟩

def engine (n t : ℕ) (η : ℝ) :=
  finder (plan n t (η/2)) (repetitions (η/2) (allowance (η/2) η))

theorem finds (t : ℕ) (he : 0 < η) {h : Word n → ℝ} (hh : Bounded h) :
    (engine n t η).Success h (fun v => Match (short t) η h v.val) (η/2)
      (allowance (η/2) η) := by
  intro v bad
  obtain ⟨_,⟨s,hs,rfl⟩,hc⟩ := violation bad
  refine le_trans ?_ (find_short t (by positivity : 0 < η/2)
    (allow_pos (η/2) he) (bounded hh v))
  apply Law.prob_mono
  intro u miss
  refine ⟨s,hs,hc.le,fun hm => ?_⟩
  obtain ⟨i,hi⟩ := covers _ _ _ hm
  apply miss
  refine ⟨i,?_⟩
  change _ ≤ |corr _ (χ (enumerate (plan n t (η/2)) u
    (residual h v ∘ sites (plan n t (η/2)) u) i))|
  rw [hi]; exact hc.le

def line (n t : ℕ) (η : ℝ) := (engine n t η).solve (η/2) η

/-- Lemma 10.1. The array width is explicit in `cost`. -/
theorem match_parities (t : ℕ) (he : 0 < η) {h : Word n → ℝ} (hh : Bounded h) :
    (line n t η).prob (fun l => ¬Line.Matches (short t) η h l) ≤ η :=
  (engine n t η).solves hh (Match (short t) η h) (finds t he hh) (by positivity) he

theorem uniform_sites (i) (g : Word n → ℝ) :
    (line n t η).avg (fun l => g (l.site i)) = (uniform _).avg g :=
  (engine n t η).marginal (sites_uniform _) i g

theorem cost (P : Plan n) (k : ℕ) :
    Search.length (Addresses P k) (Candidates P k) γ η =
      rounds γ * (k*(M P*2^P.l) + checks γ (allowance γ η) (k*2^P.l+1)) := by
  rw [Search.length, Search.width_eq, queries]
  simp [Candidates, Word, Fintype.card_fun]

end Parity
end DNF

import DNF.RunLine
import DNF.Tables
import DNF.Schedule

/-! Specialize the rational update loop to parity and description
search. The plan, lengths, finite index types, tie breaking, and decoded
truth tables are constructed from the public integer parameters. -/
namespace DNF.Run
open Restriction Bucket Update
variable {n l t r k b B : ℕ}

structure Lines (n : ℕ) where
  width : ℕ
  run : Procedure n width

def Lines.Models (L : Lines n) (A : Algorithm n) :=
  ∃ p : Procedure n A.κ, L = ⟨A.κ,p⟩ ∧ p.Correct A.tape

section
variable {S P I : Type} [Numbered S] [Nonempty S] [Numbered P] [Fintype P]
  [Numbered I] [Nonempty I] (a : Finder n S P I)

def Finder.build (γ η : ℚ) : Lines n :=
  let N := Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)
  ⟨_,a.program γ N (Schedule.rounds γ)⟩

theorem Finder.build_eq [Fintype S] [Fintype I] {A : Search (Word n) S P I}
    (h : a.Correct A) (dist : A.draw = uniform S) (dy : Dyadic (Fintype.card S))
    (γ η : ℚ) {g e : ℝ} (hg : (γ:ℝ) = g) (he : (η:ℝ) = e)
    (u : UniformList (A.solve g e)) :
    (a.build γ η).Models ⟨_,A.solve g e,u⟩ := by
  subst g e
  rw [Finder.build,Numbered.count,Schedule.checks_eq,Schedule.slack_eq,Schedule.rounds_eq]
  exact ⟨_,rfl,a.program_eq h dist dy γ _ _⟩
end

def plan (n t : ℕ) (θ : ℚ) : Plan n where
  q := bins t
  d := Bucket.bits n
  l := Schedule.rank n t θ
  positive := by unfold bins; infer_instance
  addr := binary n

theorem plan_eq (n t : ℕ) (θ : ℚ) : plan n t θ = Bucket.plan n t θ := by
  unfold plan; rw [Schedule.rank_eq]; rfl

def parities (p : Plan n) (r : ℕ) :
    Finder n (Fin r → Tape p) (Parity.Addresses p r) (Parity.Candidates p r) where
  addr s j := location p (s j.1) j.2
  value s d i x _ := character
    (i.elim (fun _ => false) (fun j => recover p.addr (s j.1).1 (fun a z => d (j.1,a,z)) j.2)) x

theorem parities_eq (p : Plan n) (r : ℕ) :
    (parities p r).Correct (Parity.finder p r) := by
  constructor
  · funext s j; exact location_eq _ _ _
  · intro s y i x w v _
    rw [parities,character_eq]
    cases i with
    | none => rfl
    | some j => simp only [Option.elim_some,recover_eq]; rfl

def parityLoop (p : Plan n) (r : ℕ) (γ η : ℚ) := (parities p r).build γ η

def parity (n t l : ℕ) :=
  let η := Schedule.tol l
  let γ := η/2
  parityLoop (plan n t γ) (Schedule.searches γ (Schedule.slack γ η)) γ η

theorem parity_eq (n t l : ℕ) :
    (parity n t l).Models ⟨_,Parity.line n t (Local.tol l),Parity.uniform_sites⟩ := by
  simp only [parity,plan_eq,Schedule.searches_eq,Schedule.slack_eq,Rat.cast_div,
    Rat.cast_ofNat,Schedule.tol_eq]
  have dy : ∀ (θ : ℝ) (j : ℕ), Dyadic (Fintype.card (Fin j → Tape (Bucket.plan n t θ))) := by
    intro θ j
    obtain ⟨a,h,_⟩ := RandomBits.tape n t θ
    rw [Fintype.card_fun]
    exact (show Dyadic _ from ⟨_,h⟩).pow _
  exact Finder.build_eq _ (A := Parity.engine n t (Local.tol l))
    (parities_eq _ _) rfl (dy _ _) (Schedule.tol l/2) (Schedule.tol l)
    (by rw [Rat.cast_div,Rat.cast_ofNat,Schedule.tol_eq]) (Schedule.tol_eq _) Parity.uniform_sites

@[macro_inline] def library (n k : ℕ) : Local.Book (Naming.Templates k) k :=
  let v := cache (Naming.Table.generate (k := k) n)
  fun i x => decide (x ∈ v i)

theorem library_eq (n k : ℕ) : library n k = Naming.all n k := by
  funext i x
  simp [library,Naming.Table.correct]

def descriptions (p : Plan n) (b k t r B : ℕ) [NeZero b] :
    Finder n (Fin r → Local.Trial p b) (Fin r × Position p)
      (Local.Index (Naming.Templates k) p k t r B) where
  addr s j := Local.maskBit (Local.free (s j.1).1) (location p (s j.1).2.2 j.2) (s j.1).2.1
  value :=
    let book := library n k
    fun s d =>
      let E (j : Fin r × Word p.l) :=
        support (recover p.addr (s j.1).2.2.1 (fun i z => d (j.1,i,z)) j.2)
      Sum.elim (fun i _ w => i.elim (-1) (fun j => sign (w*B-j.val+B)))
        (fun i x _ => character (Local.freq (E i.2.1)) x *
          if book i.2.2.1 (Local.applyWire k (Local.unionOf E i.1) i.2.2.2 x) then 1 else 0)

theorem descriptions_eq (p : Plan n) (b k t r B : ℕ) [NeZero b] :
    (descriptions p b k t r B).Correct (Local.search (Naming.all n k) p b t r B) := by
  constructor
  · funext s j; simp only [descriptions,location_eq]; rfl
  · rintro s y (i|i) x w v e
    · cases i with
      | none => simp [descriptions,Local.search,Local.cut]
      | some j => simp [descriptions,Local.search,Local.cut,e]
    · have eq : (fun j : Fin r × Word p.l =>
          support (recover p.addr (s j.1).2.2.1 (fun i z => y (j.1,i,z)) j.2)) =
          Local.entry p s (rational y) := by
        funext j; rw [recover_eq]; rfl
      simp only [descriptions,Sum.elim_inr,eq,library_eq,Rat.cast_mul,character_eq,
        Local.search,Local.candidate]
      rw [show support (recover p.addr (s i.2.1.1).2.2.1
        (fun a z => y (i.2.1.1,a,z)) i.2.1.2) = _ from congrFun eq i.2.1]
      split <;> simp_all

def descriptionLoop (p : Plan n) (k l r : ℕ) :=
  (descriptions p (Local.colors k) k (Local.batch k l) r (Local.denom l)).build
    (Schedule.step l) (Schedule.tol l)

def localLine (n k l : ℕ) :=
  descriptionLoop (plan n (Local.batch k l) (Schedule.cut l)) k l (Schedule.tries k l)

theorem localLine_eq (n k l : ℕ) : (localLine n k l).Models (Reduction.line n k l) := by
  let p := Local.settings n k l
  let r := Local.count k l
  have dy : Dyadic (Fintype.card (Fin r → Local.Trial p (Local.colors k))) := by
    obtain ⟨a,h,_⟩ := RandomBits.tape n (Local.batch k l) (Local.cutoff l)
    have c : Dyadic (Local.colors k) := ⟨Cost.lg k+1,(pow_succ' _ _).symm⟩
    have e : Dyadic (Fintype.card (Tape p)) := ⟨_,h⟩
    simp only [Local.Trial,Local.Paint,Word,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool] at e ⊢
    exact ((c.pow _).mul (((show Dyadic 2 from ⟨1,rfl⟩).pow _).mul e)).pow _
  simp only [localLine,plan_eq,Schedule.tries_eq,Schedule.cut_eq]
  exact Finder.build_eq _ (A := Local.engine (Naming.all n k) n l)
    (descriptions_eq _ _ _ _ _ _) rfl dy _ _ (Schedule.step_eq l) (Schedule.tol_eq l)
    (Naming.uniform _ _ _)

end DNF.Run

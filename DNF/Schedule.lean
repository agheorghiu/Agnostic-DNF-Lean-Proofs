import DNF.Proper
import DNF.Minimum

/-! Compute the public dimensions from rational parameters. In particular,
the validation lengths use the logarithms of counts computed by arithmetic;
we do not enumerate candidate hypotheses to find these lengths. -/
namespace DNF.Schedule
open Restriction Update

def bits (x : ℚ) := Nat.clog 2 ⌈x⌉₊
def up (x : ℚ) := 2^bits x
def rounds (g : ℚ) := ⌈2/g^2⌉₊+1
def slack (g η : ℚ) := η/(2*rounds g)
def checks (g ξ : ℚ) (c : ℕ) := ⌈(bits (2*c/ξ):ℚ)/(2*(g/8)^2)⌉₊+1
def repeats (a δ : ℚ) := ⌈(bits (2/δ):ℚ)/a⌉₊+1
def validate (a δ : ℚ) (c : ℕ) := checks (2*a) (δ/2) c
def searches (θ ξ : ℚ) := bits (1/(ξ*θ^2))
def shifts (n t : ℕ) := Bucket.bins t*(Bucket.bits n+1)+1
def rank (n t : ℕ) (θ : ℚ) := bits (64*shifts n t/θ^2)
def tol (l : ℕ) : ℚ := 1/2^l
def step (l : ℕ) : ℚ := 1/Local.denom l
def cut (l : ℕ) := step l/2
def tries (k l : ℕ) :=
  let t := Local.batch k l
  let chance := 1/(2*(Local.colors k:ℚ)^t)*(cut l^2/2)
  ⌈(bits ((k+1:ℚ)^t/slack (step l) (tol l)):ℚ) / chance⌉₊ + 1
def templates (k : ℕ) := (k*2+1)^k + k*((3*(k*2)+1)^k+1)

structure LinePlan where
  shiftCount : ℕ
  bucketBits : ℕ
  repetitions : ℕ
  candidates : ℕ
  stages : ℕ
  sample : ℕ
  deriving Repr

def LinePlan.length (p : LinePlan) :=
  p.stages*(p.repetitions*(p.shiftCount*2^p.bucketBits)+p.sample)

def localLine (n k l : ℕ) : LinePlan :=
  let t := Local.batch k l
  let d := rank n t (cut l)
  let r := tries k l
  let c := 2*Local.denom l+2+(r*2^d+1)^(k/t)*(r*2^d*(templates k*(2+k)^k))
  ⟨shifts n t,d,r,c,rounds (step l),checks (step l) (slack (step l) (tol l)) c⟩

def parityLine (n t l : ℕ) : LinePlan :=
  let g := tol l/2
  let d := rank n t g
  let r := searches g (slack g (tol l))
  let c := r*2^d+1
  ⟨shifts n t,d,r,c,rounds g,checks g (slack g (tol l)) c⟩

theorem ceil_cast (x : ℚ) : ⌈(x:ℝ)⌉₊ = ⌈x⌉₊ := by
  apply eq_of_forall_ge_iff
  intro m
  rw [Nat.ceil_le,Nat.ceil_le]
  norm_cast

theorem bits_eq (x : ℚ) : bits x = Params.bits x := by rw [bits,Params.bits,ceil_cast]
theorem up_eq (x : ℚ) : up x = Params.up x := by rw [up,Params.up,bits_eq]
theorem rounds_eq (x : ℚ) : rounds x = Update.rounds x := by
  rw [rounds,Update.rounds,← ceil_cast]; norm_cast
theorem slack_eq (x y : ℚ) : (slack x y:ℝ) = Update.allowance x y := by
  rw [slack,Update.allowance,rounds_eq]; push_cast; rfl
theorem checks_eq (x y : ℚ) (c : ℕ) : checks x y c = Update.checks x y c := by
  rw [checks,Update.checks,← ceil_cast,bits_eq]
  push_cast
  rfl
theorem repeats_eq (x y : ℚ) : repeats x y = Params.repeats x y := by
  rw [repeats,Params.repeats,← ceil_cast,bits_eq]
  push_cast
  rfl
theorem validate_eq (x y : ℚ) (c : ℕ) : validate x y c = Params.validation x y c := by
  rw [validate,Params.validation,checks_eq]
  push_cast
  rfl
theorem searches_eq (x y : ℚ) : searches x y = Bucket.repetitions x y := by
  rw [searches,bits_eq]; push_cast; rfl
theorem rank_eq (n t : ℕ) (x : ℚ) : rank n t x = (Bucket.plan n t x).l := by
  rw [rank,bits_eq]; push_cast; rfl
theorem tol_eq (l : ℕ) : (tol l:ℝ) = Local.tol l := by simp [tol,Local.tol]
theorem step_eq (l : ℕ) : (step l:ℝ) = Local.stepSize l := by simp [step,Local.stepSize]
theorem cut_eq (l : ℕ) : (cut l:ℝ) = Local.cutoff l := by simp [cut,Local.cutoff,step_eq]
theorem tries_eq (k l : ℕ) : tries k l = Local.count k l := by
  simp only [tries,Local.count,Local.tries,← ceil_cast,bits_eq]
  push_cast
  rw [slack_eq,step_eq,tol_eq,cut_eq]
  rfl
theorem templates_eq (k : ℕ) : templates k = Fintype.card (Naming.Templates k) := by
  simp [templates,Naming.Templates,Naming.Raw,Naming.Code,Naming.Token,Naming.Lit,
    Fintype.card_fun]

theorem local_candidates (n k l : ℕ) :
    (localLine n k l).candidates = Fintype.card (Cost.Pool n k l) := by
  rw [Local.candidate_count]
  simp only [localLine,tries_eq,rank_eq,cut_eq,templates_eq,Local.settings]

theorem local_length (n k l : ℕ) :
    (localLine n k l).length = (Reduction.line n k l).κ := by
  let c := Cost.Pool n k l
  change _ = Search.length (Cost.Sites n k l) c (Local.stepSize l) (Local.tol l)
  rw [Search.length,Search.width_eq,Bucket.queries]
  rw [← local_candidates]
  simp only [LinePlan.length,localLine,rounds_eq,checks_eq,slack_eq,step_eq,tol_eq,
    tries_eq,rank_eq,cut_eq,Local.settings]
  rfl

theorem parity_length (n t l : ℕ) :
    (parityLine n t l).length =
      let η := Local.tol l
      let p := Bucket.plan n t (η/2)
      let r := Bucket.repetitions (η/2) (Update.allowance (η/2) η)
      Search.length (Parity.Addresses p r) (Parity.Candidates p r) (η/2) η := by
  simp only [LinePlan.length,parityLine,rounds_eq,checks_eq,slack_eq,searches_eq,rank_eq,
    Rat.cast_div,Rat.cast_ofNat,tol_eq,Search.length,Search.width_eq,Parity.Addresses,
    Bucket.queries,Parity.Candidates,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Word,Fintype.card_fun,Fintype.card_bool]
  rfl

end DNF.Schedule

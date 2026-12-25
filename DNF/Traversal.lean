import DNF.RunBits

/-! A finite schedule for the executable learner. The resource measured
here is array traversal: sum the sizes of the loops, including nested
scans, with early stops charged as full scans. An iteration may perform
scalar arithmetic, indexing, and a fixed number of comparisons. This is
a separate measure from `Device.visits`, which counts gate references.
There are no functions or tables provided as advice in a `Program`. -/
namespace DNF.Run
open Schedule

inductive Engine where
  | tests (slots accuracy : ℕ)
  | parities (degree accuracy : ℕ)

def Engine.lines (n : ℕ) : Engine → Lines n
  | .tests k l => Run.localLine n k l
  | .parities t l => Run.parity n t l

def Engine.plan (n : ℕ) : Engine → LinePlan
  | .tests k l => Schedule.localLine n k l
  | .parities t l => Schedule.parityLine n t l

def Engine.slots : Engine → ℕ
  | .tests k _ => k
  | .parities .. => 0

theorem Engine.length (n : ℕ) (e : Engine) : (e.plan n).length = (e.lines n).width := by
  cases e with
  | tests k l => exact (local_length ..).trans (lines_width (localLine_eq ..)).symm
  | parities t l => exact (parity_length ..).trans (lines_width (parity_eq n t l)).symm

theorem Engine.bits (n : ℕ) (e : Engine) :
    (e.lines n).run.coins ≤ (e.lines n).width*((e.slots+4)*n) := by
  cases e with
  | tests k l => exact local_bits n k l
  | parities t l =>
    exact (parity_bits n t l).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 0+4)))

/-- Closed public parameters. `several` includes the integer denominator
of the line grid used for the final randomized threshold. -/
inductive Program where
  | one (e : Engine) (b m J N : ℕ)
  | several (e : Engine) (b m L B J N : ℕ)
  | short (signed : Bool) (r : ℕ) (ε δ : ℚ)

def Program.execute (n : ℕ) : Program → Learner n
  | .one e b m J N => single (e.lines n) b m J N
  | .several e b m L B J N => multi (e.lines n) b m L B J N
  | .short signed r ε δ => proper n r signed ε δ

namespace Traversal

/-- For every template, allow a menu rebuild at every token and at
termination. The first scan is over assignments to count the rare
patterns, the second checks first hits (including all earlier patterns)
and compares truth tables. See `Naming.Table.local_sizes`. -/
def library (n k : ℕ) :=
  let rows := 2^k
  let patterns := 3^k
  templates k * ((k+1) * (rows * (patterns * ((rows + patterns + 1) * ((n+1)*(k+1))))))

/-- A shift and a matrix product for each output bit. `a` bounds the
number of positions of a search, so any transform actually visited has
at most `a` rows and at most `a` matrix columns. -/
def location (n a : ℕ) := n*(a+n+1)

/-- The transform loop visits (shift, row, character bit) triples;
the decoder reads the occupancy flag and address bits per coordinate. -/
def recover (n a : ℕ) := a*(a+1) + n*(Bucket.bits n+1)

/-- A candidate uses a character and at most `k` further supports, a
union, and a substitution into a local table. This also covers the
parity-only case, with no further supports. -/
def candidate (n k a : ℕ) :=
  (k+1)*(recover n a + n) + k*(n*n+1) + 2^k*(k+1) + n

def line (n k : ℕ) (p : LinePlan) :=
  let a := p.length
  let v := candidate n k a
  -- Residual cache, correlation estimates, selection and update cache.
  p.stages * (a + p.candidates * (p.sample*(v+1)+1) + (a+1)*(v+location n a+1))

/-- Every grid node stores its child array once. The history loop stores
one array per round. It never expands the previous history recursively at
each input of the next grid. -/
def grid (n b m k : ℕ) (p : LinePlan) :=
  let a := p.length
  let nodes := Cartesian.calls a (List.finRange b)
  m^2 * (a^b + nodes*(a*(location n a+1) + line n k p + 1))

/-- `q` calls, `J` tables of `a` positions before deduplication,
`C` candidates. We charge a fresh pair of address evaluations for every
comparison in the representative scan. Include one final prediction. -/
def batch (n q J a N C addr predict : ℕ) :=
  q*(n+addr+1) + J*(a*(a*(addr+addr+n+1))) + (C*(N+1)+1)*(predict+1)

def grids (n b m J N G K : ℕ) (e : Engine) :=
  let p := e.plan n
  let q := p.length^b
  let addr := b*(location n p.length+1)+n
  let evaluation := grid n b m e.slots p
  let predict := G*(q*(addr+evaluation+1)) + evaluation + 1
  library n e.slots + batch n (J*(G*q*K)+N) J (G*q) N J addr predict

/-- Includes testing the empty set and every one-bit extension against
the full array of decoded supports. -/
def short (n J a K N slots : ℕ) :=
  let edges := slots*n+1
  let predict := slots*recover n a + edges*(n+slots*n+1) + n+n
  batch n (J*(a*K)+N) J a N ((slots+1)*2) (location n a) predict

end Traversal

def Program.visits (n : ℕ) : Program → ℕ
  | .one e b m J N => Traversal.grids n b m J N 1 1 e
  | .several e b m L _ J N => Traversal.grids n b m J N (L^2) (L^2) e
  | .short _ r ε δ =>
    let b := 2^rank n r (ε/4)
    let c := searches (ε/4) (1/8)
    let j := Schedule.trials δ
    let slots := j*(c*b)
    Traversal.short n j (c*(shifts n r*b)) (up (32/ε)^2)
      (Schedule.validate ε δ (2*(slots+1))) slots

namespace Program

def agnostic (d w : ℕ) (ε δ : ℚ) :=
  let u := accuracy d w ε
  let k := Description.lengthBound (Params.width w) u
  let j := repeats (ε/2/5) δ
  several (.tests k (3*u+1)) (blocks d w) (Reduction.padding u) (scale ε)
    (Local.denom (3*u+1)) j (Schedule.validate (ε/2) δ j)

def margin (e : Engine) (b m : ℕ) (ε δ : ℚ) :=
  let j := Schedule.trials δ
  one e b m j (Schedule.validate ε δ j)

def trade (m d D : ℕ) (W ε δ : ℚ) :=
  let u := level m d D W ε
  margin (.tests (Description.lengthBound D u) (3*u+1)) (Schedule.count m d D)
    (Reduction.padding u) ε δ

def sparse (m d D : ℕ) (W ε δ : ℚ) :=
  let u := max (1024*D^2) (level m d D W ε)
  margin (.tests (Sparse.limit D u) (3*u+1)) (Schedule.count m d D)
    (Reduction.padding u) ε δ

def threshold (m d : ℕ) (W ε δ : ℚ) :=
  let b := Schedule.beta m (d+1)
  let u := precision b d W ε
  margin (.parities u u) b (2^u) ε δ

def realizable (s d : ℕ) (ε δ : ℚ) :=
  let m := Circuit.positions s (d+2)
  let c := costs s d ε
  if c.1 ≤ c.2 then trade m d (Params.width (Switch.residualDepth m)) (2*s+3) ε δ
  else threshold m d (2*s+3) ε δ

theorem realizable_eq (n s d : ℕ) (ε δ : ℚ) :
    (realizable s d ε δ).execute n = Run.realizable n s d ε δ := by
  simp only [realizable,Run.realizable]
  split <;> rfl

end Program
end DNF.Run

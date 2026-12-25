import DNF.Schedule
import DNF.Certified

/-! Public parameter calculation for the learners. The executable part
uses only naturals and rationals. The equations relate the returned
dimensions to the ones used in the risk and device theorems. -/
namespace DNF.Schedule
open Circuit Switch

def thin (w : ℕ) := up (512*w)
def shrink (w D : ℕ) := up (64*w/D)
def scale (ε : ℚ) := up (16/ε)
def U (s : ℕ) (ε : ℚ) := bits (2*s/ε)
def blocks (d w : ℕ) := thin w^d * shrink w (Params.width w)
def accuracy (d w : ℕ) (ε : ℚ) :=
  max (64*Params.width w) (bits (64*blocks d w*(scale ε)^3))
def beta (m d : ℕ) := thin 1 * thin (residualDepth m)^d
def count (m d D : ℕ) := beta m d * shrink (residualDepth m) D
def level (m d D : ℕ) (W ε : ℚ) :=
  max (64*D) (bits (256*count m d D*(2*W*(1+4*m)^(d+1))/ε))
def precision (b d : ℕ) (W ε : ℚ) := bits (128*b*(60*2^(d+1))*W/ε)
def trials (δ : ℚ) := repeats (3/4) δ

structure Batch where
  directions : ℕ
  accuracyBits : ℕ
  slots : ℕ
  line : LinePlan
  grids : ℕ
  copies : ℕ
  trials : ℕ
  validation : ℕ
  deriving Repr

def Batch.queries (p : Batch) :=
  p.trials * (p.grids*p.line.length^p.directions*p.copies) + p.validation

def Batch.exponent (p : Batch) := Cost.charge p.directions p.accuracyBits p.slots

def agnostic (n d w : ℕ) (ε δ : ℚ) : Batch :=
  let L := scale ε
  let u := accuracy d w ε
  let k := Description.lengthBound (Params.width w) u
  let j := repeats (ε/2/5) δ
  ⟨blocks d w,u,k,localLine n k (3*u+1),L^2,L^2,j,validate (ε/2) δ j⟩

def dnf (n s : ℕ) (ε δ : ℚ) := agnostic n 0 (U s ε+2) ε δ
def width (n w : ℕ) (ε δ : ℚ) := agnostic n 0 (w+bits (1/ε)+2) ε δ
def ac (n s d : ℕ) (ε δ : ℚ) := agnostic n d (Agnostic.wide d (U s ε)) ε δ

def trade (n m d D : ℕ) (W ε δ : ℚ) : Batch :=
  let u := level m d D W ε
  let k := Description.lengthBound D u
  ⟨count m d D,u,k,localLine n k (3*u+1),1,1,trials δ,validate ε δ (trials δ)⟩

def fast (n b d : ℕ) (W ε δ : ℚ) : Batch :=
  let u := precision b d W ε
  ⟨b,u,0,parityLine n u u,1,1,trials δ,validate ε δ (trials δ)⟩

/-- Compare exponents before allocating the chosen line plan. -/
def costs (s d : ℕ) (ε : ℚ) :=
  let m := positions s (d+2)
  let D := Params.width (residualDepth m)
  let u := level m d D (2*s+3) ε
  let b := beta m (d+1)
  (Cost.charge (count m d D) u (Description.lengthBound D u), b * precision b d (2*s+3) ε)

def realizable (n s d : ℕ) (ε δ : ℚ) :=
  let m := positions s (d+2)
  let c := costs s d ε
  if c.1 ≤ c.2 then trade n m d (Params.width (residualDepth m)) (2*s+3) ε δ
  else fast n (beta m (d+1)) d (2*s+3) ε δ

def properQueries (n r : ℕ) (ε δ : ℚ) :=
  let l := rank n r (ε/4)
  let a := searches (ε/4) (1/8)
  let j := trials δ
  j * (a*(shifts n r*2^l) * up (32/ε)^2) + validate ε δ (2*(j*(a*2^l)+1))

def capacity (n : ℕ) (p : Batch) (δ : ℚ) :=
  2^(240*p.exponent+16*Cost.dim n+Cost.lg (bits (1/δ)))

theorem thin_eq (w : ℕ) : thin w = Params.thin w := by
  rw [thin,up_eq,Params.thin]; push_cast; rfl
theorem shrink_eq (w D : ℕ) : shrink w D = Params.shrink w D := by
  rw [shrink,up_eq,Params.shrink]; push_cast; rfl
theorem scale_eq (ε : ℚ) : scale ε = Agnostic.scale ε := by
  rw [scale,up_eq,Agnostic.scale]; push_cast; rfl
theorem U_eq (s : ℕ) (ε : ℚ) : U s ε = Agnostic.U s ε := by
  rw [U,bits_eq,Agnostic.U]; push_cast; rfl
theorem blocks_eq (d w : ℕ) : blocks d w = Agnostic.blocks d w := by
  rw [blocks,thin_eq,shrink_eq]; rfl
theorem accuracy_eq (d w : ℕ) (ε : ℚ) : accuracy d w ε = Agnostic.amt d w ε := by
  rw [accuracy,bits_eq,blocks_eq,scale_eq]; push_cast; rfl
theorem beta_eq (m d : ℕ) : beta m d = Threshold.beta m d := by
  simp only [beta,thin_eq,Threshold.beta]
theorem count_eq (m d D : ℕ) : count m d D = Threshold.blocks m d D := by
  rw [count,beta_eq,shrink_eq]; rfl
theorem level_eq (m d D : ℕ) (W ε : ℚ) : level m d D W ε = Threshold.amt m d D W ε := by
  rw [level,bits_eq,count_eq]; push_cast; rfl
theorem precision_eq (b d : ℕ) (W ε : ℚ) : precision b d W ε = Threshold.precision b d W ε := by
  rw [precision,bits_eq]; push_cast; rfl
theorem trials_eq (δ : ℚ) : trials δ = Threshold.trials δ := by
  rw [trials,repeats_eq]; push_cast; rfl

theorem agnostic_eq (n d w : ℕ) (ε δ : ℚ) :
    (agnostic n d w ε δ).queries = Cost.agnQ n d w ε δ ∧
    (agnostic n d w ε δ).exponent = Cost.agnE d w ε := by
  simp only [Batch.queries,Batch.exponent,agnostic,scale_eq,accuracy_eq,blocks_eq,local_length,
    validate_eq,repeats_eq,Rat.cast_div,Rat.cast_ofNat]
  exact ⟨rfl,rfl⟩

theorem trade_eq (n m d D : ℕ) (W ε δ : ℚ) :
    (trade n m d D W ε δ).queries = Cost.tradeQ n m d D W ε δ ∧
    (trade n m d D W ε δ).exponent = Cost.tradeE m d D W ε := by
  simp only [Batch.queries,Batch.exponent,trade,level_eq,count_eq,local_length,
    validate_eq,trials_eq,one_mul,mul_one]
  exact ⟨rfl,rfl⟩

theorem fast_eq (n b d : ℕ) (W ε δ : ℚ) :
    (fast n b d W ε δ).queries = Cost.fastQ n b d W ε δ ∧
    (fast n b d W ε δ).exponent = b*Threshold.precision b d W ε := by
  simp only [Batch.queries,Batch.exponent,fast,precision_eq,parity_length,
    validate_eq,trials_eq,one_mul,mul_one,Cost.charge,zero_mul,add_zero]
  exact ⟨rfl,trivial⟩

theorem costs_eq (s d : ℕ) (ε : ℚ) : costs s d ε = Realizable.costs s d ε := by
  simp only [costs,level_eq,count_eq,beta_eq,precision_eq]
  push_cast
  rfl

theorem realizable_eq (n s d : ℕ) (ε δ : ℚ) :
    let c := Realizable.costs s d ε
    (realizable n s d ε δ).queries = Cost.mainQ n s d ε δ ∧
    (realizable n s d ε δ).exponent = min c.1 c.2 := by
  simp only [realizable,costs_eq,Cost.mainQ,beta_eq]
  split
  · rename_i h
    rw [min_eq_left h,(trade_eq ..).1,(trade_eq ..).2]
    push_cast
    exact ⟨rfl,rfl⟩
  · rename_i h
    rw [min_eq_right (le_of_not_ge h),(fast_eq ..).1,(fast_eq ..).2]
    push_cast
    exact ⟨rfl,rfl⟩

theorem proper_eq (n r : ℕ) (ε δ : ℚ) :
    properQueries n r ε δ = Parity.batchSize n r ε δ := by
  simp only [properQueries,rank_eq,searches_eq,trials_eq,up_eq,validate_eq,Parity.batchSize,
    Bucket.queries]
  push_cast
  rfl

theorem capacity_eq (n : ℕ) (p : Batch) (δ : ℚ) :
    capacity n p δ = Arithmetic.bound n p.exponent δ := by
  rw [capacity,bits_eq]; push_cast; rfl

end DNF.Schedule

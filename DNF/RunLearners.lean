import DNF.RunTraining
import DNF.Public
import DNF.SparseLearner

/-! Construct learners from integer and rational public parameters.
`Correct` identifies both the exact batch size and the law on complete
Boolean functions. No representation of the target is an input. -/
namespace DNF.Run
open Restriction Circuit Switch
variable {n b m L B J N : ℕ} {l : Lines n} {A : Algorithm n}

/-- The public schedules always supply positive dimensions. -/
def positive (k : ℕ) (f : ∀ j : ℕ, [NeZero j] → Learner n) := f (k.pred+1)

theorem positive_eq (k : ℕ) [NeZero k] (f : ∀ j : ℕ, [NeZero j] → Learner n) :
    positive k f = f k := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl

def single (l : Lines n) (b m J N : ℕ) :=
  positive b fun b _ => positive J fun J _ =>
    trials J 1 N (l.run.locate (b := b) (m := m)) (fun t d => classify ∘ l.run.grid t d)

def multi (l : Lines n) (b m L B J N : ℕ) :=
  positive b fun b _ => positive m fun m _ => positive L fun L _ =>
    positive B fun B _ => positive J fun J _ =>
      trials J (L^2) N (pointsAt (b := b) (m := m) (B := B) (L := L) l.run) (rounded l.run)

section
variable [NeZero b] [NeZero m] [NeZero J]

theorem single_correct (h : l.Models A) (hc : A.tape.Commutable) (hb : Dyadic b) :
    (single l b m J N).Correct (J*A.queries b+N) Threshold.label (fun y =>
      validate (((A.reconstruct b m).map (fun F => F (Threshold.label y))).map DNF.classify)
        (Threshold.label y) J N) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨g,ok⟩ := grid_correct (b := b) (m := m) A p hp
  rw [single,positive_eq,positive_eq]
  exact single_eq A p hc ok hb _ _

theorem multi_correct [NeZero B] [NeZero L] (h : l.Models A) (hc : A.tape.Commutable)
    (hb : Dyadic b) (hl : Dyadic L) (hd : Dyadic (B*m^2)) (prec : Oracle.Precise B A) :
    (multi l b m L B J N).Correct (J*(L^2*A.queries b*L^2)+N) id
      (fun y => validate (Quadratic.learn (fun _ => A.reconstruct b m) L y) y J N) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨g,ok⟩ := grid_correct (b := b) (m := m) A p hp
  rw [multi,positive_eq,positive_eq,positive_eq,positive_eq,positive_eq]
  exact multi_eq A p hc ok hb hl hd prec _ _
end

def localGrid (n u k : ℕ) := localLine n k (3*u+1)

def agnostic (n d w : ℕ) (ε δ : ℚ) :=
  let u := Schedule.accuracy d w ε
  let k := Description.lengthBound (Params.width w) u
  let j := Schedule.repeats (ε/2/5) δ
  multi (localGrid n u k) (Schedule.blocks d w) (Reduction.padding u) (Schedule.scale ε)
    (Local.denom (3*u+1)) j (Schedule.validate (ε/2) δ j)

def dnf (n s : ℕ) (ε δ : ℚ) := agnostic n 0 (Schedule.U s ε+2) ε δ
def width (n w : ℕ) (ε δ : ℚ) := agnostic n 0 (w+Schedule.bits (1/ε)+2) ε δ
def agnosticAC (n s d : ℕ) (ε δ : ℚ) :=
  agnostic n d (Agnostic.wide d (Schedule.U s ε)) ε δ

def margin (l : Lines n) (b m : ℕ) (ε δ : ℚ) :=
  let j := Schedule.trials δ
  single l b m j (Schedule.validate ε δ j)

def trade (n m d D : ℕ) (W ε δ : ℚ) :=
  let u := Schedule.level m d D W ε
  margin (localGrid n u (Description.lengthBound D u))
    (Schedule.count m d D) (Reduction.padding u) ε δ

def sparse (n m d D : ℕ) (W ε δ : ℚ) :=
  let u := max (1024*D^2) (Schedule.level m d D W ε)
  margin (localGrid n u (Sparse.limit D u)) (Schedule.count m d D) (Reduction.padding u) ε δ

def threshold (n m d : ℕ) (W ε δ : ℚ) :=
  let b := Schedule.beta m (d+1)
  let u := Schedule.precision b d W ε
  margin (parity n u u) b (2^u) ε δ

def realizable (n s d : ℕ) (ε δ : ℚ) :=
  let m := positions s (d+2)
  let c := Schedule.costs s d ε
  if c.1 ≤ c.2 then trade n m d (Params.width (residualDepth m)) (2*s+3) ε δ
  else threshold n m d (2*s+3) ε δ

theorem agnostic_eq (n d w : ℕ) (ε δ : ℚ) :
    (agnostic n d w ε δ).Correct (Cost.agnQ n d w ε δ) id
      (fun y => Agnostic.algorithm d w y ε δ) := by
  simp only [agnostic,Schedule.accuracy_eq,Schedule.blocks_eq,Schedule.scale_eq,
    Schedule.validate_eq,Schedule.repeats_eq,Rat.cast_div,Rat.cast_ofNat]
  exact multi_correct (localLine_eq _ _ _) (Oracle.line_comm _ _ _)
    (RandomBits.agn _ _) (RandomBits.rounded _) ⟨_,Oracle.dyadic _⟩ (Oracle.local_precision _ _ _)

theorem dnf_eq (n s : ℕ) (ε δ : ℚ) :
    (dnf n s ε δ).Correct (Cost.agnQ n 0 (Agnostic.U s ε+2) ε δ) id
      (fun y => Agnostic.algorithm 0 (Agnostic.U s ε+2) y ε δ) := by
  rw [dnf,Schedule.U_eq]; exact agnostic_eq ..

theorem width_eq (n w : ℕ) (ε δ : ℚ) :
    let u := w+Params.bits (1/ε)+2
    (width n w ε δ).Correct (Cost.agnQ n 0 u ε δ) id
      (fun y => Agnostic.algorithm 0 u y ε δ) := by
  rw [width,Schedule.bits_eq,Rat.cast_div,Rat.cast_one]; exact agnostic_eq ..

theorem agnosticAC_eq (n s d : ℕ) (ε δ : ℚ) :
    let w := Agnostic.wide d (Agnostic.U s ε)
    (agnosticAC n s d ε δ).Correct (Cost.agnQ n d w ε δ) id
      (fun y => Agnostic.algorithm d w y ε δ) := by
  rw [agnosticAC,Schedule.U_eq]; exact agnostic_eq ..

theorem margin_eq [NeZero b] [NeZero m] (h : l.Models A) (hc : A.tape.Commutable)
    (hb : Dyadic b) (ε δ : ℚ) :
    (margin l b m ε δ).Correct (Cost.marginBatch ε δ (A.queries b)) Threshold.label
      (fun y => Threshold.train (A.reconstruct b m) y ε δ) := by
  rw [margin,Schedule.trials_eq,Schedule.validate_eq]
  exact single_correct h hc hb

theorem trade_eq (n m d D : ℕ) (W ε δ : ℚ) :
    (trade n m d D W ε δ).Correct (Cost.tradeQ n m d D W ε δ) Threshold.label
      (fun y => Threshold.train (Threshold.reconstruction n m d D W ε) y ε δ) := by
  simp only [trade,Schedule.count_eq,Schedule.level_eq]
  exact margin_eq (localLine_eq _ _ _) (Oracle.line_comm _ _ _) (RandomBits.trade _ _ _) _ _

theorem sparse_eq (n m d D : ℕ) (W ε δ : ℚ) :
    let u := Sparse.accuracy m d D W ε
    let q := (Reduction.machine n (Sparse.limit D u) u).queries (Threshold.blocks m d D)
    (sparse n m d D W ε δ).Correct (Cost.marginBatch ε δ q) Threshold.label
      (fun y => Threshold.train (Sparse.run n m d D W ε) y ε δ) := by
  simp only [sparse,Schedule.count_eq,Schedule.level_eq]
  exact margin_eq (localLine_eq _ _ _) (Oracle.line_comm _ _ _) (RandomBits.trade _ _ _) _ _

theorem threshold_eq (n m d : ℕ) (W ε δ : ℚ) :
    (threshold n m d W ε δ).Correct (Cost.fastQ n (Threshold.beta m (d+1)) d W ε δ)
      Threshold.label (fun y => Threshold.train (Threshold.fast n m d W ε) y ε δ) := by
  simp only [threshold,Schedule.beta_eq,Schedule.precision_eq]
  exact margin_eq (parity_eq _ _ _) (Arithmetic.parity_comm _ _) (RandomBits.beta _ _) _ _

theorem realizable_eq (n s d : ℕ) (ε δ : ℚ) :
    (realizable n s d ε δ).Correct (Cost.mainQ n s d ε δ) Threshold.label
      (fun y => Realizable.algorithm s d y ε δ) := by
  simp only [realizable,Schedule.costs_eq,Cost.mainQ,Realizable.algorithm]
  split
  · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using
      trade_eq n (positions s (d+2)) d (Params.width (residualDepth (positions s (d+2))))
        (2*s+3) ε δ
  · simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using
      threshold_eq n (positions s (d+2)) d (2*s+3) ε δ

end DNF.Run

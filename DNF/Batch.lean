import DNF.Quantization
import DNF.Cuts
import DNF.Arrays
import DNF.Independent

/-! Compilation of the empirical-table learner to fixed queries. The
round index is selected first, saving any unused suffix of rounds.
Tapes in the vector are in reverse chronological order. -/
noncomputable section
open Finset
namespace DNF.Batch
open Restriction Color Oracle Quadratic
variable {n b m B L i : ℕ} [NeZero b] [NeZero m] (A : Algorithm n)

abbrev Tape (A : Algorithm n) (b m : ℕ) [NeZero b] := Random A.tape b m
abbrev History (A : Algorithm n) (b m i : ℕ) [NeZero b] := Fin i → Tape A b m

def address (a : History A b m i) (j : Fin i × Addresses b A.κ) :=
  site A.tape (a j.1) j.2
def batch (a : History A b m i) := univ.image (address A a)

omit [NeZero m] in
theorem size (a : History A b m i) : (batch A a).card ≤ i*A.queries b :=
  card_image_le.trans (by rw [card_univ,Fintype.card_prod,Fintype.card_fin,A.addresses])

omit [NeZero m] in
theorem uniform_query (j : Fin i × Addresses b A.κ) (f : Word n → ℝ) :
    ((tapes A.tape b m).iid i).avg (fun a => f (address A a j)) = (uniform _).avg f :=
  ((tapes A.tape b m).iid_coord j.1 (fun t => f (site A.tape t j.2))).trans
    (A.accesses j.2 f)

def state (v : Score (Word n)) : ∀ {i}, History A b m i → Score (Word n)
  | 0,_ => zero
  | i+1,a => Color.run A.tape (a 0) (input i (state v (Fin.tail a)) v)

/-- Only the final data array and its tape enter the body of `calcGrid`. -/
def evaluate (v : Word n → ℝ) : ∀ {i}, History A b m i → Word n → ℝ
  | 0,_ => fun _ => 0
  | i+1,a =>
    let prev := evaluate v (Fin.tail a)
    let data := fun j =>
      let x := site A.tape (a 0) j
      ((i:ℝ)*prev x+v x)/(i+1:ℝ)
    calcGrid A.tape (a 0) data

theorem eval_state (v : Score (Word n)) (a : History A b m i) :
    evaluate A v.val a = (state A v a).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [evaluate,state,ih]
    exact funext (A.evaluates _ (input i (state A v (Fin.tail a)) v))

theorem depends (a : History A b m i) (v w : Score (Word n))
    (h : ∀ x ∈ batch A a, v.val x = w.val x) : state A v a = state A w a := by
  apply Subtype.ext
  rw [← eval_state,← eval_state]
  have e (j) := h _ (mem_image_of_mem (address A a) (mem_univ j))
  clear h
  induction i with
  | zero => rfl
  | succ i ih =>
    have k := ih (Fin.tail a) (fun j => e (j.1.succ,j.2))
    rw [evaluate,evaluate,k]
    apply congrArg (calcGrid A.tape (a 0))
    funext j
    have l : v.val (site A.tape (a 0) j) = w.val (site A.tape (a 0) j) := e (0,j)
    simp only [l]

theorem state_law (hc : A.tape.Commutable) (v : Score (Word n)) (i : ℕ) :
    states (fun _ => A.reconstruct b m) v i =
      ((tapes A.tape b m).iid i).map (state A v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply Law.same
    intro f
    rw [states,ih]
    simp only [Algorithm.reconstruct,program,Law.iid,Law.avg_bind,Law.avg_map,state,
      Fin.cons_zero,Fin.tail_cons]
    -- Integrate the older tapes before the fresh one.
    exact Law.iid_comm (tape_comm hc) i (tapes A.tape b m) _

theorem precise_state (a : History A b m i) (h : ∀ j, Good A b m B (a j))
    (v : Score (Word n)) : Local.Grid (B*m^2) (state A v a).val := by
  cases i with
  | zero => exact fun _ => ⟨0,by simp [state,zero]⟩
  | succ i => exact round_grid _ (h 0) _

variable [NeZero L] [NeZero B]
def predictAt (B L : ℕ) (a : History A b m i) (v : Score (Word n))
    (j : Fin (2*(L*(B*m^2)))) : Hyp (Word n) :=
  output (predict L i (state A v a)) (threshold _ j)

def simulate (B b m L : ℕ) [NeZero b] [NeZero m] [NeZero B] [NeZero L] (y : Score (Word n)) :=
  (uniform (Fin (L^2))).bind fun i =>
    ((tapes A.tape b m).iid i.val).bind fun a =>
      (answers y (batch A a) (L^2)).bind fun v =>
        (uniform _).map (predictAt A B L a v)

theorem compiled (hc : A.tape.Commutable) (h : Precise B A) (y : Score (Word n)) :
    simulate A B b m L y = learn (fun _ => A.reconstruct b m) L y := by
  apply Law.same
  intro f
  rw [simulate,learn,Law.avg_bind,Law.avg_bind]
  unfold trial
  simp only [Law.avg_bind]
  rw [table_comm y _ (uniform (Fin (L^2)))]
  apply Law.congr
  intro i
  simp_rw [state_law A hc]
  simp only [Law.avg_bind,Law.avg_map]
  rw [table_comm y _ ((tapes A.tape b m).iid i.val)]
  apply Law.iid_support (grid_precision h) i.val
  intro a ha
  refine (defer y _ _ _ ?_).trans ?_
  · intro v w e
    simp only [predictAt,depends A a v w e]
  · apply Law.congr
    intro v
    rw [exact_round _ (predict_grid i.val _ (precise_state A a ha v))]
    rfl

theorem agnostic (n D u : ℕ) (b : ℕ) [NeZero b] (y : Score (Word n)) (ε δ : ℝ) :
    let k := Description.lengthBound D u
    let H := Reduction.machine n k u
    let N := Params.validation (ε/2) δ (Agnostic.trials ε δ)
    Agnostic.run D b u y ε δ =
      validate (simulate H (Local.denom (3*u+1)) b (Reduction.padding u)
        (Agnostic.scale ε) y) y (Agnostic.trials ε δ) N := by
  dsimp only [Reduction.machine]
  rw [compiled _ (line_comm _ _ _) (local_precision _ _ _)]
  rfl

theorem realizable (b m : ℕ) [NeZero b] [NeZero m] (Y : Hyp (Word n)) (ε δ : ℝ) :
    let y := Threshold.label Y
    let fit := fun t => (⟨fun x => sgn (calcGrid A.tape t (Y.val ∘ site A.tape t) x),
      sign_sgn _⟩ : Hyp (Word n))
    Threshold.train (A.reconstruct b m) Y ε δ =
      validate ((tapes A.tape b m).map fit) y (Threshold.trials δ)
        (Params.validation ε δ (Threshold.trials δ)) := by
  dsimp only [Threshold.train]
  congr 1
  apply Law.same
  intro f
  simp only [Algorithm.reconstruct,program,Law.avg_map]
  apply Law.congr
  intro t
  apply congrArg f
  apply Subtype.ext
  funext x
  exact congrArg sgn (A.evaluates t (Threshold.label Y) x).symm

end DNF.Batch

import DNF.Parameters
import DNF.Circuits

/-! The agnostic algorithm, comparison against an arbitrary fixed target,
and bottom truncation. The same procedure handles a union of polarities. -/
noncomputable section
open Finset
namespace DNF.Agnostic
open Restriction Description Circuit Params
variable {n s w d D b u l : ℕ} {ε δ ξ : ℝ} {f : Pred n} {p q : Rate}

def sign (f : Pred n) : Hyp (Word n) := ⟨signed f,is_sign f⟩
def scale (ε : ℝ) := up (16/ε)
instance (ε : ℝ) : NeZero (scale ε) := by unfold scale; infer_instance
def accuracy (D b l : ℕ) := max (64*D) (bits (64*b*l^3))

def trials (ε δ : ℝ) := repeats (ε/2/5) δ
instance (ε δ : ℝ) : NeZero (trials ε δ) := by unfold trials; infer_instance
def run (D b u : ℕ) [NeZero b] (y : Score (Word n)) (ε δ : ℝ) :=
  let R := Reduction.program n b u (lengthBound D u)
  validate (Quadratic.learn (fun _ => R) (scale ε) y) y (trials ε δ)
    (validation (ε/2) δ (trials ε δ))

theorem guarantee [NeZero b] (s : Reduction.Setup p q w D u b)
    (acc : bits (64*b*(scale ε)^3) ≤ u) (repr : Before p w (signed f) 3 ξ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2^u) (y : Score (Word n))
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (run D b u y ε δ).prob (fun h => risk y.val (signed f)+ε/2 < risk y.val h.val) ≤ δ := by
  let R := fun _ : ℕ => Reduction.program n b u (lengthBound D u)
  let ρ := Reduction.rho b u 3 ξ 1
  have hl : (0:ℝ) < scale ε := Nat.cast_pos.mpr (NeZero.pos _)
  have hρ : 0 ≤ ρ := by unfold ρ Reduction.rho Reduction.tolerance; positivity
  have hsmall : ρ ≤ 1/(2*(scale ε:ℝ)^3) := by
    have h1 := s.room
    have h2 := s.width
    refine (Reduction.agnostic_error b (by omega) hx').trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [bits_le.mp acc,show (0:ℝ) ≤ b*(scale ε:ℝ)^3 by positivity]
  have ok : Quadratic.Accurate R (sign f) hl ρ (scale ε ^ 2) := by
    constructor
    · exact fun _ _ g => Reduction.reconstruction s repr zero_le_one (is_sign f).bounded g
    · exact fun _ _ g => Reduction.convex s (by norm_num) hx zero_le_one g _ (by positivity)
  have size : 8 ≤ ε/2*scale ε := by
    have h : 16/ε ≤ (scale ε:ℝ) := round _
    linarith [(div_le_iff₀ he).mp h]
  have e := Quadratic.criterion ok hρ hsmall size y
  exact agnostic_validation (sign f) y _ (by positivity : 0 < ε/2) (by linarith) e
    (repeat_ok (by positivity) (by linarith) hd) (validate_ok (by positivity) hd _)

theorem perturb (y : Score (Word n)) (f g : Pred n) :
    risk y.val (signed g) ≤ risk y.val (signed f) +
      (uniform _).prob (fun x => ¬(f x ↔ g x)) := by
  have h : l1 (signed f - signed g) ≤ 2*(uniform _).prob (fun x => ¬(f x ↔ g x)) := by
    rw [prob_event,← Law.scale]
    apply Law.mono
    intro x
    by_cases e : f x ↔ g x
    · simp [signed,bit,e]
    · rw [event_true e,mul_one]; exact diff_le_two (is_sign f).bounded (is_sign g).bounded x
  have a := (le_abs_self _).trans (corr_bound y.property (signed f - signed g))
  rw [corr_sub] at a
  unfold risk; linarith

theorem transfer [NeZero b] (s : Reduction.Setup p q w D u b)
    (acc : bits (64*b*(scale ε)^3) ≤ u) {g : Pred n} (repr : Before p w (signed g) 3 ξ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/2^u) (small : (uniform _).prob (fun x => ¬(f x ↔ g x)) ≤ ε/2)
    (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (run D b u y ε δ).prob (fun h => risk y.val (signed f)+ε < risk y.val h.val) ≤ δ := by
  refine le_trans ?_ (guarantee s acc repr hx hx' y he hu hd)
  exact Law.prob_mono _ fun _ h => by linarith [perturb y f g]

def Size (s : ℕ) (f : Pred n) :=
  ∃ (a : Bool) (C : List (Pattern n)), C.length ≤ s ∧
    ∀ x, f x ↔ (satisfies C x ↔ a = true)

theorem trim_size (hf : Size s f) (w : ℕ) :
    ∃ g, Simple w g ∧ (uniform _).prob (fun x => ¬(f x ↔ g x)) ≤ s*(1/2:ℝ)^w := by
  classical
  obtain ⟨a,C,hs,e⟩ := hf
  let L := C.filter fun T => decide (T.vars.card ≤ w)
  let g := fun x => satisfies L x ↔ a = true
  let A := C.toFinset.filter fun T => w < T.vars.card
  have bound (T) (h : T ∈ A) : (uniform _).prob T.holds ≤ (1/2:ℝ)^w := by
    rw [T.probability]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp h).2.le
  refine ⟨g,⟨a,L,fun T ht => of_decide_eq_true (List.mem_filter.mp ht).2,
    fun x => by cases a <;> simp [g]⟩,?_⟩
  refine le_trans ?_ (((uniform _).union_finite A Pattern.holds bound).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans
      (C.toFinset_card_le.trans hs))) (by positivity)))
  apply Law.prob_mono
  intro x h
  by_contra k
  have eq : satisfies C x ↔ satisfies L x := by
    refine ⟨fun h T ht => h T (List.mem_filter.mp ht).1,fun h T ht => ?_⟩
    by_cases b : T.vars.card ≤ w
    · exact h T (List.mem_filter.mpr ⟨ht,decide_eq_true b⟩)
    · exact fun a => k ⟨T,mem_filter.mpr ⟨List.mem_toFinset.mpr ht,lt_of_not_ge b⟩,a⟩
  exact h (by rw [e,eq])

def U (s : ℕ) (ε : ℝ) := bits (2*s/ε)
theorem tail (he : 0 < ε) (hw : U s ε ≤ w) : s*(1/2:ℝ)^w ≤ ε/2 := by
  have h := bits_le.mp hw
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_le_iff₀ he).mp h]

def blocks (d w : ℕ) := (thin w)^d * shrink w (width w)
instance (d w : ℕ) : NeZero (blocks d w) := by unfold blocks; infer_instance
def amt (d w : ℕ) (ε : ℝ) := accuracy (width w) (blocks d w) (scale ε)
def algorithm (d w : ℕ) (y : Score (Word n)) (ε δ : ℝ) :=
  run (width w) (blocks d w) (amt d w ε) y ε δ

theorem config (d : ℕ) (hw : 2 ≤ w) (ε : ℝ) :
    Reduction.Setup ((Params.rate (thin w)).power d) (Params.rate (shrink w (width w)))
      w (width w) (amt d w ε) (blocks d w) := by
  rw [power]
  exact setup _ (width_range hw).1 (width_range hw).2 (le_max_left _ _)

theorem simple (hw : 2 ≤ w) (hf : Simple w f) (y : Score (Word n))
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm 0 w y ε δ).prob (fun h => risk y.val (signed f)+ε < risk y.val h.val) ≤ δ := by
  have c := config 0 hw ε
  rw [show ∀ p : Rate, p.power 0 = Rate.all by intro; simp [Rate.power,Rate.all]] at c
  exact transfer (f := f) c (le_max_right _ _) (dnf_before hf) le_rfl (by positivity)
    (by simp [Law.prob,Law.const]; positivity) y he hu hd

/-- The same learner for DNFs and CNFs, including the union. -/
theorem dnf (hf : Size s f) (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm 0 (U s ε+2) y ε δ).prob
      (fun h => risk y.val (signed f)+ε < risk y.val h.val) ≤ δ := by
  obtain ⟨g,hg,e⟩ := trim_size hf (U s ε+2)
  have c := config 0 (by omega : 2 ≤ U s ε+2) ε
  rw [show ∀ p : Rate, p.power 0 = Rate.all by intro; simp [Rate.power,Rate.all]] at c
  exact transfer c (le_max_right _ _) (dnf_before hg) le_rfl (by positivity)
    (e.trans (tail he (by omega))) y he hu hd

theorem circuits (hf : Computes s (d+2) f) (hw : 2 ≤ w) (hm : U s ε ≤ w)
    (slack : (d:ℝ) * ((positions s (d+2):ℝ)*(1/8:ℝ)^(w-1)) ≤ 1/2^amt d w ε)
    (y : Score (Word n)) (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) :
    (algorithm d w y ε δ).prob (fun h => risk y.val (signed f)+ε < risk y.val h.val) ≤ δ := by
  obtain ⟨g,hg,e⟩ := reduce_width hf ((Nat.le_succ _).trans (enough s (d+2)))
    (by omega : 1 ≤ w)
  exact transfer (config d hw ε) (le_max_right _ _) (one (by omega) (Params.small w) hg)
    (by positivity) slack (e.trans (tail he hm)) y he hu hd

end DNF.Agnostic

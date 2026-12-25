import DNF.Sections
import DNF.Color

/-! The actual random partition and nonadaptive grid on a fixed cube.
The same tapes and input array serve all the output sections. -/
noncomputable section
open Finset
namespace DNF
open Restriction
variable {X : Type} [Fintype X] [Nonempty X] {κ : ℕ}

def UniformList (μ : Law (Line X κ)) :=
  ∀ i g, μ.avg (fun l => g (l.site i)) = (uniform X).avg g

def Matches (μ : Law (Line X κ)) (Q : (X → ℝ) → Prop) (η : ℝ) :=
  ∀ f, Bounded f → μ.prob (fun l => ¬Line.Matches Q η f l) ≤ η

def Calibrates (μ : Law (Line X κ)) (η : ℝ) :=
  ∀ f, Bounded f → μ.prob (fun l => ¬Line.Calibrated η f l) ≤ η

namespace Color
open Cartesian
variable {n b m : ℕ} {P : Word n → ℝ} {Q : (Word n → ℝ) → Prop} {η H A E : ℝ}
  (μ : Law (Line (Word n) κ))

private theorem align {f g : Word n → ℝ} (h : f = g) (r : Law (Rep Q g)) :
    ∃ r' : Law (Rep Q f), r'.avg Rep.weight = r.avg Rep.weight ∧
      r'.avg (fun s => l1 s.err) = r.avg (fun s => l1 s.err) := by
  subst g; exact ⟨r,rfl,rfl⟩

variable [NeZero b]

theorem evidence (ok : Matches μ Q η) (h : OnLines (rate b) Q P A E) :
    ∃ e : ∀ c : Paint n b, ∀ i : Fin b, (rows μ i).Evidence (P ∘ read c) η,
      (∀ i, (uniform _).avg (fun c => (e c i).weight) ≤ A) ∧
      (∀ i, (uniform _).avg (fun c => (e c i).error) ≤ E) := by
  obtain ⟨r,hw,he⟩ := h
  choose reps w err using fun (c : Paint n b) (i : Fin b) (z : Rest n i) =>
    align (slice_eq μ i c z P) (r (lineMask i c z))
  refine ⟨fun c i => ⟨Q,reps c i,ok⟩,fun i => ?_,fun i => ?_⟩
  · change (uniform _).avg (fun c => (uniform (Rest n i)).avg
      (fun z => (reps c i z).avg Rep.weight)) ≤ A
    simp_rw [w]
    rw [lineMask_law i (fun s => (r s).avg Rep.weight)]
    exact hw
  · change (uniform _).avg (fun c => (uniform (Rest n i)).avg
      (fun z => (reps c i z).avg (fun a => l1 a.err))) ≤ E
    simp_rw [err]
    rw [lineMask_law i (fun s => (r s).avg (fun a => l1 a.err))]
    exact he

theorem lifted (ok : Matches μ Q η) (h : OnLines (rate b) Q P A E)
    (hh : 0 ≤ H) (he : 0 ≤ η) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n))
    (s : List (Fin b)) :
    (uniform (Paint n b)).avg (fun c => (draw (rows μ) s).avg
      (fun t => |corr (P ∘ read c) ((g.val ∘ read c) - ideal (rows μ) s t (g.val ∘ read c))|)) ≤
      s.length * (η*A+2*E+2*H*η) := by
  obtain ⟨e,hw,herr⟩ := evidence μ ok h
  refine ((uniform _).mono fun c => correlation _ s (e c) hh he (fun x => hp _)
    (g := g.val ∘ read c) (fun _ => g.property _)).trans ?_
  induction s with
  | nil => simp [Law.const]
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    rw [Law.add,Law.add,Law.add,Law.scale,Law.scale,Law.const,add_mul,one_mul,add_comm]
    exact add_le_add ih (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hw i) he)
      (mul_le_mul_of_nonneg_left (herr i) (by norm_num))) le_rfl)

abbrev Draw (b : ℕ) := Tapes (rows μ) (List.finRange b)
abbrev Pad (n b m : ℕ) [NeZero b] := Fin (m^2) → Rest n (0 : Fin b)
abbrev Random (b m : ℕ) [NeZero b] := Paint n b × Draw μ b × Pad n b m

def tapes (b m : ℕ) [NeZero b] : Law (Random μ b m) :=
  (uniform _).bind fun c => (draw (rows μ) (List.finRange b)).bind fun t =>
    ((uniform _).iid (m^2)).map fun z => (c,t,z)

def full (c : Paint n b) (t : Draw μ b) (g : Score (Word n)) : Score (Rows n b) :=
  ⟨ideal (rows μ) (List.finRange b) t (g.val ∘ read c),
    safe _ _ _ (fun _ => g.property _)⟩

variable [NeZero m]
def run (r : Random μ b m) (g : Score (Word n)) : Score (Word n) :=
  Section.project (pack r.1 0) (full μ r.1 r.2.1 g) r.2.2

def program (b m : ℕ) [NeZero b] [NeZero m] :=
  (tapes μ b m).map (run μ)

abbrev Addresses (b κ : ℕ) := Index κ (List.finRange b)
def site (r : Random μ b m) (i : Addresses b κ) : Word n :=
  read r.1 (address (rows μ) (List.finRange b) r.2.1 i (fun _ _ => false))

def calcGrid (r : Random μ b m) (data : Addresses b κ → ℝ) (x : Word n) :=
  (uniform (Fin (m^2))).avg fun j =>
    eval (rows μ) (List.finRange b) r.2.1 data (pack r.1 0 (x,r.2.2 j))

omit [NeZero m] in
theorem marginal (u : UniformList μ) (i : Addresses b κ) (f : Word n → ℝ) :
    (tapes μ b m).avg (fun r => f (site μ r i)) = (uniform _).avg f := by
  simp only [tapes,Law.avg_bind,Law.avg_map,site,Law.const]
  refine Eq.trans ((uniform _).congr (fun c => (uniform_address (rows μ)
    (List.finRange b) (partition μ) (fun _ => u) i (fun _ _ => false)
    (fun x => f (read c x))).trans (read_uniform c 0 f))) (Law.const _ _)

theorem nonadaptive (r : Random μ b m) (g : Score (Word n)) (x : Word n) :
    calcGrid μ r (g.val ∘ site μ r) x = (run μ r g).val x := by
  apply Law.congr
  intro j
  exact Cartesian.nonadaptive _ _ (partition μ) r.2.1 (g.val ∘ read r.1)
    (fun _ _ => false) _

theorem queries (b κ : ℕ) : Fintype.card (Addresses b κ) = κ^b := by
  exact (Cartesian.queries (κ := κ) (List.finRange b)).trans (by rw [List.length_finRange])

theorem grid (ok : Matches μ Q η) (h : OnLines (rate b) Q P A E)
    (hh : 0 ≤ H) (he : 0 ≤ η) (hp : ∀ x, |P x| ≤ H) (g : Score (Word n)) (m : ℕ) [NeZero m] :
    (program μ b m).avg (fun F => |corr P (g.val-(F g).val)|) ≤
      b*(η*A+2*E+2*H*η) + H*(1/m) := by
  simp only [program,tapes,Law.avg_map,Law.avg_bind,run]
  have k := lifted μ ok h hh he hp g (List.finRange b)
  rw [List.length_finRange] at k
  refine le_trans ?_ (add_le_add k le_rfl)
  conv_rhs => rhs; rw [← (uniform (Paint n b)).const (H*(1/m))]
  rw [← Law.add]
  apply Law.mono
  intro c
  conv_rhs => rhs; rw [← (draw (rows μ) (List.finRange b)).const (H*(1/m))]
  rw [← Law.add]
  exact Law.mono _ fun t => Section.corr_project (pack c 0) (read c) (full μ c t g)
    (unpack _ _) P g.val hh hp m

theorem convex (cal : Calibrates μ η) (he : 0 ≤ η) (g : Score (Word n))
    (b m : ℕ) [NeZero b] [NeZero m] (Φ : Potential) {a : ℝ} (ha : 0 ≤ a) :
    (program μ b m).avg (fun F => energy Φ a (F g).val - energy Φ a g.val) ≤
      3*a*b*η := by
  simp only [program,tapes,Law.avg_map,Law.avg_bind,run]
  apply Law.le
  intro c
  have k := potential (rows μ) (List.finRange b) Φ (fun _ => cal) ha he
    (g := g.val ∘ read c) (fun _ => g.property _)
  rw [List.length_finRange] at k
  exact le_trans (Law.mono _ fun t => Section.energy_project (pack c 0) (read c)
    (full μ c t g) (unpack _ _) Φ a g.val m) k

end Color
end DNF

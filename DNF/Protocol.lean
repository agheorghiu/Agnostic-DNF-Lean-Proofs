import DNF.Training
import DNF.GridCoins

/-! A common nonadaptive protocol. Positions (including unused ones) are
marginally uniform. Repeated occurrences read the samples at one position.
The validation inputs and all training addresses are drawn before labels.
The cost certificate applies to arbitrary responses and prediction bits. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Restriction Oracle
variable {n R J N : ℕ}

structure Plan (n : ℕ) where
  Seed : Type
  Pos : Type
  [fin : Fintype Pos]
  [numbers : Numbered Pos]
  draw : Law Seed
  swap : draw.Commutable
  addr : Seed → Pos → Word n
  marginal : ∀ j f, draw.avg (fun t => f (addr t j)) = (uniform _).avg f
  K : ℕ
  [pos : NeZero K]
  fit : Seed → Score (Word n) → Hyp (Word n)
  local_fit : ∀ t (v w : Score (Word n)), (∀ j, v.val (addr t j) = w.val (addr t j)) →
    fit t v = fit t w

attribute [instance] Plan.fin Plan.numbers Plan.pos

namespace Plan
variable (P : Plan n)

def sites (t : P.Seed) := univ.image (P.addr t)
def sample (y : Score (Word n)) (t : P.Seed) :=
  (answers y (P.sites t) P.K).map (P.fit t)
def run (y : Score (Word n)) := P.draw.bind (P.sample y)
def calls (J N : ℕ) := J * (Fintype.card P.Pos * P.K) + N
def Efficient (R : ℕ) (t : P.Seed) :=
  ∀ {X : Type} {S : Set (X → ℝ)} (v : X → Score (Word n)) (z : X → Word n),
    (∀ x, Local.Grid P.K (v x).val) →
    (∀ j, Small S R 3 (fun x => (v x).val (P.addr t j))) → Bits S R 0 z →
    Small S R 86 (fun x => (P.fit t (v x)).val (z x))

structure Certified (R J N : ℕ) : Prop where
  base : 4 ≤ R
  samples : P.K ≤ R
  trials : J ≤ R
  validation : N ≤ R
  build : P.draw.Supports (P.Efficient R)

variable (y : Score (Word n))

theorem sample_table (t : P.Seed) : P.sample y t = (table y P.K).map (P.fit t) := by
  apply Law.same; intro f
  simp only [sample,Law.avg_map]
  exact defer y _ _ _ (fun v w e => congrArg f
    (P.local_fit t v w (fun j => e _ (mem_image_of_mem _ (mem_univ j)))))

def labelAt (x : Word n) :=
  (Law.weighted _ (labelWeight_pos y x) (labelWeight_sum y x)).map (Prod.mk x)

theorem batch [NeZero J] :
    validate (P.run y) y J N =
      (P.draw.iid J).bind fun t =>
        ((uniform (Word n)).iid N).bind fun u =>
          (Law.sequence (P.sample y) t).bind fun v =>
            (Law.sequence (labelAt y) u).map (DNF.select v) := by
  apply Law.same; intro f
  rw [validate,run,Law.separate P.swap,validation_first]
  simp only [Law.avg_bind,Law.avg_map]
  apply Law.congr; intro t
  exact (Law.finite_comm ((uniform (Word n)).iid N) _ (fun u v =>
    (Law.sequence (labelAt y) u).avg (fun z => f (DNF.select v z)))).symm

theorem uniform_training (i : Fin J) (j : P.Pos) (k : Fin P.K) (f : Word n → ℝ) :
    (P.draw.iid J).avg (fun t => f ((fun _ : Fin P.K => P.addr (t i) j) k)) = (uniform _).avg f :=
  (P.draw.iid_coord i _).trans (P.marginal j f)

theorem uniform_validation (i : Fin N) (f : Word n → ℝ) :
    ((uniform _).iid N).avg (fun u => f (u i)) = (uniform _).avg f :=
  Law.iid_coord _ _ _

def Responses (t : P.Seed) := Fin P.K → Hyp (P.sites t)
def empirical (t : P.Seed) (r : P.Responses t) : Score (Word n) :=
  fill (P.sites t) ⟨fun x => (uniform (Fin P.K)).avg (fun i => (r i).val x),
    fun x => ((uniform (Fin P.K)).abs_avg _).trans (Law.le _ fun i => (r i).property.bounded x)⟩

theorem precision (t : P.Seed) (r : P.Responses t) : Local.Grid P.K (P.empirical t r).val := by
  intro x
  simp only [empirical,fill]
  split
  · rename_i h
    have z : Local.Grid 1 (fun i => (r i).val ⟨x,h⟩) := by
      intro i
      simpa using Local.int_sign (r i).property ⟨x,h⟩
    simpa using Oracle.average z
  · exact ⟨0,by simp⟩

theorem reads (t : P.Seed) :
    P.sample y t = ((labels (view (P.sites t) y)).iid P.K).map fun r =>
      P.fit t (P.empirical t r) := rfl

def result [NeZero J] (t : Fin J → P.Seed) (u : Fin N → Word n)
    (r : ∀ i, P.Responses (t i)) (b : Fin N → Bool) :=
  DNF.select (fun i => P.fit (t i) (P.empirical (t i) (r i))) (fun j => (u j,b j))

def Compiles (R : ℕ) [NeZero J] (t : Fin J → P.Seed) (u : Fin N → Word n) :=
  ∀ {X : Type} {S : Set (X → ℝ)} (r : X → ∀ i, P.Responses (t i)) (b : X → Fin N → Bool)
    (z : X → Word n),
    (∀ i j k, Small S R 0 (fun x => (r x i j).val k)) →
    (∀ j, Small S R 0 (fun x => signOf (b x j))) → Bits S R 0 z →
    Small S R 106 (fun x => (P.result t u (r x) (b x)).val (z x))

theorem circuit [NeZero J] (h : P.Certified R J N) :
    (P.draw.iid J).Supports (fun t => ∀ u : Fin N → Word n, P.Compiles R t u) := by
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  intro f g eq
  apply Law.iid_support h.build J
  intro t ht
  apply eq
  intro u X S r b z hr hb hz
  let v (x : X) (i : Fin J) := P.empirical (t i) (r x i)
  let cs (x : X) (i : Fin J) := P.fit (t i) (v x i)
  let e (x : X) (i : Fin J) := Law.sampleAvg (loss (cs x i)) (fun j => (u j,b x j))
  have val (i j) : Small S R 3 (fun x => (v x i).val (P.addr (t i) j)) := by
    have hj : P.addr (t i) j ∈ P.sites (t i) := mem_image_of_mem _ (mem_univ j)
    simp only [v,empirical,fill,dif_pos hj,uniform]
    exact (Small.sum (by simpa using h.samples) fun l => hr i l ⟨_,hj⟩).two .div
      (.lit (Fintype.card (Fin P.K)) (natural (by simpa using h.samples)))
  have c (i) (w : X → Word n) (hw : Bits S R 0 w) :
      Small S R 86 (fun x => (cs x i).val (w x)) := ht i _ w
        (fun x => P.precision (t i) (r x i)) (val i) hw
  have jCap : Fintype.card (Fin J) ≤ R := by simpa using h.trials
  have eCap (i) : Small S R 92 (fun x => e x i) := by
    have l (j) := ((Small.lit 1 Fits.one).two .sub ((hb j).two .mul (c i _ (fixed (u j))))).two .div
      (.lit 2 two)
    exact (Small.sum (by simpa using h.validation) l).two .div (.lit N (natural h.validation))
  exact (Small.select jCap (idx := fun x => best (e x)) (u := fun x i => (cs x i).val (z x))
    (Small.choose jCap eCap) (fun i => c i _ hz)).up (by decide)

theorem deterministic {X : Type} [Fintype X] (Y : Hyp X) (v : Score X) (hv : v.val = Y.val) :
    table v 1 = Law.point v := by
  classical
  have hl : labels v = Law.point Y := by
    apply Law.same; intro f
    let a (x : X) := decide (Y.val x = 1)
    have e (x) : signOf (a x) = Y.val x ∧ labelWeight v x (a x) = 1 := by
      rcases Y.property x with h|h <;> norm_num [a,signOf,labelWeight,fraction,hv,h]
    simp only [labels,Law.avg_map,Law.products,Law.weighted,Law.avg_point]
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · rw [prod_eq_one (fun i _ => (e i).2),one_mul]
      exact congrArg f (Subtype.ext (funext fun x => (e x).1))
    · intro z _ ne
      obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
      have h : labelWeight v x (z x) = 0 := by
        rcases Y.property x with h|h <;> cases hz : z x <;>
          norm_num [a,hz,h,hv,labelWeight,fraction] at hx ⊢
      rw [prod_eq_zero (mem_univ x) h,zero_mul]
  apply Law.same; intro f
  simp only [table,hl,Law.iid,Law.avg_map,Law.avg_bind,Law.avg_point]
  apply congrArg f
  apply Subtype.ext; funext x
  simp [uniform,Fin.sum_univ_one,hv]

end Plan

/-- One protocol, including its seed law and all its address and evaluation
rules, must work for every labeling. -/
def Realizes {Y : Type} (R q : ℕ) (label : Y → Score (Word n)) (μ : Y → Law (Hyp (Word n))) :=
  ∃ (P : Plan n) (J N : ℕ) (_ : NeZero J), P.Certified R J N ∧ P.calls J N = q ∧
    P.draw.Coins (RandomBits.seedBudget n R) ∧
    ∀ y, validate (P.run (label y)) (label y) J N = μ y

end DNF.Arithmetic

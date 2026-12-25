import DNF.Grid

/-! A list of directions runs from the final line evaluation back to the
input array. This order makes the query addresses explicit. The block
decompositions can differ in dimension and can include singleton blocks. -/
noncomputable section
open Finset
namespace DNF.Cartesian

variable {I X R : Type} {κ : ℕ} (B : I → Block X κ)

def put (i : I) (u : (B i).A) (x : X) :=
  (B i).join (((B i).join.symm x).1,u)

def get (i : I) (x : X) := ((B i).join.symm x).2

structure Partition (s : List I) : Prop where
  separate : ∀ x y, (∀ i ∈ s, get B i x = get B i y) → x = y
  other : ∀ i j, i ≠ j → ∀ u x, get B i (put B j u x) = get B i x

def Tapes : List I → Type
  | [] => Unit
  | i::s => Line (B i).A κ × Tapes s

def draw : ∀ s, Law (Tapes B s)
  | [] => Law.point ()
  | i::s => (draw s).bind fun t => (B i).tape.map fun l => (l,t)

def ideal : ∀ s, Tapes B s → (X → ℝ) → X → ℝ
  | [], _, g => g
  | i::s, (l,t), g => (B i).applyLine l (ideal s t g)

theorem safe (s : List I) (t : Tapes B s) {g : X → ℝ} (hg : Bounded g) :
    Bounded (ideal B s t g) := by
  induction s with
  | nil => exact hg
  | cons i s ih => exact (B i).safe t.1 (ih t.2)

abbrev Index (κ : ℕ) (s : List I) := Fin s.length → Fin κ

theorem queries (s : List I) : Fintype.card (Index κ s) = κ ^ s.length := by
  simp [Index, Fintype.card_fun]

def calls (κ : ℕ) : List I → ℕ
  | [] => 0
  | _::s => 1 + κ * calls κ s

theorem calculation_count (s : List I) (hk : 1 ≤ κ) :
    calls κ s ≤ s.length * κ ^ s.length := by
  induction s with
  | nil => simp [calls]
  | cons i s ih =>
    simp only [calls, List.length_cons]
    calc
      _ ≤ κ^(s.length+1) + κ * (s.length * κ ^ s.length) :=
        Nat.add_le_add (one_le_pow₀ hk) (Nat.mul_le_mul_left _ ih)
      _ = _ := by ring

def address : ∀ s, Tapes B s → Index κ s → X → X
  | [], _, _, x => x
  | i::s, (l,t), a, x => address s t (Fin.tail a) (put B i (l.site (a (0 : Fin (s.length+1)))) x)

def eval : ∀ s, Tapes B s → (Index κ s → ℝ) → X → ℝ
  | [], _, data, _ => data Fin.elim0
  | i::s, (l,t), data, x =>
    l.eval (fun j => eval s t (fun a => data (Fin.cons j a))
      (put B i (l.site j) x)) (get B i x)

theorem address_same (s : List I) (t : Tapes B s) (a : Index κ s) (x y : X)
    (p : Partition B s) : address B s t a x = address B s t a y := by
  have aux (s : List I) (t : Tapes B s) (a : Index κ s) (i : I) (x y : X)
      (h : i ∈ s ∨ get B i x = get B i y) :
      get B i (address B s t a x) = get B i (address B s t a y) := by
    induction s generalizing x y with
    | nil => simpa [address] using h
    | cons j s ih =>
      apply ih t.2 (Fin.tail a)
      by_cases he : i = j
      · subst j
        right
        simp [get, put]
      · rw [p.other i j he, p.other i j he]
        simpa [he] using h
  exact p.separate _ _ fun i hi => aux s t a i x y (.inl hi)

theorem evaluate (s : List I) (t : Tapes B s) (g : X → ℝ) (x : X) :
    eval B s t (fun a => g (address B s t a x)) x = ideal B s t g x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨l,t⟩ := t
    simp only [eval, address, Fin.cons_zero, Fin.tail_cons, ih, ideal]
    rfl

/-- All addresses may be generated at the same arbitrary point `x₀` before
the input function is seen. No calls to `g` appear inside `eval`. -/
theorem nonadaptive (s : List I) (p : Partition B s) (t : Tapes B s) (g : X → ℝ)
    (x₀ x : X) :
    eval B s t (fun a => g (address B s t a x₀)) x = ideal B s t g x := by
  simp_rw [fun a => address_same B s t a x₀ x p]
  exact evaluate B s t g x

variable [Fintype X] [Nonempty X]

def UniformSites := ∀ (i : I) (j : Fin κ) (f : (B i).A → ℝ),
    (B i).tape.avg (fun l => f (l.site j)) = (uniform (B i).A).avg f

theorem uniform_address (s : List I) (p : Partition B s) (u : UniformSites B)
    (a : Index κ s) (x₀ : X) (f : X → ℝ) :
    (draw B s).avg (fun t => f (address B s t a x₀)) = (uniform X).avg f := by
  have h (s : List I) (a : Index κ s) :
      (draw B s).avg (fun t => (uniform X).avg fun x => f (address B s t a x)) =
      (uniform X).avg f := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [draw, Law.avg_bind, ← ih (Fin.tail a)]
      apply Law.congr
      intro t
      let g := fun y => f (address B s t (Fin.tail a) y)
      let j := a (0 : Fin (s.length+1))
      rw [Law.avg_map]
      change (B i).tape.avg (fun l => (uniform X).avg fun x =>
        g (put B i (l.site j) x)) = (uniform X).avg g
      rw [← uniform_comm, (B i).avg_slice g]
      simp_rw [fun x => u i j (fun v => g (put B i v x))]
      rw [(B i).avg_slice]
      unfold Block.slice
      simp [put, Law.const]
  have eq (t : Tapes B s) (x : X) := address_same B s t a x x₀ p
  simpa only [eq, Law.const] using h s a

variable {P g : X → ℝ} {η H : ℝ}

theorem correlation (s : List I) (e : ∀ i, (B i).Evidence P η)
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hP : ∀ x, |P x| ≤ H) (hg : Bounded g) :
    (draw B s).avg (fun t => |corr P (g-ideal B s t g)|) ≤
    (s.map (fun i => η * (e i).weight + 2 * (e i).error + 2*H*η)).sum := by
  induction s with
  | nil => simp [draw, ideal, corr, Law.const]
  | cons i s ih =>
    simp only [draw, Law.avg_bind, Law.avg_map, ideal, List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← (draw B s).const (η * (e i).weight + 2 * (e i).error + 2*H*η), ← Law.add]
    apply Law.mono
    intro t
    let h := ideal B s t g
    refine le_trans ?_ (add_le_add ((B i).step_corr (e i) hH hη hP (safe B s t hg)) le_rfl)
    rw [← (B i).tape.const |corr P (g-h)|, ← Law.add]
    apply Law.mono
    intro l
    simp only [corr_sub]
    exact abs_sub_le _ _ _ |>.trans_eq (add_comm _ _)

theorem potential (s : List I) (Φ : Potential) {a : ℝ}
    (cal : ∀ i, (B i).Calibration η) (ha : 0 ≤ a) (hη : 0 ≤ η) (hg : Bounded g) :
    (draw B s).avg (fun t => energy Φ a (ideal B s t g) - energy Φ a g) ≤
      3*a*s.length*η := by
  induction s with
  | nil => simp [draw, ideal]
  | cons i s ih =>
    simp only [draw, Law.avg_bind, Law.avg_map, ideal, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show 3*a*(s.length+1:ℝ)*η = 3*a*η + 3*a*s.length*η by ring]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← (draw B s).const (3*a*η), ← Law.add]
    apply Law.mono
    intro t
    refine le_trans ?_ (add_le_add
      ((B i).step_potential Φ (cal i) ha hη (safe B s t hg)) le_rfl)
    rw [Law.sub, Law.sub, Law.const, Law.const]
    exact le_of_eq (by ring)

variable (μ : Law R) (blocks : R → I → Block X κ)

def reconstruct (s : List I) : Law ((X → ℝ) → X → ℝ) :=
  μ.bind fun r => (draw (blocks r) s).map (ideal (blocks r) s)

/-- Proposition 4.1. The partition is a random variable. Neither its law
nor the reconstruction takes the evidence, the comparator, or its norm
as an argument. `nonadaptive`, `queries`, and `calculation_count` give
the implementation of each sampled function. -/
theorem grid (s : List I) (e : ∀ r i, (blocks r i).Evidence P η)
    {A E : ℝ} (hc : ∀ i, μ.avg (fun r => (e r i).weight) ≤ A)
    (he : ∀ i, μ.avg (fun r => (e r i).error) ≤ E)
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hP : ∀ x, |P x| ≤ H) (hg : Bounded g) :
    (reconstruct μ blocks s).avg (fun F => |corr P (g-F g)|) ≤
      s.length * (η*A + 2*E + 2*H*η) := by
  simp only [reconstruct, Law.avg_bind, Law.avg_map]
  refine (μ.mono fun r => correlation _ s (e r) hH hη hP hg).trans ?_
  induction s with
  | nil => simp [Law.const]
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [Law.add, Law.add, Law.add, Law.scale, Law.scale, Law.const, add_mul, one_mul, add_comm]
    exact add_le_add ih (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hc i) hη)
      (mul_le_mul_of_nonneg_left (he i) (by norm_num))) le_rfl)

theorem convex_grid (s : List I) (Φ : Potential) {a : ℝ}
    (cal : ∀ r i, (blocks r i).Calibration η) (ha : 0 ≤ a) (hη : 0 ≤ η) (hg : Bounded g) :
    (reconstruct μ blocks s).avg (fun F => energy Φ a (F g) - energy Φ a g) ≤
      3*a*s.length*η :=
  μ.le fun r => potential _ s Φ (cal r) ha hη hg

end DNF.Cartesian

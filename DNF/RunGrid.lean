import DNF.RunFinders
import DNF.RandomTraining

/-! Executable grid evaluation. Every node stores its children before
evaluating a line. In a sequence of grids, only the most recent array
and its line seeds are needed to evaluate the current predictor. -/
namespace DNF.Run
open Restriction Color Cartesian
variable {n κ b m i L B : ℕ} {X Y : Type}

theorem array_map [Fintype X] [Nonempty X] {f : X → Y} {μ : Law Y}
    (h : (uniform _).map f = μ) (j : ℕ) :
    (uniform (Fin j → X)).map (fun a => f ∘ a) = μ.iid j := by
  rw [← h,← Dynamic.iid_uniform]
  exact Law.same fun g => (Law.map_iid _ f j g).symm

theorem pads [NeZero b] (n m : ℕ) :
    (uniform (Fin (m^2) → Rows n b)).map
      (fun a j (k : {i : Fin b // i ≠ 0}) => a j k.val) =
    (uniform (Rest n (0 : Fin b))).iid (m^2) := by
  refine array_map (X := Rows n b) (Y := Rest n (0 : Fin b))
    (f := fun a k => a k.val) ?_ (m^2)
  apply Law.same; intro f
  have e := uniform_equiv (Equiv.funSplitAt (0 : Fin b) (Word n)) (fun x => f x.2)
  simp only [uniform_prod,Law.const] at e
  exact e

namespace Procedure
variable (p : Procedure n κ) {μ : Law (Line (Word n) κ)}

abbrev Seeds (a : ℕ) (s : List (Fin b)) := Fin s.length → Word a
abbrev Random (n b m a : ℕ) :=
  Paint n b × Seeds a (List.finRange b) × (Fin (m^2) → Rows n b)

def insert (j : Fin b) (w : Word n) (x : Rows n b) :=
  (Equiv.funSplitAt j (Word n)).symm (w,fun k => x k.val)

def address : ∀ s : List (Fin b), Seeds p.coins s → Index κ s → Rows n b → Rows n b
  | [],_,_,x => x
  | j::s,t,a,x => address s (Fin.tail t) (Fin.tail a)
      (insert j (p.site (t (0 : Fin (s.length+1))) (a (0 : Fin (s.length+1)))) x)

def compute : ∀ s : List (Fin b), Seeds p.coins s → (Index κ s → ℚ) → Rows n b → ℚ
  | [],_,d,_ => d Fin.elim0
  | j::s,t,d,x =>
    let z := t (0 : Fin (s.length+1))
    let y := cache fun k => compute s (Fin.tail t) (fun a => d (Fin.cons k a))
      (insert j (p.site z k) x)
    p.eval z y (x j)

def locate (r : Random n b m p.coins) (j : Addresses b κ) :=
  Color.read r.1 (p.address _ r.2.1 j (fun _ _ => false))

variable [NeZero b]

def grid (r : Random n b m p.coins) (d : Addresses b κ → ℚ) (x : Word n) :=
  (∑ j : Fin (m^2), p.compute _ r.2.1 d
    (pack r.1 0 (x,fun k => r.2.2 j k.val))) / (m^2:ℕ)

variable (μ : Law (Line (Word n) κ)) {a : ℕ} (f : Word a → Line (Word n) κ)

noncomputable def decode : ∀ s : List (Fin b), Seeds a s → Tapes (rows μ) s
  | [],_ => ()
  | _::s,t => (f (t (0 : Fin (s.length+1))),decode s (Fin.tail t))

omit [NeZero b] in
theorem decode_law (dist : (uniform _).map f = μ) (s : List (Fin b)) :
    (uniform _).map (decode μ f s) = draw (rows μ) s := by
  induction s with
  | nil => exact Law.same fun g => (uniform (Seeds a ([] : List (Fin b)))).const (g ())
  | cons j s ih =>
    apply Law.same; intro g
    rw [Law.avg_map,← Dynamic.iid_uniform]
    change ((uniform (Word a)).iid (s.length+1)).avg (fun x => g (decode μ f (j::s) x)) = _
    rw [Law.iid,Dynamic.iid_uniform,draw,← ih]
    change _ = ((uniform _).map (decode μ f s)).avg fun t =>
      (μ.map fun l => (l,t)).avg g
    rw [Law.avg_map]
    simp only [Law.avg_bind,Law.avg_map,decode,Fin.cons_zero,Fin.tail_cons]
    have h (u : Line (Word n) κ → ℝ) : μ.avg u = (uniform _).avg (fun x => u (f x)) :=
      by rw [← dist]; rfl
    simp_rw [h]
    exact uniform_comm _ _

noncomputable def decodeGrid (r : Random n b m a) : Color.Random μ b m :=
  (r.1,decode μ f _ r.2.1,fun j k => r.2.2 j k.val)

theorem grid_law (dist : (uniform _).map f = μ) (b m : ℕ) [NeZero b] :
    (uniform (Random n b m a)).map (decodeGrid μ f) = tapes μ b m := by
  apply Law.same; intro g
  rw [Law.avg_map,uniform_prod,tapes,Law.avg_bind]
  apply Law.congr; intro c
  rw [uniform_prod,Law.avg_bind,← decode_law μ f dist,Law.avg_map]
  apply Law.congr; intro t
  rw [Law.avg_map,← pads,Law.avg_map]; rfl

variable {μ} {f : Word p.coins → Line (Word n) κ}

omit [NeZero b] in
theorem address_eq (e : ∀ z, p.site z = (f z).site)
    (s : List (Fin b)) (t : Seeds p.coins s) (j : Index κ s) (x : Rows n b) :
    p.address s t j x = Cartesian.address (rows μ) s (decode μ f s t) j x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih => rw [address,ih,e]; rfl

omit [NeZero b] in
theorem calc_eq (e : ∀ z, p.site z = (f z).site)
    (h : ∀ z d x, (p.eval z d x : ℝ) = (f z).eval (rational d) x)
    (s : List (Fin b)) (t : Seeds p.coins s) (d : Index κ s → ℚ) (x : Rows n b) :
    (p.compute s t d x : ℝ) = Cartesian.eval (rows μ) s (decode μ f s t) (rational d) x := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [compute,cache_eq,h,e]
    apply congrArg (fun u => (f (t (0 : Fin (s.length+1)))).eval u (x i))
    exact funext fun j => ih (Fin.tail t) (fun a => d (Fin.cons j a)) _

theorem grid_eq (e : ∀ z, p.site z = (f z).site)
    (h : ∀ z d x, (p.eval z d x : ℝ) = (f z).eval (rational d) x)
    [NeZero m] (r : Random n b m p.coins) (d : Addresses b κ → ℚ) (x : Word n) :
    (p.grid r d x : ℝ) = calcGrid μ (decodeGrid μ f r) (rational d) x := by
  simp only [grid,calcGrid,uniform,Fintype.card_fin,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]
  exact congrArg (· / ((m^2:ℕ):ℝ)) (Finset.sum_congr rfl fun _ _ =>
    p.calc_eq (μ := μ) e h _ _ _ _)

omit [NeZero b] in
theorem dyadic (m : ℕ) (hb : Dyadic b) :
    Dyadic (Fintype.card (Random n b m p.coins)) := by
  simp only [Random,Paint,Seeds,Rows,Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  have two : Dyadic 2 := ⟨1,rfl⟩
  exact (hb.pow n).mul (((two.pow _).pow _).mul (((two.pow _).pow _).pow _))

end Procedure

variable [NeZero b] [NeZero m] (A : Algorithm n) (p : Procedure n A.κ)

structure Implements (g : Procedure.Random n b m p.coins → Color.Random A.tape b m) : Prop where
  law : (uniform _).map g = tapes A.tape b m
  addr : ∀ t, p.locate t = Color.site A.tape (g t)
  grid : ∀ t d x, (p.grid t d x : ℝ) = calcGrid A.tape (g t) (rational d) x

theorem grid_correct (h : p.Correct A.tape) :
    ∃ g, Implements (b := b) (m := m) A p g := by
  obtain ⟨f,dist,e,q⟩ := h
  refine ⟨Procedure.decodeGrid A.tape f,Procedure.grid_law _ _ dist b m,?_,p.grid_eq e q⟩
  intro t
  funext j
  exact congrArg (Color.read t.1) (p.address_eq (μ := A.tape) e _ _ _ _)

namespace Procedure
variable (u : Procedure n κ)

/-- The predictor for one round, with its grid of scores already computed. -/
structure Stage (n : ℕ) where
  predict : Word n → ℚ

/-- Pass `prev` by value. The recursion in `stage` must stay outside
the function used to populate the new array. -/
@[noinline] def advance (i : ℕ) (t : Random n b m u.coins)
    (v : Addresses b κ → ℚ) (prev : Stage n) : Stage n :=
  let d := cache fun j => (i * prev.predict (u.locate t j) + v j)/(i+1:ℚ)
  ⟨u.grid t d⟩

def stage : ∀ {i}, (Fin i → Random n b m u.coins) →
    (Fin i × Addresses b κ → ℚ) → Stage n
  | 0,_,_ => ⟨fun _ => 0⟩
  | i+1,t,v =>
    u.advance i (t 0) (fun j => v (0,j)) (stage (Fin.tail t) (fun j => v (j.1.succ,j.2)))

def history (t : Fin i → Random n b m u.coins) (v : Fin i × Addresses b κ → ℚ) :=
  (u.stage t v).predict

omit [NeZero m] in
theorem history_zero (t : Fin 0 → Random n b m u.coins) (v : Fin 0 × Addresses b κ → ℚ) :
    u.history t v = fun _ => 0 := rfl

omit [NeZero m] in
theorem history_succ (t : Fin (i+1) → Random n b m u.coins)
    (v : Fin (i+1) × Addresses b κ → ℚ) :
    u.history t v = u.grid (t 0) (cache fun j =>
      (i * u.history (Fin.tail t) (fun l => v (l.1.succ,l.2)) (u.locate (t 0) j) + v (0,j))/(i+1:ℚ)) :=
  by rw [history,stage]; rfl

theorem history_eq {g : Random n b m p.coins → Color.Random A.tape b m}
    (h : Implements A p g) (v : Score (Word n)) (a : Fin i → Random n b m p.coins)
    (y : Fin i × Addresses b A.κ → ℚ)
    (hy : ∀ j, (y j : ℝ) = v.val (p.locate (a j.1) j.2)) (x : Word n) :
    (p.history a y x : ℝ) = (Batch.state A v (g ∘ a)).val x := by
  induction i generalizing x with
  | zero => simp [history_zero,Batch.state,Quadratic.zero]
  | succ i ih =>
    rw [history_succ,cache_eq,h.grid,Batch.state,← A.evaluates]
    apply congrArg (fun d => Color.calcGrid A.tape (g (a 0)) d x)
    funext j
    have e := ih (Fin.tail a) (fun k => y (k.1.succ,k.2)) (fun k => hy (k.1.succ,k.2))
    simp only [rational,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,
      e,hy,h.addr]
    rfl

end Procedure
end DNF.Run

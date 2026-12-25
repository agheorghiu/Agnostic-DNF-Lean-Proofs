import DNF.RunBudgets

/-! Instrumentation for the rational evaluator. The unit is a visit
in the array schedule of `Traversal`. A candidate evaluation and a site
calculation are primitives with the weights `candidate` and `location`.
The counter follows branches and uses the sizes of the caches actually
created. The bound holds for arbitrary data, including failed searches. -/
namespace DNF.Run
open Restriction Update Update.Search
variable {S P I A : Type} {n κ k N T a v l c : ℕ}

structure Measured (A : Type) where
  value : A
  visits : ℕ

namespace Measured
variable [Numbered I] [Fintype I]

def gather (f : I → Measured A) : Measured (I → A) :=
  let u := cache f
  ⟨fun i => (u i).value, ∑ i, (u i).visits⟩

@[simp] theorem values (f : I → Measured A) :
    (gather f).value = fun i => (f i).value := by simp [gather]

theorem visits_le {f : I → Measured A} (h : ∀ i, (f i).visits ≤ c) :
    (gather f).visits ≤ Fintype.card I*c := by
  simp only [gather,cache_eq]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

end Measured

structure LineMeter (p : Procedure n κ) (cost : ℕ) where
  run : Word p.coins → (Fin κ → ℚ) → Word n → Measured ℚ
  correct : ∀ z y x, (run z y x).value = p.eval z y x
  limit : ∀ z y x, (run z y x).visits ≤ cost

namespace Finder
variable (f : Finder n S P I) [Numbered I] [Nonempty I] [Numbered P]

/-- `v` and `l` are the charges per candidate and per site. -/
def measured (v l : ℕ) (γ : ℚ) (x : Word n) :
    ∀ {T}, Roll S n N T → (Slot P N T → ℚ) → (Option (Slot P N T) → ℚ) → Measured ℚ
  | 0,_,_,w => ⟨w none,0⟩
  | T+1,t,d,w =>
    let y := cache fun j => (d (0,j) - w (some (0,j)))/2
    let test := f.value (t 0).1 (y ∘ Sum.inl)
    let e := cache fun i =>
      (∑ j, y (.inr j) * test i ((t 0).2 j) (w (some (0,.inr j)))) / (N:ℚ)
    let i := minimum (fun i => -|e i|)
    let spent := Numbered.size (Pos P N) + Numbered.size I * (N*(v+1)+1)
    if |e i| < 3*γ/4 then ⟨w none,spent⟩ else
      let u := cache fun j : Option (Slot P N T) =>
        let p := w (j.map rest)
        bound (p + γ * sign (e i) * test i (f.atSite (Fin.tail t) x j) p)
      let r := measured v l γ x (Fin.tail t) (d ∘ rest) u
      ⟨r.value,spent + Numbered.size (Option (Slot P N T)) * (v+l+1) + r.visits⟩

theorem measured_eq (v l : ℕ) (γ : ℚ) (x : Word n) (t : Roll S n N T)
    (d : Slot P N T → ℚ) (w : Option (Slot P N T) → ℚ) :
    (f.measured v l γ x t d w).value = f.loop γ x t d w := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [measured,loop]
    split
    · rfl
    · exact ih _ _ _

variable [Fintype P]

theorem measured_le (v l : ℕ) (γ : ℚ) (x : Word n) (t : Roll S n N T)
    (d : Slot P N T → ℚ) (w : Option (Slot P N T) → ℚ) (h : Search.width P N T ≤ a) :
    (f.measured v l γ x t d w).visits ≤
      T*(a+Numbered.size I*(N*(v+1)+1)+(a+1)*(v+l+1)) := by
  induction T with
  | zero => simp [measured]
  | succ T ih =>
    have small : Search.width P N T ≤ a := by
      rw [Search.width_eq,Nat.succ_mul] at h
      rw [Search.width_eq]; omega
    have s : Numbered.size (Pos P N) ≤ a := by
      rw [Numbered.count,Fintype.card_sum,Fintype.card_fin]
      rw [Search.width_eq,Nat.succ_mul] at h
      omega
    have u : Numbered.size (Option (Slot P N T)) ≤ a+1 := by
      rw [Numbered.count,Fintype.card_option]
      exact Nat.succ_le_succ small
    rw [measured,Nat.succ_mul,add_comm (T*_)]
    split
    · exact (Nat.add_le_add_right s _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right s _)
        (Nat.mul_le_mul_right _ u)) (ih _ _ _ small)

variable [Numbered S] [Nonempty S]

def meter (γ η : ℚ) (p : Schedule.LinePlan) (k : ℕ)
    (ha : p.length = (f.build γ η).width) (hi : p.candidates = Numbered.size I)
    (ht : p.stages = Schedule.rounds γ)
    (hs : p.sample = Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)) :
    LineMeter (f.build γ η).run (Traversal.line n k p) :=
  let N := Schedule.checks γ (Schedule.slack γ η) (Numbered.size I)
  let T := Schedule.rounds γ
  let e := Numbered.fin (Slot P N T)
  let v := Traversal.candidate n k p.length
  let l := Traversal.location n p.length
  ⟨fun z y x => f.measured v l γ x (sampleBits (Roll S n N T) z) (y ∘ e) (fun _ => 0),
    fun _ _ _ => f.measured_eq ..,by
      intro z y x
      dsimp only [Traversal.line]
      rw [hi,ht,hs]
      exact f.measured_le v l _ _ _ _ _ ha.ge⟩

end Finder

def Engine.meter (n : ℕ) (e : Engine) :
    LineMeter (e.lines n).run (Traversal.line n e.slots (e.plan n)) := by
  have len := e.length n
  cases e with
  | tests k l =>
    let f := descriptions (Run.plan n (Local.batch k l) (Schedule.cut l)) (Local.colors k) k
      (Local.batch k l) (Schedule.tries k l) (Local.denom l)
    refine f.meter (Schedule.step l) (Schedule.tol l) (Schedule.localLine n k l) k len ?_ rfl ?_
    · simp only [Numbered.count,Schedule.local_candidates,plan_eq,Schedule.cut_eq,
        Schedule.tries_eq]; rfl
    · change Schedule.checks _ _ (Schedule.localLine n k l).candidates = _
      simp only [Numbered.count,Schedule.local_candidates,plan_eq,Schedule.cut_eq,
        Schedule.tries_eq]; rfl
  | parities t l =>
    let η := Schedule.tol l
    let γ := η/2
    let f := Run.parities (Run.plan n t γ) (Schedule.searches γ (Schedule.slack γ η))
    refine f.meter γ η (Schedule.parityLine n t l) 0 len ?_ rfl ?_
    · simp only [Numbered.count,Parity.Candidates,Fintype.card_option,Fintype.card_prod,
        Fintype.card_fin,Word,Fintype.card_fun,Fintype.card_bool]; rfl
    · simp only [Numbered.count,Parity.Candidates,Fintype.card_option,Fintype.card_prod,
        Fintype.card_fin,Word,Fintype.card_fun,Fintype.card_bool]; rfl

end DNF.Run

import DNF.RunGrid

/-! Nonadaptive execution with ordinary bit strings. A single call to
`prepare` specifies the whole batch, including validation. The second
component turns an answer string into a deterministic Boolean predictor. -/
namespace DNF.Run
open Restriction Oracle
variable {I C S U V Y : Type} {n J K N : ℕ}

structure Learner (n : ℕ) where
  coins : ℕ
  queries : ℕ
  prepare : Word coins → (Fin queries → Word n) × (Word queries → Word n → Bool)

noncomputable def hypothesis (f : Word n → Bool) : Hyp (Word n) :=
  ⟨signOf ∘ f,fun x => by cases h : f x <;> simp [signOf,h]⟩

noncomputable def Learner.train (D : Learner n) (y : Score (Word n)) :=
  (uniform _).bind fun z =>
    (oracle y (D.prepare z).1).map (hypothesis ∘ (D.prepare z).2)

def Learner.Correct (D : Learner n) (q : ℕ) (lab : Y → Score (Word n))
    (μ : Y → Law (Hyp (Word n))) :=
  D.queries = q ∧
    (∀ i f, (uniform _).avg (fun z => f ((D.prepare z).1 i)) = (uniform _).avg f) ∧
    ∀ y, D.train (lab y) = μ y

def classify (x : ℚ) := decide (0 ≤ x)

@[simp] theorem classify_eq (x : ℚ) : signOf (classify x) = sgn x := by
  by_cases h : 0 ≤ x <;> simp [classify,sgn,signOf,h]

section Selection
variable [Numbered C] [Nonempty C]

def select (v : C → Word n → Bool) (t : Fin N → Word n × Bool) :=
  v (minimum fun i =>
    (∑ j, (1 - label (t j).2 * label (v i (t j).1))/2) / (N:ℚ))

theorem select_eq [Fintype C] {v : C → Word n → Bool} {c : C → Hyp (Word n)}
    (h : ∀ i x, signOf (v i x) = (c i).val x) (t : Fin N → Word n × Bool) :
    hypothesis (select v t) = DNF.select c t := by
  have e : rational (fun i =>
      (∑ j, (1 - label (t j).2 * label (v i (t j).1))/2) / (N:ℚ)) =
      fun i => Law.sampleAvg (loss (c i)) t := by
    funext i
    simp [rational,Law.sampleAvg,loss,h]
  rw [select,minimum_eq,e]
  exact Subtype.ext (funext (h _))
end Selection

section Samples
variable [Numbered I]

/-- Reuse one column of answers for all occurrences of the same address. -/
def representative (a : I → Word n) (j : I) :=
  scan (fun i => if a i = a j then 0 else 1) (Numbered.enumerate I) j

@[macro_inline] def table (a : I → Word n) (r : Fin K → I → Bool) :=
  cache fun j =>
    let k := representative a j
    (∑ i, label (r i k)) / (K:ℚ)

variable [Fintype I] (a : U → I → Word n) (t : U)

theorem representative_eq (j : I) (h : a t j ∈ points a t) :
    representative (a t) j = index a t ⟨a t j,h⟩ := by
  letI : Nonempty I := ⟨j⟩
  let e (i : I) : ℚ := if a t i = a t j then 0 else 1
  have same : (fun i => event (a t i ≠ a t j)) = rational e := by
    funext i
    by_cases k : a t i = a t j <;> simp [rational,e,k]
  change _ = best (fun i => event (a t i ≠ a t j))
  rw [same]
  symm
  apply (best_iff _ _).mpr
  intro i
  simpa only [rational,Rat.cast_le,Rat.cast_inj] using
    least e (Numbered.enumerate I) j i (.inr (Numbered.mem i))

theorem table_eq (r : Fin K → Hyp I) (j : I) (h : a t j ∈ points a t) :
    (table (a t) (fun k i => decide ((r k).val i = 1)) j : ℝ) =
      (∑ k, (dedup a t r k).val ⟨a t j,h⟩) / (K:ℝ) := by
  have bits (k : Fin K) (i : I) : signOf (decide ((r k).val i = 1)) = (r k).val i := by
    rcases (r k).property i with e|e <;> norm_num [e,signOf]
  simp only [table,cache_eq,representative_eq a t j h,Rat.cast_div,Rat.cast_sum,
    label_eq,bits,Rat.cast_natCast]
  rfl
end Samples

abbrev Seed (S : Type) (n J N : ℕ) := (Fin J → S) × (Fin N → Word n)

def addresses (a : S → I → Word n) (v : Seed S n J N) : Positions I J K N → Word n :=
  Sum.elim (fun i => a (v.1 i.1) i.2.2) v.2

abbrev Classifiers (S I C : Type) (n J : ℕ) :=
  (Fin J → S) → (Fin J → I → ℚ) → C → Word n → Bool

variable [Numbered S] [Nonempty S] [Numbered I] [Numbered C] [Nonempty C]

def answer (a : S → I → Word n) (c : Classifiers S I C n J)
    (v : Seed S n J N) (r : Positions I J K N → Bool) :=
  let data := cache fun j => table (a (v.1 j)) (fun k i => r (.inl (j,k,i)))
  select (cache (c v.1 data)) (fun j => (v.2 j,r (.inr j)))

def assemble (J K N : ℕ) (a : S → I → Word n) (c : Classifiers S I C n J) : Learner n :=
  let e := Numbered.code (I := Positions I J K N)
  ⟨bits (Seed S n J N),Numbered.size (Positions I J K N),fun z =>
    let v := sampleBits (Seed S n J N) z
    (cache (addresses a v ∘ e.symm),fun r => answer a c v (r ∘ e))⟩

variable [Fintype S] [Fintype I] [Fintype C]

omit [Numbered S] [Numbered I] [Numbered C] [Nonempty C] [Fintype I] [Fintype C] in
theorem seed_law {μ : Law U} {g : S → U} (h : (uniform _).map g = μ) (n J N : ℕ) :
    (uniform (Seed S n J N)).map (fun v => (g ∘ v.1,v.2)) =
      (μ.iid J).bind fun t => ((uniform (Word n)).iid N).map (Prod.mk t) := by
  apply Law.same; intro f
  rw [Law.avg_map,uniform_prod,← array_map h,Dynamic.iid_uniform]
  rfl

omit [Numbered S] [Numbered I] [Numbered C] [Nonempty S] [Nonempty C] [Fintype I] [Fintype C] in
theorem seed_power (h : Dyadic (Fintype.card S)) (n J N : ℕ) :
    Dyadic (Fintype.card (Seed S n J N)) := by
  simp only [Seed,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact (h.pow _).mul (((show Dyadic 2 from ⟨1,rfl⟩).pow _).pow _)

theorem assemble_eq (J K N : ℕ) (a : S → I → Word n) (c : Classifiers S I C n J)
    (μ : Law U) (g : S → U) (addr : U → I → Word n)
    (fit : ∀ t, Replies addr K t → V) (out : (Fin J → V) → C → Hyp (Word n))
    (power : Dyadic (Fintype.card S)) (dist : (uniform _).map g = μ)
    (uniformity : ∀ i f, μ.avg (fun t => f (addr t i)) = (uniform _).avg f)
    (ha : ∀ t, a t = addr (g t))
    (hc : ∀ (t : Fin J → S) (r : Fin J → Fin K → Hyp I) i x,
      signOf (c t (fun j => table (a (t j)) (fun k l => decide ((r j k).val l = 1))) i x) =
        (out (fun j => fit (g (t j)) (dedup addr (g (t j)) (r j))) i).val x)
    (lab : Y → Score (Word n)) :
    (assemble J K N a c).Correct (J*(Fintype.card I*K)+N) lab (fun y =>
      (μ.iid J).bind fun t => ((uniform (Word n)).iid N).bind fun u =>
        (Law.sequence (fun x => ((labels (view (points addr x) (lab y))).iid K).map (fit x)) t).bind
          fun v => (Law.sequence (Arithmetic.Plan.labelAt (lab y)) u).map (DNF.select (out v))) := by
  let e := (Numbered.code (I := Positions I J K N)).symm
  let s := sampleBits (Seed S n J N)
  let f (z) := (g ∘ (s z).1,(s z).2)
  have law : (uniform _).map f =
      (μ.iid J).bind fun t => ((uniform (Word n)).iid N).map (Prod.mk t) := by
    rw [← seed_law dist,← sampleBits_eq _ (seed_power power n J N)]; rfl
  let D := assemble J K N a c
  have loc (z) : (D.prepare z).1 = site addr (f z).1 (f z).2 ∘ e := by
    simp only [D,assemble,cache_eq,addresses,ha]; rfl
  unfold D at loc
  refine ⟨(Numbered.count _).trans Oracle.count,?_,?_⟩
  · intro i w
    simp_rw [loc]
    change ((uniform _).map f).avg (fun v => w (site addr v.1 v.2 (e i))) = _
    rw [law]
    rcases e i with ⟨j,k,l⟩|j
    · simp only [site,Sum.elim_inl,Law.avg_bind,Law.avg_map,Law.const]
      exact (μ.iid_coord j _).trans (uniformity l w)
    · simp only [site,Sum.elim_inr,Law.avg_bind,Law.avg_map,Law.const]
      exact Law.iid_coord _ _ _
  intro y
  let after := fun v : Seed U n J N =>
    (observe addr (lab y) K v.1 v.2).map
      (process addr fit (fun u => DNF.select (out u)) v.1 v.2)
  refine Eq.trans (b := ((uniform _).map f).bind after) ?_ ?_
  · apply Law.same; intro w
    rw [Learner.train,Law.avg_bind,Law.avg_bind,Law.avg_map]
    apply Law.congr; intro z
    rw [loc,← transcript addr (f z).1 (f z).2 (lab y) e]
    simp only [after,Law.avg_map]
    apply Law.congr; intro r
    apply congrArg w
    have inv : (answersAt r ∘ e) ∘ e.symm = answersAt r := by funext i; simp
    change hypothesis (answer a c (s z) ((answersAt r ∘ e) ∘ e.symm)) = _
    rw [inv,answer,cache_eq,cache_eq]
    exact select_eq (hc _ _) _
  · rw [law]
    simp only [after,independent]
    rfl

end DNF.Run

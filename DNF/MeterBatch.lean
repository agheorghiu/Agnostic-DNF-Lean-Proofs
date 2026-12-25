import DNF.MeterLine

/-! Instrumented nonadaptive training. The first phase consumes coins
and returns addresses. The second consumes the answer vector and scores
all candidates on the same held-out sample. The last phase runs just
the selected predictor. Correctness and costs are pointwise. -/
namespace DNF.Run
open Restriction Oracle Measured
variable {S I C : Type} {n J K N d f init cost : ℕ}

abbrev Prediction (n : ℕ) := Word n → Measured Bool

structure Meter (D : Learner n) (cost : ℕ) where
  prepare : Word D.coins →
    Measured ((Fin D.queries → Word n) × (Word D.queries → Measured (Prediction n)))
  sites : ∀ z, (prepare z).value.1 = (D.prepare z).1
  correct : ∀ z r x, (((prepare z).value.2 r).value x).value = (D.prepare z).2 r x
  limit : ∀ z r x, (prepare z).visits + ((prepare z).value.2 r).visits +
    (((prepare z).value.2 r).value x).visits ≤ cost

namespace Meter

section Validation
variable [Numbered C] [Fintype C] [Nonempty C]

def scores (v : C → Prediction n) (t : Fin N → Word n × Bool) :=
  gather fun i =>
    let w := gather fun j => v i (t j).1
    (⟨(∑ j, (1-label (t j).2*label (w.value j))/2)/(N:ℚ),w.visits+N+1⟩ : Measured ℚ)

def choose (v : C → Prediction n) (t : Fin N → Word n × Bool) : Measured (Prediction n) :=
  let w := scores v t
  ⟨v (minimum w.value),w.visits⟩

theorem choose_eq (v : C → Prediction n) (t : Fin N → Word n × Bool) (x : Word n) :
    ((choose v t).value x).value =
      select (fun i y => (v i y).value) t x := by
  simp only [choose,scores,values,select]

theorem choose_le {v : C → Prediction n} (h : ∀ i x, (v i x).visits ≤ f)
    (t : Fin N → Word n × Bool) (x : Word n) :
    (choose v t).visits + ((choose v t).value x).visits ≤
      (Fintype.card C*(N+1)+1)*(f+1) := by
  have w : (scores v t).visits ≤ Fintype.card C*(N*f+N+1) := by
    apply visits_le
    intro i
    apply Nat.succ_le_succ
    apply Nat.add_le_add_right
    simpa only [Fintype.card_fin] using
      (visits_le (f := fun j => v i (t j).1) fun _ => h _ _)
  refine (Nat.add_le_add w (h _ x)).trans ?_
  nlinarith [Nat.zero_le (Fintype.card C*f)]

end Validation

section Labels
variable [Numbered I] [Fintype I]

/-- One visit per entry in the representative scan and one per
response in the retained column. -/
def data (d : ℕ) (a : S → I → Word n) (v : Seed S n J N)
    (r : Positions I J K N → Bool) :=
  gather fun j => gather fun i =>
    let k := representative (a (v.1 j)) i
    let y := (∑ l : Fin K, label (r (.inl (j,l,k))))/(K:ℚ)
    (⟨y,Numbered.size I*(d+d+n+1)+K⟩ : Measured ℚ)

theorem data_eq (d : ℕ) (a : S → I → Word n) (v : Seed S n J N)
    (r : Positions I J K N → Bool) :
    (data d a v r).value = fun j => table (a (v.1 j)) (fun k i => r (.inl (j,k,i))) := by
  simp only [data,values,table,cache_eq]

theorem data_le (d : ℕ) (a : S → I → Word n) (v : Seed S n J N)
    (r : Positions I J K N → Bool) :
    (data d a v r).visits ≤ J*(Fintype.card I*(Fintype.card I*(d+d+n+1)+K)) := by
  refine le_trans (visits_le fun _ => visits_le fun _ => le_refl _) ?_
  rw [Fintype.card_fin,Numbered.count]
  exact le_rfl

end Labels

section Assembly
variable [Numbered I] [Fintype I] [Numbered C] [Fintype C] [Nonempty C]
  (a : S → I → Word n)
  (v : (Fin J → S) → (Fin J → I → ℚ) → C → Prediction n)

def train (d : ℕ) (t : Seed S n J N) (r : Positions I J K N → Bool) :
    Measured (Prediction n) :=
  let y := data d a t r
  let w := choose (cache (v t.1 y.value)) (fun j => (t.2 j,r (.inr j)))
  ⟨w.value,y.visits+w.visits⟩

theorem train_eq {out : Classifiers S I C n J}
    (h : ∀ t y i x, (v t y i x).value = out t y i x)
    (d : ℕ) (t : Seed S n J N) (r : Positions I J K N → Bool) (x : Word n) :
    ((train a v d t r).value x).value = answer a out t r x := by
  simp only [train,answer,choose_eq,data_eq,cache_eq,h]

theorem train_le (h : ∀ t y i x, (v t y i x).visits ≤ f)
    (d : ℕ) (t : Seed S n J N) (r : Positions I J K N → Bool) (x : Word n) :
    let q := J*(Fintype.card I*K)+N
    q*(n+d)+(train a v d t r).visits+((train a v d t r).value x).visits ≤
      Traversal.batch n q J (Fintype.card I) N (Fintype.card C) d f := by
  have l := data_le d a t r
  have z := choose_le (h t.1 (data d a t r).value) (fun j => (t.2 j,r (.inr j))) x
  simp only [train,cache_eq,Traversal.batch]
  rw [add_assoc,add_assoc]
  refine (Nat.add_le_add_left (Nat.add_le_add l z) _).trans ?_
  rw [mul_add _ (n+d) 1,mul_one,mul_add (Fintype.card I) _ K,mul_add J]
  omega

variable [Numbered S] [Nonempty S]

def assemble (K N init d f : ℕ) (out : Classifiers S I C n J)
    (h : ∀ t y i x, (v t y i x).value = out t y i x)
    (l : ∀ t y i x, (v t y i x).visits ≤ f) :
    Meter (Run.assemble J K N a out) (init + Traversal.batch n (J*(Fintype.card I*K)+N)
      J (Fintype.card I) N (Fintype.card C) d f) :=
  let e := Numbered.code (I := Positions I J K N)
  let q := Numbered.size (Positions I J K N)
  let s := sampleBits (Seed S n J N)
  ⟨fun z => ⟨(cache (addresses a (s z) ∘ e.symm), fun r => train a v d (s z) (r ∘ e)),
      init+q*(n+d)⟩,
    fun _ => rfl,fun _ _ _ => train_eq a v h ..,by
      intro z r x
      dsimp only
      have eq : q = J*(Fintype.card I*K)+N := (Numbered.count _).trans Oracle.count
      rw [add_assoc init,add_assoc init,eq]
      exact Nat.add_le_add_left (train_le a v l d _ _ _) _⟩
end Assembly
end Meter
end DNF.Run

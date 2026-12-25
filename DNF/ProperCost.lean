import DNF.Proper
import DNF.Protocol

/-! Cost of proper parity learning. The circuit uses a fixed array of
bucket indices, even when the answers contain duplicate supports. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Restriction Bucket
variable {X : Type} {S : Set (X → ℝ)} {n r J N a R : ℕ} [Fact (4 ≤ R)]

theorem short_test {s : X → Word n} (h : Bits S R a s) (hn : n ≤ R) (r : ℕ) :
    Small S R (a+3) (fun x => event ((support (s x)).card ≤ r)) := by
  have size : Small S R (a+2) (fun x => ((support (s x)).card:ℝ)) := by
    apply (Small.sum (by simpa using hn) h).rewire
    intro x
    refine Eq.trans ?_ (sum_boole (α := ℝ) (fun i => s x i = true) univ)
    apply sum_congr rfl
    intro i _; unfold event; split_ifs <;> rfl
  refine (size.two .le (.lit (min r n : ℕ) (natural ((min_le_right _ _).trans hn)))).up
    (by omega) |>.rewire ?_
  intro x
  have e : (support (s x)).card ≤ n := by simpa using card_le_univ (support (s x))
  simp [le_min_iff,e]

theorem same_word {s t : X → Word n} (h : Bits S R a s) (k : Bits S R a t) (hn : n ≤ R) :
    Small S R (a+3) (fun x => event (s x = t x)) := by
  simp only [funext_iff]
  apply Small.all (by simpa using hn)
  intro i
  refine ((h i).two .eq (k i)).up (by omega) |>.rewire ?_
  intro x; cases s x i <;> cases t x i <;> norm_num

theorem bucket_entry (P : Bucket.Plan n) (u : Bucket.Tape P)
    (hd : P.d ≤ R) (hl : 2^P.l ≤ R) (hn : n ≤ R) (L : ℕ)
    {y : X → Bucket.Position P → ℝ} (h : ∀ j, Small S R 0 (fun x => y x j))
    (z : Word P.l) :
    let s := fun x => Bucket.attempt P.addr u.1 (fun i t => y x (i,t)) z
    Bits S R 10 s ∧ Small S R 13 (fun x => event ((support (s x)).card ≤ L)) := by
  have e := decode_cost P.addr u.1 hd hl (v := fun x i t => y x (i,t)) (fun _ _ => h _) z
  exact ⟨e,short_test e hn _⟩

end DNF.Arithmetic

namespace DNF.Parity
open Restriction Arithmetic Bucket
variable {X : Type} {S : Set (X → ℝ)} {n r m J N R : ℕ} {ε δ : ℝ}

abbrev Response (m : ℕ) (a : Tapes n r ε) := Fin (m^2) → Hyp (touched a)
def observe [NeZero m] (a : Tapes n r ε) (v : Response m a) : Round n r ε :=
  (Oracle.fill (touched a) ⟨fun x => (uniform (Fin (m^2))).avg (fun j => (v j).val x),
    fun x => ((uniform (Fin (m^2))).abs_avg _).trans (Law.le _ fun j => (v j).property.bounded x)⟩,a)

def readTape (y : Score (Word n)) (m : ℕ) [NeZero m] (a : Tapes n r ε) :=
  ((labels (Oracle.view (touched a) y)).iid (m^2)).map (observe (m := m) a)

theorem nonadaptive (signed : Bool) (y : Score (Word n)) (r : ℕ) (ε : ℝ)
    (m J N : ℕ) [NeZero m] :
    train signed y r ε m J N =
      ((uniform (Tapes n r ε)).iid J).bind fun t =>
        ((uniform (Word n)).iid N).bind fun u =>
          (Law.sequence (readTape y m) t).bind fun v =>
            (Law.sequence (Arithmetic.Plan.labelAt y) u).map (select (choice signed v)) := by
  have e : sample y r ε m = (uniform _).bind (readTape y m) := rfl
  apply Law.same; intro f
  rw [train_batch,e,Law.separate (Law.finite_comm _),Oracle.validation_first]
  simp only [Law.avg_bind,Law.avg_map]
  apply Law.congr; intro t
  exact (Law.finite_comm ((uniform (Word n)).iid N) _ (fun u v =>
    (Law.sequence (Arithmetic.Plan.labelAt y) u).avg (fun z => f (select (choice signed v) z)))).symm

theorem uniform_site (i : Fin J)
    (j : Fin (repetitions (ε/4) (1/8)) × Position (plan n r (ε/4))) (f : Word n → ℝ) :
    ((uniform (Tapes n r ε)).iid J).avg (fun t => f (sites _ (t i) j)) = (uniform _).avg f :=
  ((uniform _).iid_coord i _).trans (sites_uniform _ j f)

structure Room (n r J N m R : ℕ) (ε : ℝ) : Prop where
  base : 4 ≤ R
  dimension : n ≤ R
  address : Bucket.bits n ≤ R
  transform : 2^(plan n r (ε/4)).l ≤ R
  empirical : m^2 ≤ R
  slots : Fintype.card (Slot n r J ε) ≤ R
  edges : Fintype.card (Edge n r J ε) ≤ R
  choices : Fintype.card (Choices n r J ε) ≤ R
  checks : N ≤ R

theorem entry_cost [NeZero m] (h : Room n r J N m R ε)
    (t : Fin J → Tapes n r ε) (v : X → ∀ i, Response m (t i))
    (hv : ∀ i j k, Small S R 0 (fun x => (v x i j).val k)) (i : Option (Slot n r J ε)) :
    Bits S R 46 (fun x => entry (fun j => observe (t j) (v x j)) i) := by
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  let w (x : X) := fun j => observe (t j) (v x j)
  let P := plan n r (ε/4)
  have inputs (a : Fin J) (j) :
      Small S R 3 (fun x => (w x a).1.val (sites P (t a) j)) := by
    have hj : sites P (t a) j ∈ touched (t a) := mem_image_of_mem _ (mem_univ j)
    simp only [w,observe,Oracle.fill,dif_pos hj,uniform]
    exact (Small.sum (by simpa using h.empirical) fun l => hv a l ⟨_,hj⟩).two .div
      (.lit (Fintype.card (Fin (m^2))) (natural (by simpa using h.empirical)))
  have s (j : Slot n r J ε) : Bits S R 13 (fun x => raw (w x) j) :=
    decode_cost P.addr (t j.1 j.2.1).1 h.address h.transform
      (v := fun x i z => (w x j.1).1.val (sites P (t j.1) (j.2.1,i,z)))
      (fun i z => inputs j.1 (j.2.1,i,z)) j.2.2
  have ne (e : Edge n r J ε) : Bits S R 13 (fun x => neighbor (w x) e) := by
    intro a
    rcases e with _|⟨j,k⟩
    · exact (fixed (R := R) (Walsh.cube n).dc a).up (by decide)
    · by_cases he : a = k
      · refine ((Small.lit (R := R) 1 Fits.one).up (show 0 ≤ 13 by decide)).rewire ?_
        intro x; subst a; simp [neighbor]
      · simpa only [neighbor,Function.update_of_ne he] using s j a
  have cost (e) : Small S R 23 (fun x => skip (w x) e) :=
    ((short_test (ne e) h.dimension r).both
      (Small.any h.slots (fun j => same_word (s j) (ne e) h.dimension)).compl).compl
  let u (x : X) := i.elim (fallback (w x)) (raw (w x))
  have sh : Bits S R 33 u := by
    intro a
    cases i with
    | none =>
      exact Small.select h.edges (idx := fun x => best (skip (w x)))
        (u := fun x j => event (neighbor (w x) j a = true)) (Small.choose h.edges cost)
        (fun j => ne j a)
    | some j => exact (s j a).up (by decide)
  intro a
  refine ((short_test sh h.dimension r).mux (sh a) (fixed (Walsh.cube n).dc a)).up
    (by decide) |>.rewire ?_
  intro x
  change _ = event (clean r (u x) a = true)
  unfold clean
  split <;> rfl

theorem circuit [NeZero m] (h : Room n r J N m R ε) (signed : Bool)
    (t : Fin J → Tapes n r ε) (u : Fin N → Word n)
    (v : X → ∀ i, Response m (t i)) (b : X → Fin N → Bool) (z : X → Word n)
    (hv : ∀ i j k, Small S R 0 (fun x => (v x i j).val k))
    (hb : ∀ j, Small S R 0 (fun x => signOf (b x j))) (hz : Bits S R 0 z) :
    Small S R 70 (fun x => (select (choice signed (fun j => observe (t j) (v x j)))
      (fun j => (u j,b x j))).val (z x)) := by
  letI : Fact (4 ≤ R) := ⟨h.base⟩
  let cs (x : X) := choice signed (fun j => observe (t j) (v x j))
  let err (x : X) (i) := Law.sampleAvg (loss (cs x i)) (fun j => (u j,b x j))
  have c (i : Choices n r J ε) (p : X → Word n) (hp : Bits S R 0 p) :
      Small S R 54 (fun x => (cs x i).val (p x)) := by
    have q := Arithmetic.parity (entry_cost h t v hv i.1) hp h.dimension
    simp only [cs,choice,parity]
    split
    · exact q.one .neg
    · exact q.up (by decide)
  have val (i) : Small S R 60 (fun x => err x i) := by
    have l (j) := ((Small.lit 1 Fits.one).two .sub ((hb j).two .mul (c i _ (fixed (u j))))).two .div
      (.lit 2 two)
    exact (Small.sum (by simpa using h.checks) l).two .div (.lit N (natural h.checks))
  exact Small.select h.choices (idx := fun x => best (err x)) (u := fun x i => (cs x i).val (z x))
    (Small.choose h.choices val) (fun i => c i _ hz)

open Cost

/-- Raising this bound to a constant power is polynomial in the dimension,
support size, inverse accuracy and number of confidence bits. -/
def base (n r : ℕ) (ε δ : ℝ) :=
  2^(60*(lg r + Params.bits (1/ε) + dim n + conf δ + 10))

theorem budget (n r : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    Room n r (Threshold.trials δ) (tests n r ε δ) (repeats ε) (base n r ε δ) ε := by
  let u := lg r + Params.bits (1/ε) + dim n + conf δ + 10
  let J := Threshold.trials δ
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  have x : 1/ε ≤ (2:ℝ)^Params.bits (1/ε) := Params.bits_le.mp le_rfl
  have a : 32/ε ≤ (2:ℝ)^u := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 5+Params.bits (1/ε) ≤ u by unfold u; omega))
    rw [pow_add,← mul_one_div]; linarith
  have p : 1/(ε/4) ≤ (2:ℝ)^u := by
    rw [one_div_div]; exact (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) he.le).trans a
  have v : repeats ε ≤ 2^u := pow2 (Params.bits_le.mpr a)
  have j : J ≤ 2^u := grow (validation_trials (by norm_num : (0:ℝ)<3/4)
    (by norm_num : 1/(3/4:ℝ) ≤ 2^1) hd) (by unfold u; omega)
  have c := (bucket n (lg_bound r) (by positivity) p (by norm_num : 1/(1/8:ℝ) ≤ 2^3)).2
  have s : Fintype.card (Slot n r J ε) ≤ 2^(12*u) := by
    simp only [Slot,Fintype.card_prod,Fintype.card_fin,Word,Fintype.card_fun,Fintype.card_bool]
    exact grow (times j (c.trans (times Nat.lt_two_pow_self.le (le_refl _)))) (by unfold u; omega)
  have nle : n ≤ 2^dim n := (show n ≤ 2+n by omega).trans
    (grow (top (2+n)) (Nat.le_succ _))
  have t : tests n r ε δ ≤ batchSize n r ε δ := Nat.le_add_left _ _
  refine ⟨grow (by decide : 4 ≤ 2^2) (by omega),grow nle (by omega),
    grow (show Bucket.bits n ≤ 2^dim n from grow Nat.lt_two_pow_self.le (Nat.le_succ _))
      (by omega),grow (pow2 (buckets n (lg_bound r) (by positivity) p)) (by unfold u; omega),
    grow (power v 2) (by unfold u; omega),grow s (by unfold u; omega),?_,?_,
    grow (t.trans (query_bound n r he hd)) (by omega)⟩
  · simp only [Edge,Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin] at s ⊢
    exact grow (more (times s nle)) (by unfold u; omega)
  · simp only [Choices,Slot,Fintype.card_prod,Fintype.card_option,Fintype.card_bool] at s ⊢
    exact grow (times (more s) (by decide : 2 ≤ 2^1)) (by unfold u; omega)

end DNF.Parity

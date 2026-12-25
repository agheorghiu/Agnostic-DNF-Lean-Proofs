import DNF.Arithmetic
import DNF.Local

/-! Circuits for bucket decoding, unions of recovered supports, ordered
wire lookup and a Boolean template table. All search seeds are fixed. -/
noncomputable section
open Finset
namespace DNF.Arithmetic
open Restriction Local Description Bucket
variable {X : Type} {S : Set (X → ℝ)} {n k l q d a b R : ℕ}

def Bits (S : Set (X → ℝ)) (R a : ℕ) (w : X → Word n) :=
  ∀ i, Small S R a (fun x => event (w x i = true))

theorem fixed (w : Word n) : Bits S R 0 (fun _ => w) := fun _ => .lit _ (Fits.indicator _)

theorem rank (J : Names n) (i : Fin J.card) :
    (J.filter (· < J.orderEmbOfFin rfl i)).card = i.val := by
  let e := J.orderEmbOfFin rfl
  have eq : J.filter (· < e i) = (Iio i).image e := by
    ext j
    simp only [mem_filter,mem_image,mem_Iio]
    constructor
    · rintro ⟨hj,hlt⟩
      obtain ⟨t,ht⟩ := (J.orderIsoOfFin rfl).surjective ⟨j,hj⟩
      have h : e t = j := congrArg Subtype.val ht
      exact ⟨t,e.lt_iff_lt.mp (by rw [h]; exact hlt),h⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨J.orderEmbOfFin_mem _ _,e.strictMono ht⟩
  rw [eq,card_image_of_injective _ e.injective,Fin.card_Iio]

theorem label_iff (J : Names n) (i : Fin k) (t : Fin n) :
    Local.labels k J i = some t ↔ t ∈ J ∧ (J.filter (· < t)).card = i.val := by
  unfold Local.labels
  split
  · rename_i hi
    let a : Fin J.card := ⟨i.val,hi⟩
    rw [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨J.orderEmbOfFin_mem _ _,rank J a⟩
    · rintro ⟨ht,v⟩
      obtain ⟨j,hj⟩ := (J.orderIsoOfFin rfl).surjective ⟨t,ht⟩
      have e : J.orderEmbOfFin rfl j = t := congrArg Subtype.val hj
      have z := rank J j
      rw [e,v] at z
      exact (congrArg (J.orderEmbOfFin rfl) (show a = j from Fin.ext z)).trans e
  · rename_i hi
    refine iff_of_false (by simp) ?_
    rintro ⟨ht,h⟩
    have a : J.filter (· < t) ⊆ J.erase t := by
      intro x hx
      exact mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩
    rw [← h] at hi
    exact hi ((card_le_card a).trans_lt (card_erase_lt_of_mem ht))

variable [Fact (4 ≤ R)]

theorem bit_eq {v : X → Bool} (h : Small S R a (fun x => event (v x = true))) (y : Bool) :
    Small S R (a+1) (fun x => event (v x = y)) := by
  cases y
  · exact h.compl.rewire (fun x => by cases v x <;> simp)
  · exact h.up (by omega)

theorem word_eq {v : X → Word n} (h : Bits S R a v) (hn : n ≤ R) (y : Word n) :
    Small S R (a+3) (fun x => event (v x = y)) := by
  simp only [funext_iff]
  exact Small.all (by simpa using hn) (fun i => bit_eq (h i) (y i))

theorem parity {u v : X → Word n} (h : Bits S R a u) (k : Bits S R b v) (hn : n ≤ R) :
    Small S R (max a b+7) (fun x => χ (u x) (v x)) := by
  change Small _ _ _ (fun x => ∏ i, Walsh.bit.χ (u x i) (v x i))
  apply Small.prod (by simpa using hn)
  intro i
  apply ((h i).both (k i) |>.mux (.lit (-1) Fits.one.neg) (.lit 1 Fits.one) |>.up (by omega)).rewire
  intro x; simp [Walsh.bit]

theorem Walsh_read (h : 2^l ≤ R) {v : X → Word l → ℝ} (hv : ∀ z, Small S R a (fun x => v x z))
    (y : Word l) : Small S R (a+4) (fun x => Bucket.read (v x) y) := by
  have p : Fintype.card (Word l) ≤ R := by simpa [Word,Fintype.card_fun] using h
  exact ((Small.sum p fun z => (hv z).two .mul
    (.lit (χ y z) (Fits.sign ((Walsh.cube l).sign y z)))).two .div
    (.lit (Fintype.card (Word l)) (natural p))).up (by omega)

theorem decode_cost (addr : Fin n ↪ Word d) (c : Bins n q) (hd : d ≤ R) (hl : 2^l ≤ R)
    {v : X → Index q d → Word l → ℝ} (hv : ∀ i z, Small S R a (fun x => v x i z))
    (y : Word l) : Bits S R (a+10) (fun x => attempt addr c (v x) y) := by
  let w (x : X) := signs (fun j => Bucket.read (v x j) y)
  have e (j) : Small S R (a+6) (fun x => event (w x j = true)) := by
    simp only [w,signs,decide_eq_true_eq]
    exact (((Walsh_read hl (hv j) y).two .mul (Walsh_read hl (hv none) y)).two .lt
      (.lit 0 Fits.zero)).up (by omega)
  intro i
  simp only [attempt,Bucket.decode,Bool.and_eq_true,decide_eq_true_eq]
  exact ((e _).both (word_eq (v := fun x t => w x (some (c i,some t)))
    (fun _ => e _) hd (addr i))).up (by omega)

theorem decode (addr : Fin n ↪ Word d) (c : Bins n q) (hd : d ≤ R) (hl : 2^l ≤ R)
    {v : X → Index q d → Word l → ℝ} (hv : ∀ i z, Small S R 2 (fun x => v x i z))
    (y : Word l) : Bits S R 12 (fun x => attempt addr c (v x) y) :=
  decode_cost addr c hd hl hv y

theorem ranked {J : X → Names n} (h : ∀ i, Small S R a (fun x => event (i ∈ J x)))
    (hn : n ≤ R) (hk : k ≤ R) (i : Fin k) (t : Fin n) :
    Small S R (a+5) (fun x => event (Local.labels k (J x) i = some t)) := by
  simp only [label_iff]
  have e : Small S R (a+3) (fun x => (((J x).filter (· < t)).card:ℝ)) := by
    refine (Small.sum (I := Fin n) (by simpa using hn) fun j =>
      (h j).both (.lit (event (j < t)) (Fits.indicator _))).up (by omega) |>.rewire ?_
    intro x
    have z : (univ.filter fun j => j ∈ J x ∧ j < t) = (J x).filter (· < t) := by ext; simp
    refine Eq.trans ?_ ((sum_boole (α := ℝ) (fun j => j ∈ J x ∧ j < t) univ).trans (by rw [z]))
    apply sum_congr rfl
    intro j _; unfold event; split_ifs <;> rfl
  exact ((h t).both (e.two .eq (.lit i.val (natural (i.isLt.le.trans hk))))).up
    (by omega) |>.rewire fun _ => by norm_cast

theorem lookup {J : X → Names n} (h : ∀ i, Small S R a (fun x => event (i ∈ J x)))
    (hn : n ≤ R) (hk : k ≤ R) (w : Wire k k) {v : X → Word n} (hv : Bits S R 0 v) :
    Bits S R (a+10) (fun x => applyWire k (J x) w (v x)) := by
  intro i
  simp only [applyWire]
  cases w i with
  | inl y => exact (Small.lit (R := R) (event (y = true)) (Fits.indicator _)).up (Nat.zero_le _)
  | inr j =>
    refine (Small.any (I := Fin n) (by simpa using hn)
      (fun t => (ranked h hn hk j t).both (hv t))).up (by omega) |>.rewire ?_
    intro x; cases e : Local.labels k (J x) j <;> simp [e]

theorem template {v : X → Word k} (h : Bits S R a v) (hk : 2^k ≤ R) (f : Word k → Bool) :
    Small S R (a+6) (fun x => event (f (v x) = true)) := by
  have p : Fintype.card (Word k) ≤ R := by simpa [Word,Fintype.card_fun] using hk
  exact (Small.select p (idx := v) (u := fun _ j => event (f j = true))
    (word_eq h (Nat.lt_two_pow_self.le.trans hk)) (fun _ => .lit _ (Fits.indicator _))).up (by omega)

end DNF.Arithmetic

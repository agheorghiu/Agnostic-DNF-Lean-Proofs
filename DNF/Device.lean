import DNF.RandomTraining

/-! A protocol stored before the coins are drawn. There is one Boolean
netlist per address bit and one joint netlist for the final prediction.
They are independent of the coins, the oracle, and the test point. -/
namespace DNF
open Restriction Boolean
variable {n a q g R : ℕ} {Y : Type}

structure Device (n q a g : ℕ) where
  address : Fin q → Fin n → Netlist (Fin a) g
  predict : Netlist (Fin a ⊕ Fin q ⊕ Fin n) g

def Device.prepare (d : Device n q a g) (z : Word a) : Layout n q g :=
  (fun i j => (d.address i j).eval z, d.predict.specialize (Sum.elim (Sum.inr ∘ z) Sum.inl))

theorem Device.predicts (d : Device n q a g) (z : Word a) (r : Word q) (x : Word n) :
    (deliver (d.prepare z).2 r).eval x = d.predict.eval (Sum.elim z (Sum.elim r x)) := by
  rw [deliver_correct,prepare,Netlist.specialize_eval]
  exact congrArg d.predict.eval (funext fun i => by cases i <;> rfl)

noncomputable section

def Device.Runs (d : Device n q a g) (label : Y → Score (Word n))
    (μ : Y → Law (Hyp (Word n))) :=
  (∀ i f, (uniform _).avg (fun z => f ((d.prepare z).1 i)) = (uniform _).avg f) ∧
  ∀ y, (uniform _).bind (fun z => query (d.prepare z) (label y)) = μ y

namespace Dynamic
open Arithmetic
variable {X I U C : Type} {S : Set (X → ℝ)} {J K N : ℕ}

def gates (n q R : ℕ) := Boolean.size (R^17+(q+n)) (16*R) (R^108)

def Compiles (R q : ℕ) (label : Y → Score (Word n)) (μ : Y → Law (Hyp (Word n))) :=
  ∃ d : Device n q (R^17) (gates n q R), d.Runs label μ

theorem compileBit [Fintype I] (v : X → I → ℝ) (ok : Boolean.binary v)
    (m : Fintype.card I ≤ R^17+(q+n)) {f : X → ℝ} (hf : Sign f)
    (h : Arithmetic.Small (Set.range fun i x => v x i) R 108 f) :
    ∃ p : Netlist I (gates n q R), ∀ x, p.eval (fun i => decide (v x i = 1)) = true ↔ f x = 1 := by
  have d (x i) : Digit (v x i) := by
    rcases ok i with t|t
    · exact .inr (t x)
    · exact (t x).imp_right Or.inl
  have b := Boolean.classifier hf ok m (digit_program v d h)
  apply netlist
  simpa only [inputWires,decide_eq_true_eq,sources] using b

variable [Fact (4 ≤ R)]

theorem addressBit {u : Word (R^17) → Bool}
    (h : Arithmetic.Small (Set.range fun i => fun z : Word (R^17) => inputs z i) R 19
      (fun z => event (u z = true))) (n q : ℕ) :
    ∃ p : Netlist (Fin (R^17)) (gates n q R), ∀ z, p.eval z = u z := by
  have k := ((h.two .mul (.lit 2 Arithmetic.two)).two .sub (.lit 1 Fits.one)).up
    (show 21 ≤ 108 by decide)
  have s : Sign (fun z => event (u z = true)*2-1) := by
    intro z; cases e : u z <;> norm_num [e]
  obtain ⟨p,hp⟩ := compileBit inputs (fun i => .inr fun z => Boolean.input z i)
    (by rw [Fintype.card_fin]; exact Nat.le_add_right _ (q+n)) s k
  refine ⟨p,fun z => Bool.eq_iff_iff.mpr ?_⟩
  have e : (fun i => decide (inputs z i = 1)) = z := by
    funext i; cases h : z i <;> simp [inputs,h]
  have l := hp z
  rw [e] at l
  rw [l]
  cases u z <;> norm_num

variable [Fintype I]

theorem dedupCost [Numbered I] (a : U → I → Word n) (hi : Fintype.card I ≤ R) (hn : n ≤ R)
    {t : X → U} (ht : ∀ i, Bits S R 19 (fun x => a (t x) i))
    (r : X → Fin K → Hyp I) (hr : ∀ j i, Arithmetic.Small S R 0 (fun x => (r x j).val i))
    (i : I) (j : Fin K) :
    Arithmetic.Small S R 33 (fun x => (Oracle.dedup a (t x) (r x) j).val
      ⟨a (t x) i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) := by
  letI : Nonempty I := ⟨i⟩
  let e (x : X) (l : I) := event (a (t x) l ≠ a (t x) i)
  have h (l) : Arithmetic.Small S R 23 (fun x => e x l) :=
    (same_word (ht l) (ht i) hn).compl
  exact Small.select hi (idx := fun x => best (e x)) (u := fun x l => (r x j).val l)
    (Small.choose hi h) (hr j)

theorem validateCost [Fintype C] [Nonempty C] [Numbered C] (hc : Fintype.card C ≤ R) (hn : N ≤ R)
    (l : X → C → Hyp (Word n)) (u : X → Fin N → Word n) (w : X → Fin N → Bool)
    (z : X → Word n) (hcand : ∀ i v, Bits S R 0 v →
      Arithmetic.Small S R 92 (fun x => (l x i).val (v x)))
    (hu : ∀ j, Bits S R 0 (fun x => u x j))
    (hw : ∀ j, Arithmetic.Small S R 0 (fun x => signOf (w x j))) (hz : Bits S R 0 z) :
    Arithmetic.Small S R 108 (fun x => (DNF.select (l x) (fun j => (u x j,w x j))).val (z x)) := by
  let err (x : X) (i : C) := Law.sampleAvg (loss (l x i)) (fun j => (u x j,w x j))
  have cost (i) : Arithmetic.Small S R 98 (fun x => err x i) := by
    have g (j) := ((Small.lit 1 Fits.one).two .sub
      ((hw j).two .mul (hcand i _ (hu j)))).two .div (.lit 2 Arithmetic.two)
    exact (Small.sum (by simpa using hn) g).two .div (.lit N (natural hn))
  exact Small.select hc (idx := fun x => best (err x)) (u := fun x i => (l x i).val (z x))
    (Small.choose hc cost) (fun i => hcand i _ hz)

end Dynamic
end
end DNF

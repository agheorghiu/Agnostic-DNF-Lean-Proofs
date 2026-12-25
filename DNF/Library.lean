import DNF.Recovery

/-! A dictionary is specified by Boolean templates on formal variables.
The names of actual variables are unknown. Partial assignment is applied
*after* evaluating the decoding of the template. -/
noncomputable section
open Finset
namespace DNF.Local
open Restriction Description Bucket
variable {n k t : ℕ} {C J : Type}

abbrev Book (C : Type) (k : ℕ) := C → Word k → Bool
abbrev Wire (k n : ℕ) := Fin k → (Bool ⊕ Fin n)
def input (w : Wire k n) (x : Word n) : Word k := fun i => (w i).elim id x

def Encoded (book : Book C k) (q : Word n → ℝ) :=
  ∃ c w, q = fun x => event (book c (input w x) = true)

theorem domain {book : Book C k} {q : Word n → ℝ} (h : Encoded book q) :
    Bounded q ∧ ∃ T : Names n, T.card ≤ k ∧ Depends q T := by
  obtain ⟨c,w,rfl⟩ := h
  let F := fun i => Sum.elim (fun _ => (∅ : Names n)) (fun j => {j}) (w i)
  have hc (i) : (F i).card ≤ 1 := by unfold F; cases w i <;> simp
  refine ⟨fun _ => (abs_of_nonneg (event_nonneg _)).le.trans (event_le _),
    univ.biUnion F,card_biUnion_le.trans ?_,?_⟩
  · simpa using sum_le_card_nsmul univ (fun i => (F i).card) 1 (fun i _ => hc i)
  · intro x y e
    have eq : input w x = input w y := by
      funext i
      unfold input
      cases h : w i with
      | inl _ => rfl
      | inr j => exact e j (mem_biUnion.mpr ⟨i,mem_univ _,by simp [F,h]⟩)
    simp only [eq]

def labels (k : ℕ) (I : Names n) : Fin k → Option (Fin n) :=
  fun i => if h : i.val < I.card then some (I.orderEmbOfFin rfl ⟨i.val,h⟩) else none

def applyWire (k : ℕ) (I : Names n) (v : Wire k k) (x : Word n) : Word k :=
  fun i => (v i).elim id (fun j => ((labels k I j).map x).getD false)

theorem restrict_wire (I : Names n) (hi : I.card ≤ k) (z : Word n) (w : Wire k n) :
    ∃ v : Wire k k, ∀ x, applyWire k I v x = input w (maskBit I x z) := by
  have point (i : Fin k) : ∃ a : Bool ⊕ Fin k, ∀ x : Word n,
      a.elim id (fun j => ((labels k I j).map x).getD false) =
        input w (maskBit I x z) i := by
    cases hw : w i with
    | inl b => exact ⟨.inl b, by simp [input,hw]⟩
    | inr j =>
      by_cases h : j ∈ I
      · obtain ⟨l,hl⟩ := (I.orderIsoOfFin rfl).surjective ⟨j,h⟩
        have e : labels k I (l.castLE hi) = some j := by
          rw [labels,dif_pos (show (l.castLE hi).val < I.card from l.isLt)]
          exact congrArg (fun i : I => some i.val) hl
        exact ⟨.inr (l.castLE hi),by simp [input,hw,maskBit,h,e]⟩
      · exact ⟨.inl (z j),by simp [input,hw,maskBit,h]⟩
  choose v h using point
  exact ⟨v,fun _ => funext fun i => h i _⟩

def unionOf (E : J → Names n) (u : Fin t → Option J) :=
  univ.biUnion fun i => ((u i).map E).getD ∅

theorem pieces_output [Fintype J] (E : J → Names n) {I : Names n}
    (h : Pieces (univ.image E) k t I) :
    ∃ u : Fin (k/t) → Option J, unionOf E u = I := by
  classical
  obtain ⟨U,sub,hc,rfl⟩ := h
  choose j hj using (fun R : U => (show ∃ j, E j = R.val by
    obtain ⟨j,_,he⟩ := mem_image.mp (sub R.property); exact ⟨j,he⟩))
  obtain ⟨u,hu⟩ := slots (show (univ : Finset U).card ≤ k/t by simpa using hc)
  refine ⟨fun i => (u i).map j,?_⟩
  ext a
  simp only [unionOf,mem_biUnion,mem_univ,true_and,id_eq]
  constructor
  · rintro ⟨i,hi⟩
    cases h : u i with
    | none => simp [h] at hi
    | some R => exact ⟨R.val,R.property,by simpa [h,hj] using hi⟩
  · rintro ⟨R,hr,ha⟩
    obtain ⟨i,hi⟩ := (hu ⟨R,hr⟩).mp (mem_univ _)
    exact ⟨i,by simp [hi,hj,ha]⟩

abbrev Options (C J : Type) (k t : ℕ) := (Fin (k/t) → Option J) × J × C × Wire k k
def candidate (book : Book C k) (E : J → Names n) (j : Options C J k t) : Score (Word n) :=
  ⟨fun x => χ (freq (E j.2.1)) x *
    event (book j.2.2.1 (applyWire k (unionOf E j.1) j.2.2.2 x) = true),
    fun x => by
      rw [abs_mul,Walsh.unit,one_mul,abs_of_nonneg (event_nonneg _)]
      exact event_le _⟩

theorem candidate_exists [Fintype J] {book : Book C k} (E : J → Names n)
    {I A : Names n} {q : Word n → ℝ} (hq : Encoded book q)
    (hp : Pieces (univ.image E) k t I) (hi : I.card ≤ k)
    (ha : A ∈ univ.image E) (z : Word n) :
    ∃ j : Options C J k t, (candidate book E j).val = test I A z q := by
  obtain ⟨c,w,rfl⟩ := hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨u,hu⟩ := pieces_output E hp
  obtain ⟨v,hv⟩ := restrict_wire I hi z w
  exact ⟨(u,i,c,v),by simp only [candidate,hu,hv]; rfl⟩

theorem table_encode {F : Region n} {T : Names n} (hc : T.card ≤ k) (h : onVars F T) :
    Encoded (id : Book (Word k → Bool) k) (fun x => event (F x)) := by
  classical
  obtain ⟨u,hu⟩ := slots hc
  let w : Wire k n := fun i => ((u i).map Sum.inr).getD (.inl false)
  let p : Word k → Bool := fun a => decide (∃ y, input w y = a ∧ F y)
  refine ⟨p,w,?_⟩
  funext x
  have e : (∃ y, input w y = input w x ∧ F y) ↔ F x := by
    refine ⟨?_,fun hx => ⟨x,rfl,hx⟩⟩
    rintro ⟨y,hy,hf⟩
    apply h y _ _ hf
    intro i hi
    obtain ⟨j,hj⟩ := (hu i).mp hi
    simpa [input,w,hj] using congrFun hy j
  simp [p,e]

end DNF.Local

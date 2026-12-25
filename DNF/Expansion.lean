import DNF.One

/-! The cost of an exact expansion into signed CNFs. Using a minimum
allows us to compare different realizations of the same final restriction. -/
noncomputable section
open Finset
namespace DNF.Circuit
open Switch Restriction Reverse
variable {n w : ℕ} {f : Pred n}
abbrev Terms (n w : ℕ) := List (Atom n (w+1))

def atom {g : Word n → ℝ} (h : Narrow (w+1) g) : Atom n (w+1) :=
  ⟨1,.inl rfl,g,h,0⟩

theorem narrow_zero : Narrow (w+1) (fun _ : Word n => 0) := by
  have h := narrow_clause (D := w+1) (Pattern.mk (n := n) ∅ (fun _ => false)) (by simp)
  unfold Pattern.clause at h
  simpa [Pattern.holds] using h

theorem complete_basis (hw : 1 ≤ w) (f : Pred n) :
    ∃ k, ∃ L : Terms n w, value L = bit f ∧ L.length = k := by
  classical
  let g := fun (x y : Word n) => if f x then event (y = x) else 0
  have hg (x) : Narrow (w+1) (g x) := by
    by_cases h : f x
    · have e : g x = fun y => event ((Pattern.mk univ x).holds y) := by
        funext y; simp [g,h,Pattern.holds,funext_iff]
      rw [e]
      exact narrow_pattern _ (by omega)
    · simpa [g,h] using (narrow_zero (n := n) (w := w))
  let e := (Fintype.equivFin (Word n)).symm
  let L := List.ofFn (fun i => atom (hg (e i)))
  refine ⟨_,L,?_,rfl⟩
  funext y
  simp only [value,L,List.map_ofFn,List.sum_ofFn,Function.comp_apply,atom,one_mul]
  rw [e.sum_comp (fun x => g x y), Fintype.sum_eq_single y]
  · by_cases h : f y <;> simp [g,h,bit]
  · intro x ne; simp [g,Ne.symm ne]

def price (hw : 1 ≤ w) (f : Pred n) : ℕ := by
  classical
  exact Nat.find (complete_basis hw f)

theorem achieve (hw : 1 ≤ w) (f : Pred n) :
    ∃ L : Terms n w, value L = bit f ∧ L.length = price hw f := by
  classical
  exact Nat.find_spec (complete_basis hw f)

theorem least (hw : 1 ≤ w) (L : Terms n w) (h : value L = bit f) :
    price hw f ≤ L.length := by
  classical
  exact Nat.find_min' (complete_basis hw f) ⟨L,h,rfl⟩

theorem simple_cost (hw : 1 ≤ w) (h : Simple w f) : price hw f ≤ 2 := by
  obtain ⟨b,h⟩ := h
  have k := clauses_bit h
  cases b
  · let L : Terms n w := [atom narrow_one, ⟨-1,.inr rfl,_,k,0⟩]
    apply least hw L
    funext x
    by_cases hx : f x <;> norm_num [L,value,atom,bit,hx]
  · have hf : Narrow (w+1) (bit f) := by simpa using k
    exact (least hw [atom hf] (by funext; simp [value,atom])).trans (by simp)

def literal (s : Mask n) (i : Fin n) (b : Bool) (x : Word n) := event (complete s x i = b)

theorem narrow_literal (hw : 1 ≤ w) (s : Mask n) (i : Fin n) (b : Bool) :
    Narrow (w+1) (literal s i b) := by
  cases e : s i with
  | none =>
    have he : literal s i b = (fun x => event ((Pattern.mk {i} (fun _ => b)).holds x)) := by
      funext x; simp [literal,complete,e,Pattern.holds]
    rw [he]; exact narrow_pattern _ (by omega)
  | some z =>
    unfold literal
    by_cases h : z = b
    · simpa [literal,complete,e,h] using (narrow_one (n := n) (w := w))
    · simpa [literal,complete,e,h] using (narrow_zero (n := n) (w := w))

theorem split_value (f : Pred n) {r : Mask n} {i : Fin n} (hi : r i = none)
    (s : Mask n) (x : Word n) :
    bit f (complete r (complete s x)) =
      literal s i true x * bit f (complete (put r i true) (complete s x)) +
      literal s i false x * bit f (complete (put r i false) (complete s x)) := by
  have e := complete_put hi (complete s x)
  cases h : complete s x i <;> rw [h] at e <;> simp [literal,h,e]

theorem branch_cost (hw : 1 ≤ w) (f : Pred n) {r : Mask n} {i : Fin n} (hi : r i = none)
    (s : Mask n) :
    price hw (f ∘ complete r ∘ complete s) ≤
      price hw (f ∘ complete (put r i true) ∘ complete s) +
      price hw (f ∘ complete (put r i false) ∘ complete s) := by
  let g := fun b => f ∘ complete (put r i b) ∘ complete s
  choose L hv hn using fun b => achieve hw (g b)
  let A := fun b => (L b).map (Reverse.attach _ (narrow_literal hw s i b))
  have h (b : Bool) (x) : value (A b) x = literal s i b x * bit (g b) x := by
    unfold A; rw [value_attach,hv]
  have e : value (A true ++ A false) = bit (f ∘ complete r ∘ complete s) := by
    funext x
    have add : value (A true ++ A false) x = value (A true) x + value (A false) x := by
      simp [value]
    rw [add,h,h]
    exact (split_value f hi s x).symm
  exact (least hw _ e).trans_eq (by simp only [A,List.length_append,List.length_map,hn]; rfl)

theorem exact_rep (L : Terms n w) {g : Word n → ℝ} (h : value L = g) :
    ∃ r : Rep (Narrow (w+1)) g, r.weight = (L.length:ℝ) ∧ r.err = 0 := by
  have e (x) : g x = (∑ i, (L.get i).sign * (L.get i).test x) + (0 : Word n → ℝ) x := by
    rw [← h,value]
    conv_lhs => rw [← List.ofFn_get L,List.map_ofFn,List.sum_ofFn]
    simp
  refine ⟨⟨_,fun i => (L.get i).sign,fun i => (L.get i).test,fun i => (L.get i).width,0,e⟩,?_,rfl⟩
  change (∑ i, |(L.get i).sign|) = _
  have unit (i) : |(L.get i).sign| = 1 := by
    rcases (L.get i).unit with k|k <;> rw [k] <;> norm_num
  simp only [unit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end DNF.Circuit

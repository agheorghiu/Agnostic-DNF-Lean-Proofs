import DNF.Learning

/-! Decision tree comparisons in the introduction. The trees here have
Boolean outputs and may query a coordinate repeatedly along a path. -/
noncomputable section
open Finset
namespace DNF
open Circuit Restriction Description
variable {n s : ℕ}

inductive Decision (n : ℕ) where
  | leaf (b : Bool)
  | node (i : Fin n) (left right : Decision n)

namespace Decision

def eval : Decision n → Word n → Bool
  | leaf b,_ => b
  | node i l r,x => if x i then r.eval x else l.eval x

def count : Decision n → ℕ
  | leaf _ => 1
  | node _ l r => l.count + r.count

def positive : Decision n → ℕ
  | leaf b => if b then 1 else 0
  | node _ l r => l.positive + r.positive

def accepts (t : Decision n) : Pred n := fun x => t.eval x = true

private theorem children (T : Pattern n) (i : Fin n) (b : Bool) :
    (∀ x, ¬(T.holds x ∧ x i = b)) ∨
      ∃ U : Pattern n, ∀ x, U.holds x ↔ T.holds x ∧ x i = b := by
  by_cases h : i ∈ T.vars
  · by_cases e : T.val i = b
    · exact .inr ⟨T,fun x => ⟨fun u => ⟨u,(u _ h).trans e⟩,And.left⟩⟩
    · exact .inl fun _ ⟨u,v⟩ => e ((u _ h).symm.trans v)
  right
  refine ⟨⟨insert i T.vars,Function.update T.val i b⟩,fun x => ⟨fun u => ⟨?_,?_⟩,?_⟩⟩
  · intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simpa [ne] using u j (mem_insert_of_mem hj)
  · simpa using u i (mem_insert_self _ _)
  · rintro ⟨u,v⟩ j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa using v
    · have ne : j ≠ i := by rintro rfl; contradiction
      simpa [ne] using u j hj

theorem paths (t : Decision n) (T : Pattern n) :
    ∃ C : List (Pattern n), C.length ≤ t.positive ∧
      ∀ x, (∃ U ∈ C, U.holds x) ↔ T.holds x ∧ t.accepts x := by
  induction t generalizing T with
  | leaf b =>
    cases b
    · exact ⟨[],by simp,by simp [accepts,eval]⟩
    · exact ⟨[T],by simp [positive],by simp [accepts,eval]⟩
  | node i l r il ir =>
    have side (t : Decision n) (b : Bool) (ih : ∀ T : Pattern n,
        ∃ C : List (Pattern n), C.length ≤ t.positive ∧
          ∀ x, (∃ U ∈ C, U.holds x) ↔ T.holds x ∧ t.accepts x) :
        ∃ C : List (Pattern n), C.length ≤ t.positive ∧
          ∀ x, (∃ U ∈ C, U.holds x) ↔ (T.holds x ∧ x i = b) ∧ t.accepts x := by
      rcases children T i b with h|⟨U,h⟩
      · exact ⟨[],by simp,by simp [h]⟩
      · simpa only [h] using ih U
    obtain ⟨A,ha,a⟩ := side l false il
    obtain ⟨B,hb,b⟩ := side r true ir
    refine ⟨A++B,by rw [positive,List.length_append]; omega,fun x => ?_⟩
    rw [show (∃ U ∈ A++B, U.holds x) ↔ (∃ U ∈ A, U.holds x) ∨ (∃ U ∈ B, U.holds x)
      by simp [or_and_right,exists_or],a,b]
    cases h : x i <;> simp [accepts,eval,h]

theorem dnf (t : Decision n) : Agnostic.Size t.positive t.accepts := by
  obtain ⟨C,hc,h⟩ := paths t ⟨∅,fun _ => false⟩
  refine ⟨false,C,hc,fun x => ?_⟩
  simpa [satisfies,Pattern.holds] using (h x).symm

private theorem literal (f : Word n → ℝ) (i : Fin n) (b : Bool) :
    (Walsh.cube n).mass (fun x => event (x i = b)*f x) ≤ (Walsh.cube n).mass f := by
  unfold Walsh.mass
  refine (sum_le_sum fun s _ => Spectrum.literal_hat f i b s).trans ?_
  have e := Equiv.sum_comp ((Spectrum.toggle_twice i).toPerm _)
    (fun s => |(Walsh.cube n).hat f s|)
  rw [← sum_div,sum_add_distrib]
  change (∑ s, |(Walsh.cube n).hat f (Spectrum.toggle i s)|) = _ at e
  rw [e]
  linarith

private theorem constant (a : ℝ) :
    (Walsh.cube n).mass (fun _ => a) = |a| := by
  let W := Walsh.cube n
  have e (s) : W.hat (fun _ => a) s = a*W.hat (fun _ => 1) s := by
    simp [Walsh.hat,corr,Law.scale]
  change (∑ s, |W.hat (fun _ => a) s|) = _
  rw [sum_eq_single_of_mem W.dc (mem_univ _)]
  · simp [e,W.hat_one]
  · intro i _ ne; simp [e,W.hat_one,Ne.symm ne]

theorem term_mass (T : Pattern n) : (Walsh.cube n).mass (bit T.holds) = 1 := by
  let W := Walsh.cube n
  apply le_antisymm
  · obtain ⟨S,v⟩ := T
    induction S using Finset.induction_on with
    | empty =>
      rw [show bit (Pattern.mk ∅ v).holds = fun _ => 1 by funext; simp [bit,Pattern.holds],
        constant,abs_one]
    | @insert i S _ ih =>
      have e : bit (Pattern.mk (insert i S) v).holds =
          fun x => event (x i = v i)*bit (Pattern.mk S v).holds x := by
        funext x
        by_cases h : x i = v i <;> simp [bit,Pattern.holds,h]
      rw [e]
      exact (literal _ _ _).trans ih
  · have e : bit T.holds T.val = 1 := event_true fun _ _ => rfl
    have le := abs_sum_le_sum_abs (fun s => W.hat (bit T.holds) s * W.χ s T.val) univ
    simpa only [W.inverse,e,abs_one,abs_mul,W.unit,mul_one] using le

theorem mass (t : Decision n) : (Walsh.cube n).mass (signed t.accepts) ≤ t.count := by
  induction t with
  | leaf b =>
    have e : signed (leaf b : Decision n).accepts = fun _ => signOf b := by
      cases b <;> funext <;> norm_num [signed,bit,accepts,eval,signOf]
    rw [e,constant]
    cases b <;> norm_num [count,signOf]
  | node i l r hl hr =>
    let g := fun x => event (x i = false)*signed l.accepts x
    let h := fun x => event (x i = true)*signed r.accepts x
    have e : signed (node i l r).accepts = fun x => g x + h x := by
      funext x
      cases u : x i <;> simp [signed,bit,accepts,eval,g,h,u]
    rw [e,count,Nat.cast_add]
    refine le_trans ?_ (add_le_add ((literal _ i false).trans hl) ((literal _ i true).trans hr))
    unfold Walsh.mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro s _
    simp only [Walsh.hat,corr,add_mul,Law.add]
    exact abs_add_le _ _

/-- Two inputs reaching the same leaf cannot be separated by any string
formed by taking each coordinate from one of the two inputs. -/
theorem separated {I : Type} (t : Decision n) (x : I → Word n) (A : Finset I)
    (h : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∃ z, (∀ j, z j = x u j ∨ z j = x v j) ∧
      t.eval z ≠ t.eval (x u)) : A.card ≤ t.count := by
  induction t generalizing A with
  | leaf b =>
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    obtain ⟨_,_,bad⟩ := h u hu v hv ne
    exact bad rfl
  | node i l r il ir =>
    have aux (b : Bool) (u) (hu : u ∈ A) (v) (hv : v ∈ A) (e : x u i = b) (f : x v i = b)
        (ne : u ≠ v) : ∃ z, (∀ j, z j = x u j ∨ z j = x v j) ∧
          (if b then r else l).eval z ≠ (if b then r else l).eval (x u) := by
      obtain ⟨z,hz,g⟩ := h u hu v hv ne
      have k : z i = b := (hz i).elim (·.trans e) (·.trans f)
      exact ⟨z,hz,by cases b <;> simpa [eval,k,e] using g⟩
    rw [count,← filter_card_add_filter_neg_card_eq_card (fun u => x u i = false)]
    apply Nat.add_le_add
    · apply il
      simp only [mem_filter]
      exact fun u a v c => aux false u a.1 v c.1 a.2 c.2
    · apply ir
      simp only [mem_filter,Bool.not_eq_false]
      exact fun u a v c => aux true u a.1 v c.1 a.2 c.2

def pairs (e : Fin s × Bool ≃ Fin n) : Pred n :=
  fun x => ∃ i, x (e (i,false)) = true ∧ x (e (i,true)) = true

theorem pair_dnf (e : Fin s × Bool ≃ Fin n) : Agnostic.Size s (pairs e) := by
  let T : Fin s → Pattern n := fun i => ⟨{e (i,false),e (i,true)},fun _ => true⟩
  refine ⟨false,List.ofFn T,by simp,fun x => ?_⟩
  simp [pairs,satisfies,List.mem_ofFn,T,Pattern.holds]

theorem pair_lower (e : Fin s × Bool ≃ Fin n) (t : Decision n) (h : t.accepts = pairs e) :
    2^s ≤ t.count := by
  let x := fun (u : Word s) (i : Fin n) => decide (u (e.symm i).1 = (e.symm i).2)
  have no (u) : ¬t.accepts (x u) := by rw [h]; simp [pairs,x]
  rw [← show (univ : Finset (Word s)).card = 2^s by simp [Word,Fintype.card_fun]]
  apply separated t x
  intro u _ v _ ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let z := fun i => x u i || x v i
  have yes : t.accepts z := by
    rw [h]
    refine ⟨j,?_⟩
    cases a : u j <;> cases b : v j <;> simp_all [z,x]
  exact ⟨z,fun i => by unfold z; cases x u i <;> simp,fun eq => no u (eq.symm.trans yes)⟩

end Decision
end DNF

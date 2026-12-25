import DNF.Flat

/-! Sample a law with Boolean input ports. The predicate on the sampled
object certifies computations on these ports, jointly over all seeds. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic
variable {A B C X I : Type} {R a b n m : ℕ} {μ : Law A} {ν : Law B}

abbrev Test (A : Type) := {X : Type} → Set (X → ℝ) → (X → A) → Prop

def Draw (R a : ℕ) (μ : Law A) (P : Test A) :=
  ∃ f : Word a → A, (uniform _).map f = μ ∧
    ∀ {X : Type} {S : Set (X → ℝ)} (z : X → Word a), Bits S R 0 z → P S (f ∘ z)

variable {P : Test A} {Q : Test B} {T : Test C}

theorem Draw.map (h : Draw R a μ P) (f : A → B)
    (p : ∀ {X : Type} {S : Set (X → ℝ)} {u : X → A}, P S u → Q S (f ∘ u)) :
    Draw R a (μ.map f) Q := by
  obtain ⟨g,rfl,k⟩ := h
  exact ⟨f ∘ g,rfl,fun z hz => p (k z hz)⟩

theorem Draw.pair (h : Draw R a μ P) (k : Draw R b ν Q) (f : A → B → C)
    (p : ∀ {X : Type} {S : Set (X → ℝ)} {u : X → A} {v : X → B}, P S u → Q S v →
      T S (fun x => f (u x) (v x))) :
    Draw R (a+b) (μ.bind (fun u => ν.map (f u))) T := by
  obtain ⟨g,rfl,hg⟩ := h
  obtain ⟨t,rfl,ht⟩ := k
  let e : Word (a+b) ≃ Word a × Word b :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  refine ⟨fun z => f (g (e z).1) (t (e z).2),?_,fun z hz =>
    p (hg (fun x => (e (z x)).1) (fun i => hz (finSumFinEquiv (.inl i))))
      (ht (fun x => (e (z x)).2) (fun i => hz (finSumFinEquiv (.inr i))))⟩
  apply Law.same; intro v
  exact (uniform_equiv e (fun w => v (f (g w.1) (t w.2)))).trans (uniform_prod _)

theorem Draw.up (h : Draw R a μ P) (le : a ≤ b) : Draw R b μ P := by
  have h' : Draw R (b-a) (Law.point ()) (fun _ _ => True) :=
    ⟨fun _ => (),Law.same fun f => Law.const (uniform (Word (b-a))) (f ()),fun _ _ => trivial⟩
  rw [← Nat.add_sub_of_le le]
  exact h.pair h' (fun u _ => u) (T := P) fun hp _ => hp

theorem Draw.iid (h : Draw R a μ P) (n : ℕ) :
    Draw R (n*a) (μ.iid n) (fun S v => ∀ i, P S (fun x => v x i)) := by
  induction n with
  | zero => exact ⟨fun _ => Fin.elim0,Law.same fun f => Law.const (uniform (Word (0*a)))
      (f Fin.elim0),fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*a),Law.iid]
    apply h.pair ih
    intro X S u v t w i
    cases i using Fin.cases
    · simpa using t
    · rename_i j; simpa using w j

theorem iid_uniform [Fintype A] [Nonempty A] (n : ℕ) :
    (uniform A).iid n = uniform (Fin n → A) := by
  induction n with
  | zero =>
    apply Law.same; intro f
    have e : f = fun _ => f Fin.elim0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
    rw [e,Law.const,Law.const]
  | succ n ih =>
    rw [Law.iid,ih]
    apply Law.same; intro f
    rw [← uniform_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f,uniform_prod]
    rfl

theorem Draw.array [Fintype A] [Nonempty A] (h : Draw R a (uniform A) P) (n : ℕ) :
    Draw R (n*a) (uniform (Fin n → A)) (fun S v => ∀ i, P S (fun x => v x i)) :=
  (iid_uniform (A := A) n) ▸ h.iid n

theorem Draw.prod [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (h : Draw R a (uniform A) P) (k : Draw R b (uniform B) Q) :
    Draw R (a+b) (uniform (A × B)) (fun S v =>
      P S (fun x => (v x).1) ∧ Q S (fun x => (v x).2)) := by
  rw [show uniform (A × B) = (uniform A).bind (fun u => (uniform B).map (Prod.mk u)) from
    Law.same fun f => uniform_prod f]
  exact h.pair k Prod.mk fun p q => ⟨p,q⟩

theorem word (R n : ℕ) : Draw R n (uniform (Word n)) (fun S => Bits S R 0) :=
  ⟨id,rfl,fun _ h => h⟩

def Index (R : ℕ) {X : Type} (S : Set (X → ℝ)) (v : X → Fin n) :=
  ∀ i, Small S R 3 (fun x => event (v x = i))

theorem fin [NeZero n] [Fact (4 ≤ R)] (h : Dyadic n) (le : n ≤ R) :
    Draw R R (uniform (Fin n)) (Index R) := by
  obtain ⟨k,eq⟩ := h
  have hk : k ≤ R := Nat.lt_two_pow_self.le.trans (eq ▸ le)
  let e : Word k ≃ Fin n := Fintype.equivOfCardEq (by simp [Word,Fintype.card_fun,eq])
  apply Draw.up (a := k) _ hk
  refine ⟨e,Law.same (uniform_equiv e),?_⟩
  intro X S z hz i
  exact (word_eq hz hk (e.symm i)).rewire fun x => by simp [Equiv.eq_symm_apply]

theorem wires (R : ℕ) (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Draw R (Fintype.card I*n) (uniform (I → Word n))
      (fun S v => ∀ i, Bits S R 0 (fun x => v x i)) := by
  let e := Equiv.arrowCongr (Fintype.equivFin I).symm (Equiv.refl (Word n))
  rw [show uniform (I → Word n) = (uniform _).map e from (Law.same (uniform_equiv e)).symm]
  exact ((word R n).array _).map e fun h i => h (Fintype.equivFin I i)

theorem extend {S U : Set (X → ℝ)} {v : X → Word n} (h : Bits S R a v) (u : S ⊆ U) :
    Bits U R a v := fun i => (h i).weaken u

theorem grow [Fact (4 ≤ R)] {S : Set (X → ℝ)} {v : X → Word n} (h : Bits S R a v) (le : a ≤ b) :
    Bits S R b v := fun i => (h i).up le

end DNF.Dynamic

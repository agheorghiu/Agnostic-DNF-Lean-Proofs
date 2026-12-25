import DNF.Boolean

/-! A list of Boolean instructions with finite addresses. The evaluator
and substitution of known inputs use only Boolean operations and lookups.
The compilation proof works on any input domain, including a subtype of
valid encodings. -/
namespace DNF.Boolean
variable {I J X : Type} {a b c : ℕ}

abbrev Ref (I : Type) (a : ℕ) := I ⊕ Bool ⊕ Fin a

structure Instruction (I : Type) (a : ℕ) where
  x : Ref I a
  y : Ref I a
  z : Ref I a
  table : Bool → Bool → Bool → Bool

def fetch (u : I → Bool) (m : List Bool) : Ref I a → Bool :=
  Sum.elim u (Sum.elim id (fun i => m[i.val]?.getD false))

def runStep (u : I → Bool) (m : List Bool) (g : Instruction I a) : List Bool :=
  g.table (fetch u m g.x) (fetch u m g.y) (fetch u m g.z) :: m

structure Netlist (I : Type) (a : ℕ) where
  body : List (Instruction I a)
  out : Ref I a
  bound : body.length ≤ a

def Netlist.eval (p : Netlist I a) (u : I → Bool) : Bool :=
  fetch u (p.body.foldl (runStep u) []) p.out

def substRef (σ : I → J ⊕ Bool) : Ref I a → Ref J a :=
  Sum.elim (fun i => Sum.map id Sum.inl (σ i)) Sum.inr

def substGate (σ : I → J ⊕ Bool) (g : Instruction I a) : Instruction J a :=
  ⟨substRef σ g.x,substRef σ g.y,substRef σ g.z,g.table⟩

/-- One pass over the list; it visits `3 * p.body.length + 1` references. -/
def Netlist.specialize (p : Netlist I a) (σ : I → J ⊕ Bool) : Netlist J a :=
  ⟨p.body.map (substGate σ),substRef σ p.out,by simpa using p.bound⟩

theorem Netlist.specialize_eval (p : Netlist I a) (σ : I → J ⊕ Bool) (v : J → Bool) :
    (p.specialize σ).eval v = p.eval (Sum.elim v id ∘ σ) := by
  let u := Sum.elim v id ∘ σ
  have f (w : Ref I a) (m : List Bool) : fetch v m (substRef σ w) = fetch u m w := by
    rcases w with i|z
    · cases e : σ i <;> simp [fetch,substRef,u,e]
    · rfl
  have step_eq (g : Instruction I a) (m : List Bool) :
      runStep v m (substGate σ g) = runStep u m g := by simp only [runStep,substGate,f]
  have body (l : List (Instruction I a)) (m : List Bool) :
      (l.map (substGate σ)).foldl (runStep v) m = l.foldl (runStep u) m := by
    induction l generalizing m with
    | nil => rfl
    | cons g l ih => rw [List.map_cons,List.foldl_cons,step_eq,ih]; rfl
  exact (f _ _).trans (congrArg (fun m => fetch u m p.out) (body p.body []))

theorem Netlist.reads (p : Netlist I a) :
    3*p.body.length+1 ≤ 3*a+1 ∧ ∀ u : I → Bool, (p.body.foldl (runStep u) []).length ≤ a := by
  have h (u : I → Bool) (l : List (Instruction I a)) (m : List Bool) :
      (l.foldl (runStep u) m).length = m.length+l.length := by
    induction l generalizing m with
    | nil => simp
    | cons g l ih => rw [List.foldl_cons,ih]; simp [runStep]; omega
  exact ⟨by have := p.bound; omega,fun u => by rw [h]; simpa using p.bound⟩

section
variable {S T : Wires X} {p : X → Prop} (v : X → I → Bool)

def inputWires : Wires X := Set.range fun i x => v x i = true
def present (l : List (X → Bool)) : Wires X :=
  fun p => p ∈ inputWires v ∨ ∃ f ∈ l, p = fun x => f x = true
def memory (l : List (X → Bool)) (x : X) := l.map fun f => f x

theorem locate {l : List (X → Bool)} (hle : l.length ≤ a) (h : S ⊆ present v l)
    (hp : Bit S p) :
    ∃ w : Ref I a, ∀ x, fetch (v x) (memory l x) w = true ↔ p x := by
  classical
  rcases hp with hp|⟨b,rfl⟩
  · rcases h hp with ⟨i,rfl⟩|⟨f,hf,rfl⟩
    · exact ⟨.inl i,fun x => Iff.rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hf
    refine ⟨.inr (.inr ⟨i,hi.trans_le hle⟩),fun x => ?_⟩
    simp [fetch,memory,List.getElem?_eq_getElem hi]
  · exact ⟨.inr (.inl (decide b)),fun x => decide_eq_true_iff⟩

theorem emit (s : Steps S T b) (l : List (X → Bool)) (h : S ⊆ present v l)
    (hle : l.length+b ≤ a) :
    ∃ (code : List (Instruction I a)) (out : List (X → Bool)),
      code.length ≤ b ∧ out.length ≤ l.length+b ∧ T ⊆ present v out ∧
      ∀ x, code.foldl (runStep (v x)) (memory l x) = memory out x := by
  classical
  induction s generalizing l with
  | nil => exact ⟨[],l,le_rfl,le_rfl,h,fun _ => rfl⟩
  | pad _ le ih =>
    obtain ⟨p,u,e,d,w,k⟩ := ih l h (by omega)
    exact ⟨p,u,e.trans le,by omega,w,k⟩
  | seq _ _ ih it =>
    obtain ⟨p,u,e,d,w,k⟩ := ih l h (by omega)
    obtain ⟨q,y,r,j,t,g⟩ := it u w (by omega)
    exact ⟨p++q,y,by rw [List.length_append]; omega,by omega,t,
      fun x => by rw [List.foldl_append,k,g]⟩
  | @gate S p q r f hp hq hr hf =>
    have le : l.length ≤ a := by omega
    obtain ⟨i,hi⟩ := locate v le h hp
    obtain ⟨j,hj⟩ := locate v le h hq
    obtain ⟨k,hk⟩ := locate v le h hr
    obtain ⟨t,ht⟩ := hf.table
    let g : Instruction I a := ⟨i,j,k,fun x y z => decide (t (x = true) (y = true) (z = true))⟩
    let u := fun x => decide (f x)
    refine ⟨[g],u::l,le_rfl,le_rfl,?_,?_⟩
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|hw
      · exact .inr ⟨u,List.mem_cons_self,by funext x; simp [u]⟩
      rcases h hw with hw|⟨z,hz,eq⟩
      · exact .inl hw
      · exact .inr ⟨z,List.mem_cons_of_mem _ hz,eq⟩
    · intro x
      have e := ht x
      simp only [List.foldl_cons,List.foldl_nil,runStep,g,hi,hj,hk]
      simp [memory,u,e]

theorem netlist (h : Makes (inputWires v) a (fun T => Bit T p)) :
    ∃ g : Netlist I a, ∀ x, g.eval (v x) = true ↔ p x := by
  obtain ⟨T,s,b⟩ := h
  obtain ⟨code,out,le,d,t,g⟩ := emit v s [] (fun _ h => .inl h) (a := a) (by simp)
  obtain ⟨w,hw⟩ := locate v (show out.length ≤ a by simpa using d) t b
  refine ⟨⟨code,w,le⟩,fun x => ?_⟩
  change fetch (v x) (code.foldl (runStep (v x)) (memory [] x)) w = true ↔ _
  rw [g,hw]

end
end DNF.Boolean

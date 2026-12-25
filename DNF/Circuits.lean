import DNF.One

/-! From an AND/OR DAG to layers. Each gate has one group of direct
literal inputs. For an AND the pattern specifies when they are all true;
for an OR it specifies when they are all false. `none` is an inconsistent
group; the empty pattern represents a gate with no literal inputs. -/
noncomputable section
open Finset
namespace DNF.Circuit
open Restriction Description
variable {n s h m d w : ℕ} {f : Pred n}

abbrev Group (n : ℕ) := Option (Pattern n)
def holds : Group n → Pred n
  | none => fun _ => False
  | some T => T.holds
def output (g : Group n) (a : Bool) : Pred n := fun x => holds g x ↔ a = true
def trim (w : ℕ) : Group n → Group n
  | none => none
  | some T => if T.vars.card ≤ w then some T else none

theorem trim_error (g : Group n) (w : ℕ) :
    (uniform _).prob (fun x => ¬(holds g x ↔ holds (trim w g) x)) ≤ (1/2:ℝ)^w := by
  cases g with
  | none => simp [trim,Law.prob,Law.const]
  | some T =>
    by_cases h : T.vars.card ≤ w
    · simp [trim,h,Law.prob,Law.const]
    · simpa [trim,h,holds,T.probability] using pow_le_pow_of_le_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (lt_of_not_ge h).le

theorem holds_clauses (g : Group n) : Clauses 1 (holds g) := by
  apply from_certificates
  intro x hx
  cases g with
  | none => exact ⟨⟨∅,x⟩,by simp,fun _ _ => rfl,fun _ _ => id⟩
  | some T =>
    simp only [holds,Pattern.holds] at hx
    push_neg at hx
    obtain ⟨i,hi,hne⟩ := hx
    exact ⟨⟨{i},x⟩,by simp,fun _ _ => rfl,fun _ hy h =>
      hne ((hy i (mem_singleton_self _)).symm.trans (h i hi))⟩

theorem output_simple (g : Group n) (a : Bool) : Simple 1 (output g a) := by
  refine ⟨a,?_⟩
  cases a <;> simpa [output] using holds_clauses g

theorem trimmed_clauses (g : Group n) (a b : Bool) (hw : 1 ≤ w) :
    Clauses w (fun x => output (trim w g) a x ↔ b = true) := by
  by_cases e : a = b
  · subst b
    have k : Clauses w (holds (trim w g)) := by
      obtain ⟨C,u,v⟩ := holds_clauses (trim w g)
      exact ⟨C,fun T ht => (u T ht).trans hw,v⟩
    cases a <;> simpa [output] using k
  have he : (fun x => output (trim w g) a x ↔ b = true) = fun x => ¬holds (trim w g) x := by
    cases a <;> cases b <;> simp_all [output]
  rw [he]
  apply from_certificates
  intro x hx
  cases g with
  | none => simp [trim,holds] at hx
  | some T =>
    by_cases k : T.vars.card ≤ w
    · simp only [trim,k,if_true,holds,not_not] at hx ⊢
      exact ⟨T,k,hx,fun _ hy => hy⟩
    · simp [trim,k,holds] at hx

structure DAG (n s : ℕ) where
  gate : Fin s → Gate s
  direct : Fin s → Group n
  rank : Fin s → ℕ
  earlier : ∀ i, ∀ j ∈ (gate i).src, rank j < rank i

namespace DAG
variable (G : DAG n s)

/-- Assign one predicate to each gate. The rank starts at zero, so
`rank i < h` means the gate is computed by depth at most `h`. -/
def Valid (v : Fin s → Pred n) :=
  ∀ i x, v i x ↔ ((holds (G.direct i) x ∧
    ∀ j ∈ (G.gate i).src, v j x ↔ (G.gate i).isAnd = true) ↔ (G.gate i).isAnd = true)

def dual : DAG n s where
  gate i := ⟨!(G.gate i).isAnd,(G.gate i).src⟩
  direct := G.direct
  rank := G.rank
  earlier := G.earlier

theorem negate {v : Fin s → Pred n} (hv : G.Valid v) :
    G.dual.Valid (fun i x => ¬v i x) := by
  intro i x
  simp only [hv i x,dual]
  cases (G.gate i).isAnd <;> simp

abbrev Ports (s m : ℕ) := (Fin s × Bool) ↪ Fin m
def port (e : Ports s m) (j : Fin m) := Function.partialInv e j

theorem port_eq (e : Ports s m) (i : Fin s) (b : Bool) :
    port e (e (i,b)) = some (i,b) := Function.partialInv_left e.injective _

def init (e : Ports s m) (g : Fin s → Group n) (x : Word n) (i : Fin m) : Prop :=
  match port e i with
  | none => True
  | some (j,_) => output (g j) (G.gate j).isAnd x

def layer (e : Ports s m) (i : Fin m) : Gate m :=
  match port e i with
  | some (j,true) => ⟨(G.gate j).isAnd,insert (e (j,false))
      ((G.gate j).src.image fun k => e (k,true))⟩
  | _ => ⟨true,{i}⟩

def states (e : Ports s m) (g : Fin s → Group n) : ℕ → Word n → Fin m → Prop
  | 0 => G.init e g
  | d+1 => fun x i => (G.layer e i).eval (states e g d x)

theorem direct_port (e : Ports s m) (g : Fin s → Group n) (d : ℕ) (x : Word n) (i : Fin s) :
    G.states e g d x (e (i,false)) = output (g i) (G.gate i).isAnd x := by
  induction d with
  | zero => simp [states,init,port_eq]
  | succ d ih => simp [states,layer,port_eq,Gate.eval,ih]

theorem computes {v : Fin s → Pred n} (hv : G.Valid v) (e : Ports s m)
    (g : Fin s → Group n) (x : Word n) (eq : ∀ i, holds (G.direct i) x ↔ holds (g i) x)
    (d : ℕ) (i : Fin s) (hi : G.rank i ≤ d) :
    v i x ↔ G.states e g d x (e (i,true)) := by
  induction d generalizing i with
  | zero =>
    have no (j) (hj : j ∈ (G.gate i).src) : False := by have := G.earlier i j hj; omega
    rw [hv]
    simp [states,init,port_eq,output,eq,show ∀ j, j ∉ (G.gate i).src from no]
  | succ d ih =>
    have ok : (∀ j ∈ (G.gate i).src, v j x ↔ (G.gate i).isAnd = true) ↔
        (∀ j ∈ (G.gate i).src, G.states e g d x (e (j,true)) ↔ (G.gate i).isAnd = true) :=
      forall_congr' fun j => forall_congr' fun hj => by
        rw [ih j (by have := G.earlier i j hj; omega)]
    rw [hv,eq,ok]
    simp only [states,layer,port_eq,Gate.eval,forall_mem_insert,forall_mem_image,direct_port,
      output]
    cases (G.gate i).isAnd <;> simp

def unroll (e : Ports s m) (i : Fin s) : (d : ℕ) → Network m d
  | 0 => .out (e (i,true))
  | d+1 => .layer (G.layer e) (unroll e i d)

theorem run (e : Ports s m) (g : Fin s → Group n) (i : Fin s) (a d : ℕ) (x : Word n) :
    G.states e g (a+d) x (e (i,true)) ↔ (G.unroll e i d).eval (G.states e g a x) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [show a+(d+1) = a+1+d by omega,ih,unroll]; rfl

theorem exact_layers (e : Ports s m) {v : Fin s → Pred n} (hv : G.Valid v) (i : Fin s)
    (hi : G.rank i ≤ d) : Layered m 1 d (v i) := by
  refine package (G.init e G.direct) (fun j => ?_) (G.unroll e i d) (fun x => ?_)
  · unfold init
    cases port e j with
    | none => exact ⟨true,[],by simp,by simp [satisfies]⟩
    | some z => exact output_simple _ _
  · exact (G.computes hv e G.direct x (fun _ => Iff.rfl) _ _ hi).trans
      (by simpa only [zero_add] using G.run e G.direct i 0 d x)

theorem approximate (e : Ports s m) (hw : 1 ≤ w) {v : Fin s → Pred n} (hv : G.Valid v)
    (i : Fin s) (hi : G.rank i ≤ d+1) :
    ∃ f', Layered m w d f' ∧ (uniform _).prob (fun x => ¬(v i x ↔ f' x)) ≤ s*(1/2:ℝ)^w := by
  let g := trim w ∘ G.direct
  let f' := fun x => G.states e g (1+d) x (e (i,true))
  have bottom (j : Fin m) (a : Bool) :
      Clauses w (fun x => G.init e g x j ↔ a = true) := by
    unfold init
    cases port e j with
    | none =>
      cases a
      · exact ⟨[⟨∅,fun _ => false⟩],by simp,by simp [satisfies,Pattern.holds]⟩
      · exact ⟨[],by simp,by simp [satisfies]⟩
    | some z => exact trimmed_clauses _ _ _ hw
  refine ⟨f',package (G.states e g 1)
    (fun j => merge_gate (G.layer e j) (G.init e g) (fun l => bottom l _))
      (G.unroll e i d) (G.run e g i 1 d),?_⟩
  let bad := fun j x => ¬(holds (G.direct j) x ↔ holds (g j) x)
  refine le_trans ?_ (((uniform _).union_bound bad).trans ?_)
  · apply Law.prob_mono
    intro x ne
    by_contra h
    exact ne (G.computes hv e g x (fun j => by_contra fun hn => h ⟨j,hn⟩) _ i (by omega))
  · simpa using sum_le_card_nsmul univ (fun i => (uniform _).prob (bad i)) ((1/2:ℝ)^w)
      (fun i _ => trim_error _ w)

end DAG

def Computes (s h : ℕ) (f : Pred n) :=
  ∃ (G : DAG n s) (v : Fin s → Pred n) (i : Fin s), G.Valid v ∧ G.rank i < h ∧ v i = f

def positions (s h : ℕ) := 8*(h+1)*(s+1)^2
theorem enough (s h : ℕ) : 2*s+1 ≤ positions s h := by
  unfold positions
  nlinarith [Nat.zero_le (h*(s+1)^2)]

theorem ports (hm : 2*s ≤ m) : Nonempty (DAG.Ports s m) :=
  Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hm)

theorem layered (hf : Computes s (d+1) f) (hm : 2*s ≤ m) : Layered m 1 d f := by
  obtain ⟨G,v,i,hv,hi,rfl⟩ := hf
  exact G.exact_layers (Classical.choice (ports hm)) hv i (by omega)

theorem reduce_width (hf : Computes s (d+2) f) (hm : 2*s ≤ m) (hw : 1 ≤ w) :
    ∃ f', Layered m w d f' ∧ (uniform _).prob (fun x => ¬(f x ↔ f' x)) ≤ s*(1/2:ℝ)^w := by
  obtain ⟨G,v,i,hv,hi,rfl⟩ := hf
  exact G.approximate (Classical.choice (ports hm)) hw hv i (by omega)

end DNF.Circuit

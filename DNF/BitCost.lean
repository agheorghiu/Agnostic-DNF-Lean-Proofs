import DNF.RationalOps
import DNF.Storage

/-! Simulate a register program on all admissible inputs with one Boolean
circuit. Wire references are fixed during compilation; no gate is charged
for reading an existing value. -/
noncomputable section
namespace DNF.Boolean
open Arithmetic
variable {X I : Type} {S T : Wires X} {n m a b : ℕ} {q r : X → ℚ}

def cost (n : ℕ) := 2*compareCost n + 50*n + 20

theorem Makes.pad {P : Wires X → Prop} (h : Makes S a P) (le : a ≤ b) : Makes S b P :=
  let ⟨_,s,e⟩ := h
  ⟨_,s.pad le,e⟩

theorem Makes.fit (h : Makes S a (fun T => Holds T m q))
    (size : ∀ x, Sized n (q x)) (le : a ≤ b) :
    Makes S b (fun T => Holds T (n+1) q) :=
  let ⟨_,s,e⟩ := h
  ⟨_,s.pad le,e.resize size⟩

theorem zero (S : Wires X) (n : ℕ) : Holds S (n+1) (fun _ => 0) :=
  Holds.const S (by simp [Sized,Nat.one_le_two_pow])

theorem one (S : Wires X) (n : ℕ) : Holds S (n+1) (fun _ => 1) :=
  Holds.const S (by simp [Sized,Nat.one_le_two_pow])

theorem operation (op : Op) (h : Holds S (n+1) q) (k : Holds S (n+1) r)
    (size : ∀ x, Sized n (op.apply (q x) (r x))) :
    Makes S (cost (n+1)) (fun T => Holds T (n+1) (fun x => op.apply (q x) (r x))) := by
  cases op <;> simp only [Op.apply] at size ⊢
  case add => exact (h.add k).fit size (by unfold cost compareCost; omega)
  case sub =>
    simp only [sub_eq_add_neg] at size ⊢
    exact (h.add k.neg).fit size (by unfold cost compareCost; omega)
  case mul => exact (h.mul k).fit size (by unfold cost compareCost; omega)
  case div =>
    simp only [div_eq_mul_inv] at size ⊢
    obtain ⟨_,s,a⟩ := k.inv (by omega)
    obtain ⟨_,t,b⟩ := (h.more s).mul a
    exact ⟨_,(s.seq t).pad (by unfold cost compareCost; omega),b.resize size⟩
  case lt =>
    obtain ⟨_,s,_,i⟩ := h.compare k
    obtain ⟨_,t,j⟩ := gate (f := fun x => q x < r x) i i i
      (by intro x y e _ _; simpa only [not_le] using not_congr e)
    obtain ⟨_,f,a⟩ := choose j (one _ n) (zero _ n)
    exact ⟨_,((s.seq t).seq f).pad (by unfold cost; omega),a⟩
  case le =>
    obtain ⟨_,s,i,_⟩ := h.compare k
    obtain ⟨_,f,a⟩ := choose i (one _ n) (zero _ n)
    exact ⟨_,(s.seq f).pad (by unfold cost; omega),a⟩
  case eq =>
    obtain ⟨_,s,i,j⟩ := h.compare k
    obtain ⟨_,t,l⟩ := gate (f := fun x => q x = r x) i j i
      (by intro x y e f _; exact le_antisymm_iff.trans ((and_congr e f).trans le_antisymm_iff.symm))
    obtain ⟨_,f,a⟩ := choose l (one _ n) (zero _ n)
    exact ⟨_,((s.seq t).seq f).pad (by unfold cost; omega),a⟩
  case clip =>
    obtain ⟨_,s,i,_⟩ := h.compare (one _ n)
    obtain ⟨_,f,j⟩ := choose i (h.more s) (one _ n)
    obtain ⟨_,t,l,_⟩ := (one _ n).neg.compare j
    obtain ⟨_,g,a⟩ := choose l (j.more t) (one _ n).neg
    simp only [min_def,max_def]
    exact ⟨_,(((s.seq f).seq t).seq g).pad (by unfold cost; omega),a⟩
  case sign =>
    obtain ⟨_,s,i⟩ := h.nonneg
    obtain ⟨_,f,a⟩ := choose i (one _ n) (one _ n).neg
    exact ⟨_,(s.seq f).pad (by unfold cost; omega),a⟩
  case abs =>
    obtain ⟨_,s,i⟩ := h.nonneg
    obtain ⟨_,f,a⟩ := choose i (h.more s) (h.neg.more s)
    have ab (x : ℚ) : |x| = if 0 ≤ x then x else -x := by
      split
      · exact abs_of_nonneg (by assumption)
      · exact abs_of_neg (by linarith)
    simp only [ab]
    exact ⟨_,(s.seq f).pad (by unfold cost; omega),a⟩
  case neg => exact ⟨_,Steps.nil.pad (Nat.zero_le _),h.neg⟩

def Loaded (S : Wires X) (n : ℕ) (v : X → I → ℚ) (m : Memory X) :=
  ∀ i, Holds S (n+1) (fun x => read (v x) (m x) i)

theorem simulate {v : X → I → ℚ} {mem : Memory X} (p : List (Instruction I))
    (loaded : Loaded S n v mem) (safe : Safe n (next v mem p)) :
    Makes S (p.length*cost (n+1)) (fun T => Loaded T n v (next v mem p)) := by
  induction p generalizing mem S with
  | nil => exact ⟨_,Steps.nil.pad (Nat.zero_le _),loaded⟩
  | cons i p ih =>
    have small (x) : Sized n (runGate (v x) (mem x) i) :=
      safe x _ ((registers (v x) (runGate (v x) (mem x) i :: mem x) p).2 _ (.inl List.mem_cons_self))
    have term : Makes S (cost (n+1)) (fun T =>
        Holds T (n+1) (fun x => runGate (v x) (mem x) i)) := by
      cases i with
      | gate op j l => exact operation op (loaded j) (loaded l) small
      | lit c =>
        cases isEmpty_or_nonempty X with
        | inr h => exact ⟨_,Steps.nil.pad (Nat.zero_le _),Holds.const _ (small h.some)⟩
        | inl h =>
          rw [show (fun x => runGate (v x) (mem x) (.lit c)) = (fun _ => 0)
            from funext fun x => (h.false x).elim]
          exact ⟨_,Steps.nil.pad (Nat.zero_le _),zero _ _⟩
    obtain ⟨T,s,ok⟩ := term
    have l : Loaded T n v (next v mem [i]) := by
      rintro (j|(_|j))
      · exact (loaded (.inl j)).more s
      · exact ok
      · exact (loaded (.inr j)).more s
    obtain ⟨_,t,r⟩ := ih l safe
    exact ⟨_,(s.seq t).pad (by rw [List.length_cons,add_mul,one_mul,add_comm]),r⟩

/-- A cubic upper bound on the overhead of each instruction, where `n` is
the bit length of one register component. -/
theorem cubic (n : ℕ) : cost n ≤ 2048*(n+1)^3 := by
  unfold cost compareCost calcCost reduceCost stepCost
  nlinarith [Nat.zero_le (n^3)]

def gates (d a : ℕ) := a*(2048*(width d a + 2)^3)

theorem compile {v : X → I → ℚ} {f : X → ℝ} {d : ℕ} (h : Compiled v d a f)
    (data : ∀ i, Holds S (width d a+1) (fun x => v x i)) :
    Makes S (gates d a) (fun T => ∃ q : X → ℚ, (∀ x, (q x:ℝ) = f x) ∧
      Holds T (width d a+1) q) := by
  obtain ⟨p,le,hp⟩ := h
  have l : Loaded S (width d a) v (fun _ => []) := by
    rintro (i|i)
    · exact data i
    · exact zero _ _
  obtain ⟨_,s,r⟩ := simulate p.body l (fun x => (hp x).2)
  exact ⟨_,s.pad (Nat.mul_le_mul le (cubic _)),_,fun x => (hp x).1,r p.out⟩

end DNF.Boolean

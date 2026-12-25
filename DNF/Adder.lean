import DNF.Boolean

/-! Ripple carry, borrow, comparison and shift-and-add multiplication. -/
noncomputable section
open Classical
namespace DNF.Boolean
variable {X : Type} {S : Wires X} {n m : ℕ} {u v : Num X} {p : X → Prop}

def flag (p : X → Prop) : Num X := fun x => if p x then 1 else 0

theorem addCarry (h : Has S n u) (k : Has S n v) (b : Bit S p) :
    Makes S (2*n) (fun T => Has T (n+1) (fun x => u x + v x + flag p x)) := by
  induction n generalizing S u v p with
  | zero =>
    rw [h.empty,k.empty]
    refine ⟨_,.nil,join ?_ ?_⟩
    · convert b using 1
      funext x; by_cases hp : p x <;> simp [low,flag,hp]
    · convert Has.zero S 0 using 1
      funext x; by_cases hp : p x <;> simp [half,flag,hp]
  | succ n ih =>
    let carry := fun x => 2 ≤ u x % 2 + v x % 2 + flag p x
    let z := fun x => u x + v x + flag p x
    obtain ⟨T,s,c⟩ := gate (f := carry) h.first k.first b (by
      intro x y a b d
      unfold carry flag low at *
      rw [← d]; omega)
    obtain ⟨U,t,l⟩ := gate (f := low z) (h.first.more s) (k.first.more s) (b.more s) (by
      intro x y a b d
      unfold low z flag at *
      rw [← d]; omega)
    obtain ⟨V,w,r⟩ := ih (h.tail.more (s.seq t)) (k.tail.more (s.seq t)) (c.more t)
    refine ⟨_,((s.seq t).seq w).pad (by omega),pack ?_ (l.more w) r⟩
    intro x
    simp only [half,flag,carry]
    split_ifs <;> omega

theorem add (h : Has S n u) (k : Has S n v) :
    Makes S (2*n) (fun T => Has T (n+1) (fun x => u x+v x)) := by
  simpa [flag] using addCarry h k (fixed _ False)

theorem borrow (h : Has S n u) (k : Has S n v) (b : Bit S p) :
    Makes S (4*n) (fun T => Has T n (fun x => u x-v x-flag p x) ∧
      Bit T (fun x => u x < v x+flag p x)) := by
  induction n generalizing S u v p with
  | zero =>
    rw [h.empty,k.empty]
    refine ⟨_,.nil,?_,?_⟩
    · simpa using Has.zero S 0
    · convert b using 1
      funext x; by_cases hp : p x <;> simp [flag,hp]
  | succ n ih =>
    let br := fun x => u x % 2 < v x % 2 + flag p x
    let raw := fun x => (u x+v x+flag p x) % 2 = 1
    obtain ⟨T,s,c⟩ := gate (f := br) h.first k.first b (by
      intro x y a b d; unfold br flag low at *; rw [← d]; omega)
    obtain ⟨U,t,l⟩ := gate (f := raw) (h.first.more s) (k.first.more s) (b.more s) (by
      intro x y a b d; unfold raw flag low at *; rw [← d]; omega)
    obtain ⟨V,w,r,lt⟩ := ih (h.tail.more (s.seq t)) (k.tail.more (s.seq t)) (c.more t)
    have e : (fun x => half u x < half v x+flag br x) = (fun x => u x < v x+flag p x) := by
      funext x; apply propext; simp only [half,flag,br]; split_ifs <;> omega
    rw [e] at lt
    obtain ⟨W,f,g⟩ := gate (f := low (fun x => u x-v x-flag p x)) (l.more w) lt (fixed _ False)
      (by intro x y i j _; simp only [raw,low] at i j ⊢; omega)
    refine ⟨_,(((s.seq t).seq w).seq f).pad (by omega),pack ?_ g (r.more f),lt.more f⟩
    intro x; simp only [half,flag,br]; split_ifs <;> omega

theorem sub (h : Has S n u) (k : Has S n v) :
    Makes S (4*n) (fun T => Has T n (fun x => u x-v x) ∧ Bit T (fun x => u x < v x)) := by
  simpa [flag] using borrow h k (fixed _ False)

theorem isZero (h : Has S n u) :
    Makes S (4*n+1) (fun T => Bit T (fun x => u x = 0)) := by
  obtain ⟨_,s,_,lt⟩ := sub (Has.zero _ _) h
  obtain ⟨_,t,k⟩ := gate (f := fun x => u x = 0) lt lt lt (by intro x y a _ _; omega)
  exact ⟨_,s.seq t,k⟩

theorem mul (h : Has S n u) (k : Has S m v) :
    Makes S (3*n*(n+m)) (fun T => Has T (n+m) (fun x => u x*v x)) := by
  induction n generalizing u with
  | zero =>
    rw [h.empty]
    simpa using (show Makes S 0 (fun T => Has T m (fun _ => 0)) from ⟨_,.nil,Has.zero _ _⟩)
  | succ n ih =>
    obtain ⟨T,s,w⟩ := ih h.tail
    obtain ⟨U,t,j⟩ := mux (h.first.more s) (k.more s) (Has.zero _ _)
    obtain ⟨V,a,r⟩ := add (w.double.more t) (j.up (by omega))
    have e : (fun x => 2*(half u x*v x)+(if low u x then v x else 0)) =
        (fun x => u x*v x) := by
      funext x; unfold low half
      split
      · conv_rhs => rw [show u x = 2*(u x/2)+1 by omega]
        ring
      · conv_rhs => rw [show u x = 2*(u x/2) by omega]
        ring
    rw [e] at r
    refine ⟨_,((s.seq t).seq a).pad (by nlinarith),r.size fun x => ?_⟩
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (h.bound x) (k.bound x)

end DNF.Boolean

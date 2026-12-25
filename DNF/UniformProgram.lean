import DNF.UniformBatch

/-! Instantiate the batch construction with the two Cartesian schedules.
All loop lengths are derived from the public integers and rationals.
The inequalities in `Budget` are used only for the running-time proof. -/
namespace DNF.Uniform
open Run Restriction
variable {X : Domain} {n b m J N k l L B R : X → ℕ} {e : X → Engine}

def EngineData (X : Domain) (n : X → ℕ) (e : X → Engine) (R : X → ℕ) :=
  Poly X R → (∀ x, ((e x).plan (n x)).candidates ≤ R x) →
    (∀ x, ((e x).plan (n x)).length ≤ R x) → (∀ x, (e x).slots ≤ R x) →
    (∀ x, 2^(e x).slots ≤ R x) →
    LineData X (fun x => (e x).lines (n x)) (fun x => Emit.engine (n x) (e x))

theorem tests (s : Count X n) (d : Num X k) (u : Count X l) :
    EngineData X n (fun x => .tests (k x) (l x)) R := by
  intro p c a t r
  have y := d.count (p.mono t)
  exact localLine ⟨s,y,y.word.count (p.mono r)⟩ u (p.mono c) (p.mono a)

theorem parities (s : Count X n) (d : Num X k) (u : Count X l) :
    EngineData X n (fun x => .parities (k x) (l x)) R :=
  fun p c a _ _ => parityLine s d u (p.mono c) (p.mono a)

def Rooms (X : Domain) (n b m R : X → ℕ) (e : X → Engine) :=
  ∀ x, Traversal.Room (n x) (b x) (m x) (e x).slots (R x) ((e x).plan (n x))

theorem EngineData.grids (d : EngineData X n e R) (s : Count X R) (a : Num X b)
    (z : Num X m) (h : Rooms X n b m R e) :
    GridData X (fun x => (e x).lines (n x)) (fun x => Emit.engine (n x) (e x)) b m := by
  refine ⟨d s.bound (fun x => (h x).candidates) (fun x => (h x).length)
    (fun x => (h x).slots) (fun x => (h x).rows),
    a.count (s.bound.mono fun x => (h x).directions),
    (z.pow (.const 2)).count (s.bound.mono fun x => (h x).padding),?_,?_⟩
  · exact s.bound.mono fun x => (Emit.room (h x)).cells
  exact fun x => (Emit.room (h x)).positive

theorem trialBounds {G K : X → ℕ} (s : Count X R)
    (h : ∀ x, Traversal.grids (n x) (b x) (m x) (J x) (N x) (G x) (K x) (e x) ≤ R x^49)
    (a : Num X J) (z : Num X N) (p : ∀ x, NeZero (J x)) : Count X J ∧ Count X N := by
  have q := (s.bound.pow 49).mono (b := fun x => J x*(N x+1)+1)
    fun x => (Emit.grid_calls ..).trans (h x)
  exact ⟨a.count (q.mono fun _ => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_succ _)),z.count (q.mono fun _ => (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans (Nat.le_succ _)))⟩

theorem one (s : Count X R) (hr : ∀ x, 4 ≤ R x) (d : EngineData X n e R)
    (a : Num X b) (z : Num X m) (c : Num X J) (y : Num X N)
    (valid : ∀ x, (Program.one (e x) (b x) (m x) (J x) (N x)).Valid)
    (h : ∀ x, Program.Budget (n x) (R x) (.one (e x) (b x) (m x) (J x) (N x))) :
    Trains X (fun x => Program.execute (n x) (.one (e x) (b x) (m x) (J x) (N x))) := by
  letI : ∀ x, NeZero (b x) := fun x => (valid x).1
  letI : ∀ x, NeZero (J x) := fun x => (valid x).2
  have room : Rooms X n b m R e := fun x => (h x).space
  have o := d.grids s a z room
  obtain ⟨j,u⟩ := trialBounds (n := n) (e := e) (b := b) (m := m)
    (G := fun _ => 1) (K := fun _ => 1) s (fun x => (h x).scans) c y (fun _ => inferInstance)
  have batch : Batch X J (fun _ => 1) N
      (fun x => ((e x).lines (n x)).run.locate (b := b x) (m := m x)) :=
    ⟨o.dim,o.seed,o.positions,j,.const 1,u,o.locate⟩
  simp only [Program.execute,single,positive_eq]
  refine batch.train (C := fun x => Fin (J x))
    (f := fun x t y i => Run.classify ∘ ((e x).lines (n x)).run.grid (t i) (y i))
    (e := fun x t y i => Emit.classify (Emit.grid _ (Emit.engine (n x) (e x))
      (t i) (Emit.column (((e x).lines (n x)).run.locate (t i)) (y i)) (Emit.load .input)))
    j s hr ?_ ?_
  · intro x
    letI : Fact (4 ≤ R x) := ⟨hr x⟩
    exact Emit.one_ok (Emit.engine_ok (room x)) (Emit.room (room x)) (room x).dimension _
  intro Y r t y ct cy Z q i ci
  let v := r.comp q
  have w := s.prec.onMap v
  have g := o.onMap v
  exact (Build.lit 0).gate w .le (g.grid w
    ((ct.onMap q).get g.seed (ci.index (j.onMap v)))
    ((batch.onMap v).column w (ct.onMap q) (cy.onMap q) ci) (Series.load .input g.dim))

set_option maxHeartbeats 900000 in
theorem several (s : Count X R) (hr : ∀ x, 4 ≤ R x) (d : EngineData X n e R)
    (a : Num X b) (z : Num X m) (l : Num X L) (den : Num X B) (c : Num X J) (y : Num X N)
    (valid : ∀ x, (Program.several (e x) (b x) (m x) (L x) (B x) (J x) (N x)).Valid)
    (h : ∀ x, Program.Budget (n x) (R x)
      (.several (e x) (b x) (m x) (L x) (B x) (J x) (N x))) :
    Trains X (fun x => Program.execute (n x)
      (.several (e x) (b x) (m x) (L x) (B x) (J x) (N x))) := by
  letI : ∀ x, NeZero (b x) := fun x => (valid x).1
  letI : ∀ x, NeZero (m x) := fun x => (valid x).2.1
  letI : ∀ x, NeZero (L x) := fun x => (valid x).2.2.1
  letI : ∀ x, NeZero (B x) := fun x => (valid x).2.2.2.1
  letI : ∀ x, NeZero (J x) := fun x => (valid x).2.2.2.2
  have room : Rooms X n b m R e := fun x => (h x).space.1
  have o := d.grids s a z room
  obtain ⟨j,u⟩ := trialBounds (n := n) (e := e) (b := b) (m := m)
    (G := fun x => L x^2) (K := fun x => L x^2) s (fun x => (h x).scans) c y
    (fun _ => inferInstance)
  have len := l.count (s.bound.mono fun x =>
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (h x).space.2.1)
  have batch : Batch X J (fun x => L x^2) N
      (fun x => pointsAt ((e x).lines (n x)).run (b := b x) (m := m x) (L := L x) (B := B x)) :=
    ⟨o.dim,o.sequence len den,(len.pow 2).mul o.positions,j,len.pow 2,u,o.points len den⟩
  simp only [Program.execute,multi,positive_eq]
  refine batch.train (C := fun x => Fin (J x))
    (f := fun x t y i => Run.rounded ((e x).lines (n x)).run (t i) (y i))
    (e := fun x t y i => Emit.rounded _ (Emit.engine (n x) (e x))
      (t i) (Emit.column (pointsAt ((e x).lines (n x)).run (t i)) (y i)))
    j s hr ?_ ?_
  · intro x
    letI : Fact (4 ≤ R x) := ⟨hr x⟩
    exact Emit.several_ok (Emit.engine_ok (room x)) (Emit.room (room x)) (room x).dimension
      (h x).space.2.1 (h x).space.2.2 _
  intro Y r t y ct cy Z q i ci
  let v := r.comp q
  have w := s.prec.onMap v
  have g := o.onMap v
  exact g.rounded w (len.onMap v) (den.onMap v)
    ((ct.onMap q).get (batch.seeds.onMap v) (ci.index (j.onMap v)))
    ((batch.onMap v).column w (ct.onMap q) (cy.onMap q) ci)
end DNF.Uniform

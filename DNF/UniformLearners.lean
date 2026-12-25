import DNF.UniformPublic
import DNF.UniformProgram
import DNF.UniformBranch

/-! Uniform training under the same public allowances as `Verified`.
There is no running-time premise about any algorithm. `Poly` here is
only a comparison between the explicit allowance and the domain scale. -/
namespace DNF.Uniform
open Run Cost
variable {X : Domain} {n s d w D m : X → ℕ} {W ε δ : X → ℚ}

structure Rates (X : Domain) (ε δ : X → ℚ) : Prop where
  err : Ratio X ε
  conf : Ratio X δ
  pos : ∀ x, 0 < (ε x:ℝ)
  unit : ∀ x, (ε x:ℝ) ≤ 1
  tail : ∀ x, 0 < (δ x:ℝ)

theorem Rates.onMap {Y : Domain} (h : Rates X ε δ) (r : Map Y X) :
    Rates Y (fun y => ε (r y)) (fun y => δ (r y)) :=
  ⟨h.err.onMap r,h.conf.onMap r,fun _ => h.pos _,fun _ => h.unit _,fun _ => h.tail _⟩

theorem agnostic (a : Count X n) (h : Count X d) (b : Num X w) (hw : ∀ x, 2 ≤ w x)
    (z : Rates X ε δ)
    (p : Poly X (fun x => allowance (n x) (agnE (d x) (w x) (ε x)) (δ x))) :
    Trains X (fun x => Program.execute (n x) (Program.agnostic (d x) (w x) (ε x) (δ x))) := by
  have u := h.accuracy b z.err
  have k := b.width.length u
  have dirs := h.blocks b
  have v : Num X (fun x => agnE (d x) (w x) (ε x)) :=
    (dirs.charge u k).eq fun x => by rw [Schedule.accuracy_eq,Schedule.blocks_eq]; rfl
  have c := Num.capacity a v z.conf p
  have y := z.err.div (Ratio.const 2)
  have j := (y.div (Ratio.const 5)).repeats z.conf
  exact several c (fun _ => Fact.out) (tests a k u.lineBits) dirs u.lineBits.word
    z.err.scale u.lineBits.denom j (y.validate z.conf j)
    (fun _ => Program.valid_agnostic ..)
    (fun x => Program.agnostic_bound _ _ (hw x) (z.pos x) (z.tail x))

theorem trade (a : Count X n) (b : Num X m) (h : Count X d) (g : Count X D)
    (hd : ∀ x, 2 ≤ D x) (v : Ratio X W) (hw : ∀ x, 1 ≤ (W x:ℝ)) (z : Rates X ε δ)
    (p : Poly X (fun x => allowance (n x) (tradeE (m x) (d x) (D x) (W x) (ε x)) (δ x))) :
    Trains X (fun x => Program.execute (n x)
      (Program.trade (m x) (d x) (D x) (W x) (ε x) (δ x))) := by
  have u := b.level h g v z.err
  have k := g.length u
  have dirs := b.directions h g
  have cost : Num X (fun x => tradeE (m x) (d x) (D x) (W x) (ε x)) :=
    (dirs.charge u k).eq fun x => by rw [Schedule.level_eq,Schedule.count_eq]; rfl
  have c := Num.capacity a cost z.conf p
  have j := z.conf.trials
  exact one c (fun _ => Fact.out) (tests a k u.lineBits) dirs u.lineBits.word j
    (z.err.validate z.conf j) (fun _ => Program.valid_trade ..)
    (fun x => Program.trade_bound _ _ _ (hd x) (hw x) (z.pos x) (z.unit x) (z.tail x))

noncomputable def sparseE (m d D : ℕ) (W ε : ℝ) :=
  let u := Sparse.accuracy m d D W ε
  charge (Threshold.blocks m d D) u (Sparse.limit D u)

theorem sparse (a : Count X n) (b : Num X m) (h : Count X d) (g : Count X D)
    (hd : ∀ x, 2 ≤ D x) (v : Ratio X W) (hw : ∀ x, 1 ≤ (W x:ℝ)) (z : Rates X ε δ)
    (p : Poly X (fun x => allowance (n x) (sparseE (m x) (d x) (D x) (W x) (ε x)) (δ x))) :
    Trains X (fun x => Program.execute (n x)
      (Program.sparse (m x) (d x) (D x) (W x) (ε x) (δ x))) := by
  have u := g.sparseU (b.level h g v z.err)
  have k := g.sparseK u
  have dirs := b.directions h g
  have cost : Num X (fun x => sparseE (m x) (d x) (D x) (W x) (ε x)) :=
    (dirs.charge u k).eq fun x => by rw [Schedule.level_eq,Schedule.count_eq]; rfl
  have c := Num.capacity a cost z.conf p
  have j := z.conf.trials
  exact one c (fun _ => Fact.out) (tests a k u.lineBits) dirs u.lineBits.word j
    (z.err.validate z.conf j) (fun _ => Program.valid_sparse ..)
    (fun x => Program.sparse_bound _ _ _ (hd x) (hw x) (z.pos x) (z.unit x) (z.tail x))

noncomputable def fastE (m d : ℕ) (W ε : ℝ) :=
  let b := Threshold.beta m (d+1)
  b*Threshold.precision b d W ε

theorem threshold (a : Count X n) (b : Num X m) (h : Count X d)
    (v : Ratio X W) (hw : ∀ x, 1 ≤ (W x:ℝ)) (z : Rates X ε δ)
    (p : Poly X (fun x => allowance (n x) (fastE (m x) (d x) (W x) (ε x)) (δ x))) :
    Trains X (fun x => Program.execute (n x)
      (Program.threshold (m x) (d x) (W x) (ε x) (δ x))) := by
  have dirs := b.beta h.succ
  have u := dirs.precision h v z.err
  have cost : Num X (fun x => fastE (m x) (d x) (W x) (ε x)) :=
    (dirs.mul u.big).eq fun x => by rw [Schedule.precision_eq,Schedule.beta_eq]; rfl
  have c := Num.capacity a cost z.conf p
  have j := z.conf.trials
  exact one c (fun _ => Fact.out) (parities a u.big u) dirs u.word j
    (z.err.validate z.conf j) (fun _ => Program.valid_threshold ..)
    (fun x => Program.threshold_bound _ _ _ (hw x) (z.pos x) (z.unit x) (z.tail x))

noncomputable def mainE (s d : ℕ) (ε : ℝ) :=
  let c := Realizable.costs s d ε
  min c.1 c.2

theorem realizable (a : Count X n) (b : Num X s) (h : Count X d) (z : Rates X ε δ)
    (p : Poly X (fun x => allowance (n x) (mainE (s x) (d x) (ε x)) (δ x))) :
    Trains X (fun x => Program.execute (n x)
      (Program.realizable (s x) (d x) (ε x) (δ x))) := by
  have hw (x : X) : 1 ≤ ((2*s x+3:ℚ):ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) (s x)]
  have m := b.positions h.succ.succ
  apply Trains.cases (b.branch h z.err) a
  · intro Y r e
    simp only [Program.realizable,if_pos (e _)]
    apply trade (a.onMap r) (m.onMap r) (h.onMap r) (m.depth.big.width.onMap r)
      (fun _ => le_max_left _ _) (b.weight.onMap r) (fun _ => hw _) (z.onMap r)
    apply (p.onMap r).mono
    intro y
    have l := e y
    rw [Schedule.costs_eq] at l
    rw [mainE,min_eq_left l]
    push_cast; exact le_rfl
  intro Y r e
  simp only [Program.realizable,if_neg (e _)]
  apply threshold (a.onMap r) (m.onMap r) (h.onMap r) (b.weight.onMap r) (fun _ => hw _) (z.onMap r)
  apply (p.onMap r).mono
  intro y
  have l := e y
  rw [Schedule.costs_eq] at l
  rw [mainE,min_eq_right (le_of_not_ge l)]
  push_cast; exact le_rfl
end DNF.Uniform

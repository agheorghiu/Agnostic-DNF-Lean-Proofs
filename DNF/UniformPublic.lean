import DNF.UniformRatio

/-! Public schedule arithmetic. Exponents may be compared as binary
integers even when the corresponding plans are too large to allocate.
Only a selected exponent is used as a loop count. -/
namespace DNF.Uniform
open Schedule
variable {X : Domain} {n s w d m D b u k E : X → ℕ} {W ε δ : X → ℚ}

theorem Num.positions (a : Num X s) (h : Count X d) :
    Num X (fun x => Circuit.positions (s x) (d x)) :=
  ((Num.const 8).mul h.big.succ).mul (a.succ.pow (.const 2))
theorem Num.depth (a : Num X m) : Count X (fun x => Switch.residualDepth (m x)) :=
  ((Num.const 2).mul a).clog
theorem Num.width (a : Num X w) : Count X (fun x => Params.width (w x)) :=
  (Count.const 2).max (a.log.div (.const 288))
theorem Num.thin (a : Num X w) : Num X (fun x => Schedule.thin (w x)) :=
  ((Ratio.const 512).mul (.cast a)).up
theorem Num.shrink (a : Num X w) (c : Num X D) :
    Num X (fun x => Schedule.shrink (w x) (D x)) :=
  (((Ratio.const 64).mul (.cast a)).div (.cast c)).up
theorem Ratio.scale (h : Ratio X ε) : Num X (fun x => Schedule.scale (ε x)) :=
  ((Ratio.const 16).div h).up
theorem Num.U (s' : Num X s) (h : Ratio X ε) :
    Count X (fun x => Schedule.U (s x) (ε x)) :=
  (((Ratio.const 2).mul (.cast s')).div h).bits
theorem Count.wide (h : Count X d) (a : Count X u) :
    Count X (fun x => Agnostic.wide (d x) (u x)) :=
  ((Count.const 1024).mul (h.succ.pow 2)).mul a.succ
theorem Count.blocks (h : Count X d) (a : Num X w) :
    Num X (fun x => Schedule.blocks (d x) (w x)) :=
  (a.thin.pow h).mul (a.shrink a.width.big)
theorem Count.accuracy (h : Count X d) (a : Num X w) (e : Ratio X ε) :
    Count X (fun x => Schedule.accuracy (d x) (w x) (ε x)) :=
  ((Count.const 64).mul a.width).max
    (((Ratio.const 64).mul (.cast (h.blocks a))).mul ((Ratio.cast e.scale).pow (.const 3))).bits
theorem Num.beta (a : Num X m) (h : Count X d) :
    Num X (fun x => Schedule.beta (m x) (d x)) :=
  (Num.const (Schedule.thin 1)).mul (a.depth.big.thin.pow h)
theorem Num.directions (a : Num X m) (h : Count X d) (g : Count X D) :
    Num X (fun x => Schedule.count (m x) (d x) (D x)) :=
  (a.beta h).mul (a.depth.big.shrink g.big)
theorem Num.level (a : Num X m) (h : Count X d) (g : Count X D) (z : Ratio X W)
    (e : Ratio X ε) : Count X (fun x => Schedule.level (m x) (d x) (D x) (W x) (ε x)) :=
  ((Count.const 64).mul g).max
    (((((Ratio.const 256).mul (.cast (a.directions h g))).mul (((Ratio.const 2).mul z).mul
      (((Ratio.const 1).add ((Ratio.const 4).mul (.cast a))).pow h.succ))).div e).bits)
theorem Num.precision (a : Num X b) (h : Count X d) (z : Ratio X W) (e : Ratio X ε) :
    Count X (fun x => Schedule.precision (b x) (d x) (W x) (ε x)) :=
  (((((Ratio.const 128).mul (.cast a)).mul
    ((Ratio.const 60).mul ((Ratio.const 2).pow h.succ))).mul z).div e).bits
theorem Count.sparseU (a : Count X D) (h : Count X u) :
    Count X (fun x => Max.max (1024*D x^2) (u x)) :=
  ((Count.const 1024).mul (a.pow 2)).max h
theorem Count.sparseK (a : Count X D) (h : Count X u) :
    Num X (fun x => Sparse.limit (D x) (u x)) :=
  (((Num.const 128).mul (a.pow 3).big).mul
    ((((Num.const 16).mul a.big).pow (.const 8)).pow (a.sub (.const 1)))).mul h.big
theorem Count.length (a : Count X D) (h : Count X u) :
    Num X (fun x => Description.lengthBound (D x) (u x)) :=
  ((Num.const 2).pow ((Count.const 36).mul a)).mul h.big
theorem Count.lineBits (h : Count X u) : Count X (fun x => 3*u x+1) :=
  ((Count.const 3).mul h).succ
theorem Num.charge (a : Num X b) (h : Count X u) (f : Num X k) :
    Num X (fun x => Cost.charge (b x) (u x) (k x)) :=
  (a.mul h.big).add (f.mul ((Num.const 2).mul f).clog.big)
theorem Num.weight (a : Num X s) : Ratio X (fun x => 2*(s x:ℚ)+3) :=
  ((Ratio.const 2).mul (.cast a)).add (.const 3)
theorem Num.branch (a : Num X s) (h : Count X d) (e : Ratio X ε) :
    Test X (fun x => (Schedule.costs (s x) (d x) (ε x)).1 ≤
      (Schedule.costs (s x) (d x) (ε x)).2) := by
  have m := a.positions h.succ.succ
  have g := m.depth.big.width
  have y := m.level h g a.weight e
  have b := m.beta h.succ
  exact ((m.directions h g).charge y (g.length y)).le (b.mul (b.precision h a.weight e).big)

theorem Ratio.conf (h : Ratio X δ) : Count X (fun x => Cost.conf (δ x)) := by
  apply ((Ratio.const 1).div h).bits.big.lg.eq
  intro x; rw [Schedule.bits_eq]; push_cast; rfl
theorem Num.dim (h : Num X n) : Count X (fun x => Cost.dim (n x)) := h.digits.succ

theorem limit (n E : ℕ) (δ : ℝ) : Arithmetic.bound n E δ ≤ Cost.allowance n E δ :=
  (Cost.pow2 (show 240*E+16*Cost.dim n+Cost.conf δ ≤
    512*(240*E+16*Cost.dim n+Cost.conf δ)+64 by omega)).trans (Cost.envelope n E δ)

theorem Num.capacity (a : Count X n) (h : Num X E) (z : Ratio X δ)
    (p : Poly X (fun x => Cost.allowance (n x) (E x) (δ x))) :
    Count X (fun x => Arithmetic.bound (n x) (E x) (δ x)) := by
  have b := p.mono (fun x => limit (n x) (E x) (δ x))
  have c := (((Num.const 240).mul h).add ((Num.const 16).mul a.big.dim.big)).add z.conf.big
  exact ((Num.const 2).pow (c.count (b.mono fun _ => Nat.lt_two_pow_self.le))).count b

set_option exponentiation.threshold 30720 in
theorem parityLimit (n r : ℕ) (ε δ : ℚ) :
    Parity.base n r ε δ ≤ Schedule.properLimit n r ε δ := by
  rw [Schedule.properLimit_eq]
  have h := Nat.pow_le_pow_left (Cost.parity_factor r (Cost.expand n) ε δ) 30720
  rw [← pow_mul] at h
  unfold Parity.base
  exact (Cost.pow2 (by omega)).trans (h.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
end DNF.Uniform

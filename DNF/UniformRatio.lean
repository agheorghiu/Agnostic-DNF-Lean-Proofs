import DNF.UniformNum

/-! Nonnegative public parameters are represented by pairs of binary
integers. Reduction is unnecessary here. Division by zero has Lean's
value zero; in particular the program does not depend on proof inputs. -/
namespace DNF.Uniform
variable {X Y : Domain} {n m : X → ℕ} {q r : X → ℚ}

def Ratio (X : Domain) (q : X → ℚ) :=
  ∃ a b : X → ℕ, Num X a ∧ Num X b ∧ (∀ x, 0 < b x) ∧ ∀ x, q x = (a x:ℚ)/b x

namespace Ratio
theorem onMap (h : Ratio X q) (f : Map Y X) : Ratio Y (fun y => q (f y)) := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  exact ⟨_,_,c.onMap f,d.onMap f,fun _ => e _,fun _ => g _⟩
theorem cast (h : Num X n) : Ratio X (fun x => (n x:ℚ)) :=
  ⟨_,_,h,.const 1,fun _ => by decide,by simp⟩
theorem nat (n : ℕ) : Ratio X (fun _ => (n:ℚ)) := cast (.const _)
theorem const (a : ℚ) (h : 0 ≤ a := by norm_num) : Ratio X (fun _ => a) := by
  refine ⟨_,_,.const a.num.toNat,.const a.den,fun _ => a.den_pos,fun _ => ?_⟩
  have hn : 0 ≤ a.num := Rat.num_nonneg.mpr h
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Rat.num_div_den]
theorem add (h : Ratio X q) (g : Ratio X r) : Ratio X (fun x => q x+r x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨i,j,k,l,u,v⟩ := g
  refine ⟨_,_,(c.mul l).add (k.mul d),d.mul l,fun x => Nat.mul_pos (e _) (u _),fun x => ?_⟩
  dsimp only; rw [f,v]; push_cast
  have hb : (b x:ℚ) ≠ 0 := by exact_mod_cast (e x).ne'
  have hj : (j x:ℚ) ≠ 0 := by exact_mod_cast (u x).ne'
  field_simp
theorem mul (h : Ratio X q) (g : Ratio X r) : Ratio X (fun x => q x*r x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨i,j,k,l,u,v⟩ := g
  refine ⟨_,_,c.mul k,d.mul l,fun _ => Nat.mul_pos (e _) (u _),fun x => ?_⟩
  dsimp only; rw [f,v,div_mul_div_comm]; push_cast; rfl
theorem inv (h : Ratio X q) : Ratio X (fun x => (q x)⁻¹) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have t := c.equal (.const 0)
  refine ⟨_,_,t.select (.const 0) d,t.select (.const 1) c,fun x => ?_,fun x => ?_⟩
  · split <;> omega
  dsimp only; rw [f]; split
  · rename_i h; simp [h]
  · rw [inv_div]
theorem div (h : Ratio X q) (g : Ratio X r) : Ratio X (fun x => q x/r x) := by
  simp only [div_eq_mul_inv]; exact h.mul g.inv
theorem pow (h : Ratio X q) (g : Count X n) : Ratio X (fun x => q x^n x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨_,_,c.pow g,d.pow g,fun x => pow_pos (e _) _,fun x => ?_⟩
  dsimp only; rw [f,div_pow]; push_cast; rfl
theorem sq (h : Ratio X q) : Ratio X (fun x => q x^2) := h.pow (.const 2)
theorem ceil (h : Ratio X q) : Num X (fun x => ⌈q x⌉₊) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  apply (((c.add d).sub (.const 1)).div d).eq
  intro x; rw [f]
  have hb := e x
  have p : (0:ℚ) < b x := by exact_mod_cast hb
  apply eq_of_forall_ge_iff; intro m
  rw [Nat.ceil_le,div_le_iff₀ p,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb,Nat.succ_mul]
  norm_cast
  omega
theorem bits (h : Ratio X q) : Count X (fun x => Schedule.bits (q x)) := h.ceil.clog
theorem up (h : Ratio X q) : Num X (fun x => Schedule.up (q x)) := (Num.const 2).pow h.bits
theorem rounds (h : Ratio X q) : Num X (fun x => Schedule.rounds (q x)) :=
  ((Ratio.const 2).div h.sq).ceil.succ
theorem slack (h : Ratio X q) (g : Ratio X r) : Ratio X (fun x => Schedule.slack (q x) (r x)) :=
  g.div ((Ratio.const 2).mul (cast h.rounds))
theorem checks (h : Ratio X q) (g : Ratio X r) (t : Num X n) :
    Num X (fun x => Schedule.checks (q x) (r x) (n x)) :=
  ((cast ((((Ratio.const 2).mul (cast t)).div g).bits.big)).div
    ((Ratio.const 2).mul (h.div (Ratio.const 8)).sq)).ceil.succ
theorem validate (h : Ratio X q) (g : Ratio X r) (t : Num X n) :
    Num X (fun x => Schedule.validate (q x) (r x) (n x)) :=
  ((Ratio.const 2).mul h).checks (g.div (Ratio.const 2)) t
theorem repeats (h : Ratio X q) (g : Ratio X r) :
    Num X (fun x => Schedule.repeats (q x) (r x)) :=
  ((cast (((Ratio.const 2).div g).bits.big)).div h).ceil.succ
theorem trials (g : Ratio X r) : Num X (fun x => Schedule.trials (r x)) :=
  (Ratio.const (3/4)).repeats g
theorem searches (h : Ratio X q) (g : Ratio X r) :
    Count X (fun x => Schedule.searches (q x) (r x)) :=
  ((Ratio.const 1).div (g.mul h.sq)).bits
end Ratio

theorem Num.bins (h : Num X n) : Num X (fun x => Bucket.bins (n x)) :=
  (Num.const 2).pow (((Num.const 16).mul (h.pow (.const 2))).succ.clog)
theorem Num.digits (h : Num X n) : Count X (fun x => Bucket.bits (n x)) :=
  ((Num.const 2).add h).clog
theorem Num.shifts (h : Num X n) (g : Num X m) :
    Num X (fun x => Schedule.shifts (n x) (m x)) := (g.bins.mul h.digits.succ.big).succ
theorem Num.rank (h : Num X n) (g : Num X m) (e : Ratio X q) :
    Count X (fun x => Schedule.rank (n x) (m x) (q x)) :=
  (((Ratio.const 64).mul (.cast (h.shifts g))).div e.sq).bits
theorem Count.batch (h : Count X n) (g : Count X m) :
    Count X (fun x => Local.batch (n x) (m x)) := g.div h.big.lg.big
theorem Count.colors (h : Count X n) : Num X (fun x => Local.colors (n x)) :=
  (Num.const 2).mul ((Num.const 2).pow h.big.lg)
theorem Count.denom (h : Count X n) : Num X (fun x => Local.denom (n x)) :=
  (Num.const 4).mul (((Num.const 2).pow h).pow (.const 2))
theorem Count.tol (h : Count X n) : Ratio X (fun x => Schedule.tol (n x)) :=
  (Ratio.const 1).div ((Ratio.const 2).pow h)
theorem Count.step (h : Count X n) : Ratio X (fun x => Schedule.step (n x)) :=
  (Ratio.const 1).div (.cast h.denom)
theorem Count.cut (h : Count X n) : Ratio X (fun x => Schedule.cut (n x)) :=
  h.step.div (Ratio.const 2)
theorem Count.tries (h : Count X n) (g : Count X m) :
    Num X (fun x => Schedule.tries (n x) (m x)) := by
  have t := h.batch g
  have c := ((Ratio.const 1).div ((Ratio.const 2).mul ((Ratio.cast h.colors).pow t))).mul
    (g.cut.sq.div (Ratio.const 2))
  have l := ((((Ratio.cast h.big).add (Ratio.const 1)).pow t).div (g.step.slack g.tol)).bits
  exact ((Ratio.cast l.big).div c).ceil.succ
end DNF.Uniform

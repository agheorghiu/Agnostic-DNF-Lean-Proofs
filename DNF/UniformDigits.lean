import DNF.UniformChip

/-! Generate the ripple circuits by a loop on the public width. This
also supplies the addition needed for the machine's own loop bounds. -/
namespace DNF.Uniform
open Data Hardware Chip
variable {X Y : Domain} {n m : X → ℕ} {P Q : Port}

theorem Generates.loop (hn : Count X n) (v : X → ℕ → Chip P Q)
    (init : Generates X (fun x => v x 0))
    (step : ∀ {Y} (r : Map Y X) (j : Y → ℕ), Count Y j →
      Generates Y (fun y => v (r y) (j y)) → Generates Y (fun y => v (r y) (j y+1))) :
    Generates X (fun x => v x (n x)) :=
  Fast.loop hn (fun x i => image (v x i)) init (fun r j t _ => step r j t)

namespace Count
theorem plusChip (h : Count X n) : Generates X (fun x => plus (n x)) := by
  apply Generates.loop h (fun _ => plus) (.const _)
  intro Y r j _ prev
  simp only [plus]
  exact ((Generates.const _).fork ((Generates.const _).pipe prev)).pipe (.const _)
theorem adder (h : Count X n) : Generates X (fun x => add (n x)) :=
  (Generates.const _).pipe h.plusChip
theorem minusChip (h : Count X n) : Generates X (fun x => minus (n x)) := by
  apply Generates.loop h (fun _ => minus) (.const _)
  intro Y r j _ prev
  simp only [minus]
  exact ((Generates.const _).fork ((Generates.const _).pipe prev)).pipe (.const _)
theorem subtractor (h : Count X n) : Generates X (fun x => Chip.sub (n x)) :=
  (Generates.const _).pipe h.minusChip
theorem selectChip (h : Count X n) : Generates X (fun x => Chip.select (n x)) := by
  apply Generates.loop h (fun _ => Chip.select) (.const _)
  intro Y r j _ prev
  simp only [Chip.select]
  exact ((Generates.const _).fork ((Generates.const _).pipe prev)).pipe (.const _)
end Count

structure Num (X : Domain) (a : X → ℕ) : Prop where
  code : Fast X (fun x => num (a x))
  bits : Poly X (fun x => Cost.lg (a x))

theorem Count.big (h : Count X n) : Num X n :=
  ⟨h.code,h.bound.mono fun _ => Cost.lg_le _⟩

theorem digits (a : ℕ) : a < 2^Cost.lg a := Cost.top (a+1)

namespace Num
theorem const (i : ℕ) : Num X (fun _ => i) := (Count.const _).big
theorem onMap (h : Num X n) (r : Map Y X) : Num Y (fun y => n (r y)) :=
  ⟨h.code.onMap r,h.bits.onMap r⟩
theorem eq (h : Num X n) (e : ∀ x, n x = m x) : Num X m := funext e ▸ h
theorem count (h : Num X n) (b : Poly X n) : Count X n := ⟨h.code,b⟩
theorem lg (h : Num X n) : Count X (fun x => Cost.lg (n x)) :=
  ⟨h.code.op .length (h.bits.succ.pow 2),h.bits⟩
theorem bounded {v : X → ℕ} (h : Fast X (fun x => num (n x))) (g : Poly X v)
    (e : ∀ x, n x < 2^v x) : Num X n :=
  ⟨h,g.mono fun x => Cost.c2 (e x)⟩
theorem smaller (h : Num X n) (g : Fast X (fun x => num (m x))) (e : ∀ x, m x ≤ n x) :
    Num X m := bounded g h.bits fun x => (e x).trans_lt (digits _)
theorem push (h : Num X n) (b : Bool) : Num X (fun x => 2*n x + b.toNat) := by
  apply bounded (h.code.op (.push b) (.const 1)) h.bits.succ
  intro x; rw [pow_succ]; cases b <;> simp [Data.val] <;> have := digits (n x) <;> omega
theorem plusAt {w : X → ℕ} (h : Num X n) (g : Num X m) (t : Count X w)
    (a : ∀ x, n x < 2^w x) (b : ∀ x, m x < 2^w x) : Num X (fun x => n x + m x) := by
  have z := t.adder.run (((Poly.const 50).mul t.bound).add (.const 10) |>.mono fun _ =>
    size_add _) (w := fun x => (n x,m x)) (h.code.pair g.code)
  exact bounded (z.eq fun x => by rw [run_add (a x) (b x)]; rfl)
    t.bound.succ fun x => by rw [pow_succ]; have := a x; have := b x; omega
theorem succ (h : Num X n) : Num X (fun x => n x+1) :=
  h.plusAt (.const 1) (h.push true).lg (fun x => lt_of_le_of_lt (by simp; omega) (digits _))
    (fun _ => lt_of_le_of_lt (by simp) (digits _))
end Num

theorem Count.succ (h : Count X n) : Count X (fun x => n x+1) := h.big.succ.count h.bound.succ
theorem Count.add (h : Count X n) (g : Count X m) : Count X (fun x => n x+m x) := by
  refine ⟨Fast.loop g (fun x i => num (n x+i)) (by simpa using h.code) ?_,h.bound.add g.bound⟩
  intro Y r j t _ prev
  have e : Count Y (fun y => n (r y)+j y) := ⟨prev,(h.bound.onMap r).add t.bound⟩
  simpa only [Nat.add_assoc] using e.succ.code

namespace Num
theorem add (h : Num X n) (g : Num X m) : Num X (fun x => n x+m x) :=
  h.plusAt g (h.lg.add g.lg)
    (fun _ => (digits _).trans_le (Cost.pow2 (Nat.le_add_right _ _)))
    (fun _ => (digits _).trans_le (Cost.pow2 (Nat.le_add_left _ _)))

theorem diff (h : Num X n) (g : Num X m) :
    Fast X (fun x => pair (num (n x-m x)) (bit (decide (n x < m x)))) := by
  have w := h.lg.add g.lg
  have z := w.subtractor.run (((Poly.const 80).mul w.bound).add (.const 10) |>.mono fun _ =>
    size_sub _) (w := fun x => (n x,m x)) (h.code.pair g.code)
  apply z.eq; intro x
  rw [run_sub ((digits _).trans_le (Cost.pow2 (Nat.le_add_right _ _)))
    ((digits _).trans_le (Cost.pow2 (Nat.le_add_left _ _)))]
  rfl
theorem sub (h : Num X n) (g : Num X m) : Num X (fun x => n x-m x) :=
  h.smaller (h.diff g).fst fun _ => Nat.sub_le ..
end Num

theorem Count.sub (h : Count X n) (g : Num X m) : Count X (fun x => n x-m x) :=
  (h.big.sub g).count (h.bound.mono fun _ => Nat.sub_le ..)

end DNF.Uniform

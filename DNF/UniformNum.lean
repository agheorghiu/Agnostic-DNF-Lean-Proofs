import DNF.UniformArithmetic

/-! Binary arithmetic and branching as derived programs. In `Num`
only the bit length needs to be polynomial. In particular it is safe
to store an entire random tape as a number, but not to loop over it. -/
namespace DNF.Uniform
open Data Hardware
variable {X Y : Domain} {n m : X → ℕ} {p q : X → Prop} {z : X → Data}

open Classical in
noncomputable def truth (a : Prop) : Data := if a then num 1 else num 0
@[simp] theorem truth_yes (a : Prop) : (truth a).yes = true ↔ a := by
  by_cases h : a <;> simp [truth,h,yes]
theorem truth_bit (b : Bool) : truth (b = true) = bit b := by cases b <;> simp [truth,bit]
def Test (X : Domain) (p : X → Prop) := Fast X (fun x => truth (p x))
namespace Test
theorem onMap (h : Test X p) (r : Map Y X) : Test Y (fun y => p (r y)) := Fast.onMap h r
theorem iff (h : Test X p) (e : ∀ x, p x ↔ q x) : Test X q := (funext fun x => propext (e x)) ▸ h
theorem const (v : Prop) : Test X (fun _ => v) := Fast.const _
theorem cases (h : Test X p)
    (g : ∀ {Y} (r : Map Y X), (∀ y, p (r y)) → Fast Y (fun y => z (r y)))
    (k : ∀ {Y} (r : Map Y X), (∀ y, ¬p (r y)) → Fast Y (fun y => z (r y))) :
    Fast X z := Fast.cases h (fun _ => truth_yes _) g k
theorem cond (h : Test X p) [∀ x, Decidable (p x)] {a b : X → Data}
    (g : Fast X a) (k : Fast X b) : Fast X (fun x => if p x then a x else b x) :=
  (Fast.cond h g k).eq fun _ => if_congr (truth_yes _) rfl rfl
theorem bitCode {b : X → Bool} (h : Test X (fun x => b x = true)) :
    Fast X (fun x => bit (b x)) := Fast.eq h fun _ => truth_bit _
theorem ofBit {b : X → Bool} (h : Fast X (fun x => bit (b x))) :
    Test X (fun x => b x = true) := h.eq fun _ => (truth_bit _).symm
theorem not (h : Test X p) : Test X (fun x => ¬p x) := by
  classical
  exact (h.cond Fast.zero (Fast.lit 1)).eq fun x => by by_cases e : p x <;> simp [e,truth]
theorem and (h : Test X p) (g : Test X q) : Test X (fun x => p x ∧ q x) := by
  classical
  exact (h.cond g Fast.zero).eq fun x => by by_cases e : p x <;> simp [e,truth]
theorem or (h : Test X p) (g : Test X q) : Test X (fun x => p x ∨ q x) :=
  (h.not.and g.not).not.iff fun _ => by tauto
theorem imp (h : Test X p) (g : Test X q) : Test X (fun x => p x → q x) :=
  (h.not.or g).iff fun _ => by tauto
theorem same (h : Test X p) (g : Test X q) : Test X (fun x => p x ↔ q x) :=
  ((h.imp g).and (g.imp h)).iff fun _ => by tauto
theorem asNum (h : Test X p) [∀ x, Decidable (p x)] :
    Count X (fun x => if p x then 1 else 0) := by
  refine ⟨(h.cond (.lit 1) .zero).eq (fun x => by split <;> rfl),
    (Poly.const 1).mono fun x => by split <;> decide⟩
theorem select (h : Test X p) [∀ x, Decidable (p x)] (u : Num X n) (v : Num X m) :
    Num X (fun x => if p x then n x else m x) := by
  refine ⟨(h.cond u.code v.code).eq (fun x => by split <;> rfl),
    (u.bits.add v.bits).mono fun x => ?_⟩
  split <;> omega
end Test

namespace Num
theorem lt (h : Num X n) (g : Num X m) : Test X (fun x => n x < m x) :=
  Fast.eq (h.diff g).snd fun x => by
    change bit (decide _) = truth _
    by_cases e : n x < m x <;> simp [e,truth,bit]
theorem le (h : Num X n) (g : Num X m) : Test X (fun x => n x ≤ m x) :=
  (g.lt h).not.iff fun _ => not_lt
theorem equal (h : Num X n) (g : Num X m) : Test X (fun x => n x = m x) :=
  ((h.le g).and (g.le h)).iff fun _ => le_antisymm_iff.symm
theorem max (h : Num X n) (g : Num X m) : Num X (fun x => Max.max (n x) (m x)) :=
  ((h.le g).select g h).eq fun _ => (max_def ..).symm
theorem clog (h : Num X n) : Count X (fun x => Nat.clog 2 (n x)) := by
  have e (k : ℕ) : Nat.clog 2 k = Cost.lg (k-1) := by cases k <;> simp [Cost.lg]
  simp_rw [e]; exact (h.sub (.const 1)).lg
theorem log (h : Num X n) : Count X (fun x => Nat.log 2 (n x)) := by
  have e (a : ℕ) : Nat.log 2 a = Cost.lg a - 1 := by
    by_cases h : a = 0
    · simp [h,Cost.lg]
    have v := Cost.c2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a)
    have u := (Nat.lt_pow_iff_log_lt (by decide : 1 < 2) h).mp (digits a)
    change Cost.lg a ≤ Nat.log 2 a + 1 at v
    omega
  simp_rw [e]; exact h.lg.sub (.const 1)
theorem mul (h : Num X n) (g : Num X m) : Num X (fun x => n x * m x) := by
  have t := h.lg.multiplier g.lg
  have b := h.bits.mul ((Poly.const 100).mul (h.bits.add g.bits).succ)
  have z := t.run (b.succ.mono fun _ => Chip.size_multiply ..)
    (w := fun x => (n x,m x)) (h.code.pair g.code)
  exact bounded (z.eq fun x => by rw [Chip.run_multiply (digits _) (digits _)]; rfl)
    (h.bits.add g.bits) fun x => Nat.pow_add 2 (Cost.lg (n x)) (Cost.lg (m x)) ▸
      Nat.mul_lt_mul_of_lt_of_lt (digits (n x)) (digits (m x))

theorem quotrem (h : Num X n) (g : Num X m) :
    Fast X (fun x => pair (num (n x/m x)) (num (n x%m x))) := by
  apply (g.equal (.const 0)).cases
  · intro Y r hr
    exact (Fast.zero.pair (h.onMap r).code).eq fun y => by simp [hr y]
  intro Y r hr
  have l := h.onMap r
  have v := g.onMap r
  have b := (l.bits.mul ((Poly.const 400).mul v.bits.succ)).add (.const 3)
  have z := (l.lg.divider v.lg).run (b.mono fun _ => Chip.size_divide ..)
    (w := fun y => (n (r y),m (r y))) (l.code.pair v.code)
  exact z.eq fun y => by rw [Chip.run_divide (digits _) (digits _) (Nat.pos_of_ne_zero (hr y))]; rfl

theorem div (h : Num X n) (g : Num X m) : Num X (fun x => n x / m x) :=
  h.smaller (h.quotrem g).fst fun _ => Nat.div_le_self ..
theorem mod (h : Num X n) (g : Num X m) : Num X (fun x => n x % m x) :=
  h.smaller (h.quotrem g).snd fun _ => Nat.mod_le ..

theorem pow (h : Num X n) (g : Count X m) : Num X (fun x => n x ^ m x) := by
  have aux {Y} (r : Map Y X) {j : Y → ℕ} (a : Count Y j)
      (e : Fast Y (fun y => num (n (r y)^j y))) : Num Y (fun y => n (r y)^j y) := by
    apply bounded e (((h.bits.onMap r).mul a.bound).succ)
    intro y
    exact lt_of_le_of_lt (Cost.power (Cost.lg_bound _) _)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine bounded ?_ (h.bits.mul g.bound).succ ?_
  · apply Fast.loop g (fun x i => num (n x^i)) (by simp; exact .lit _)
    intro Y r j a _ prev
    exact ((aux r a prev).mul (h.onMap r)).code.eq fun _ => by rw [pow_succ]
  · intro x
    exact lt_of_le_of_lt (Cost.power (Cost.lg_bound _) _)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
theorem testBit (h : Num X n) (g : Count X m) :
    Test X (fun x => (n x).testBit (m x) = true) := by
  apply (((h.div ((Num.const 2).pow g)).mod (.const 2)).equal (.const 1)).iff
  intro x
  rw [Nat.testBit_to_div_mod,decide_eq_true_eq]
end Num

namespace Count
theorem mul (h : Count X n) (g : Count X m) : Count X (fun x => n x * m x) :=
  (h.big.mul g.big).count (h.bound.mul g.bound)
theorem div (h : Count X n) (g : Num X m) : Count X (fun x => n x / m x) :=
  (h.big.div g).count (h.bound.mono fun _ => Nat.div_le_self ..)
theorem pow (h : Count X n) (i : ℕ) : Count X (fun x => n x ^ i) :=
  (h.big.pow (.const i)).count (h.bound.pow i)
theorem max (h : Count X n) (g : Count X m) : Count X (fun x => Max.max (n x) (m x)) :=
  (h.big.max g.big).count ((h.bound.add g.bound).mono fun _ => by omega)
theorem eq (h : Count X n) (e : ∀ x, n x = m x) : Count X m := funext e ▸ h
end Count
end DNF.Uniform

import DNF.Traversal

/-! Polynomial bounds for the full scans. The only factor raised to
the block count is the number of line addresses. In particular the
candidate search and the truth table construction occur outside that
power. -/
namespace DNF.Run.Traversal
open Schedule
variable {R a b n k m q J N K C d f v x y : ℕ} {e : Engine} {p : LinePlan}

def Size (R d x : ℕ) := x ≤ R^d

namespace Size
theorem basic (h : x ≤ R) : Size R 1 x := by simpa [Size] using h
theorem mul (h : Size R d x) (g : Size R f y) : Size R (d+f) (x*y) := by
  rw [Size,pow_add]; exact Nat.mul_le_mul h g

variable [hr : Fact (4 ≤ R)]

theorem widen (h : Size R d x) (l : d ≤ f) : Size R f x :=
  le_trans h (Nat.pow_le_pow_right (by have := hr.out; omega) l)
theorem add (h : Size R d x) (g : Size R f y) : Size R (max d f+1) (x+y) :=
  Dynamic.pair_le (h.widen (le_max_left _ _)) (g.widen (le_max_right _ _))
theorem one (R : ℕ) : Size R 0 1 := by rw [Size,pow_zero]
theorem inc (h : Size R d x) : Size R (d+1) (x+1) := by simpa using h.add (one R)
end Size

structure Room (n b m k R : ℕ) (p : LinePlan) : Prop where
  dimension : n ≤ R
  bits : Bucket.bits n ≤ R
  slots : k ≤ R
  rows : 2^k ≤ R
  books : templates k ≤ R
  candidates : p.candidates ≤ R
  length : p.length ≤ R
  positive : 1 ≤ p.length
  grid : p.length^b ≤ R
  directions : b ≤ R
  padding : m^2 ≤ R

theorem stages (p : LinePlan) (hp : 1 ≤ p.length) :
    p.stages ≤ p.length ∧ p.sample ≤ p.length ∧
      p.repetitions*(p.shiftCount*2^p.bucketBits) ≤ p.length := by
  unfold LinePlan.length at *
  have z := Nat.pos_of_mul_pos_right hp
  have w := Nat.pos_of_mul_pos_left hp
  have t := Nat.le_mul_of_pos_left (p.repetitions*(p.shiftCount*2^p.bucketBits)+p.sample) z
  exact ⟨Nat.le_mul_of_pos_right _ w,by omega,by omega⟩

variable [hr : Fact (4 ≤ R)]

theorem location_bound (hn : n ≤ R) (ha : a ≤ R) : Size R 4 (location n a) :=
  (Size.basic hn).mul (((Size.basic ha).add (.basic hn)).inc)

theorem recover_bound (hn : n ≤ R) (hd : Bucket.bits n ≤ R) (ha : a ≤ R) :
    Size R 4 (recover n a) :=
  ((Size.basic ha).mul (Size.basic ha).inc).add ((Size.basic hn).mul (Size.basic hd).inc)

namespace Room
variable (h : Room n b m k R p)
include h

theorem library_bound : Size R 16 (library n k) := by
  have pat : Size R 2 (3^k) := by
    refine le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k) ?_
    rw [← pow_mul,mul_comm,pow_mul]; exact Nat.pow_le_pow_left h.rows _
  have terms := ((Size.basic h.rows).add pat).inc.mul
    ((Size.basic h.dimension).inc.mul (Size.basic h.slots).inc)
  exact ((Size.basic h.books).mul ((Size.basic h.slots).inc.mul
    ((Size.basic h.rows).mul (pat.mul terms)))).widen (by decide)

theorem candidate_bound : Size R 12 (candidate n k p.length) := by
  have dim := Size.basic h.dimension
  have slots := Size.basic h.slots
  have r := recover_bound h.dimension h.bits h.length
  exact ((((slots.inc.mul (r.add dim)).add (slots.mul (dim.mul dim).inc)).add
    ((Size.basic h.rows).mul slots.inc)).add dim).widen (by decide)

theorem line_bound : Size R 24 (line n k p) := by
  obtain ⟨i,j,_⟩ := stages p h.positive
  have u := Size.basic (i.trans h.length)
  have v := Size.basic (j.trans h.length)
  have a := Size.basic h.length
  have t := h.candidate_bound
  have estimates := (Size.basic h.candidates).mul (v.mul t.inc).inc
  have updates := a.inc.mul (t.add (location_bound h.dimension h.length)).inc
  exact (u.mul ((a.add estimates).add updates)).widen (by decide)

theorem grid_bound : Size R 32 (Traversal.grid n b m k p) := by
  have nodes : Size R 2 (Cartesian.calls p.length (List.finRange b)) := by
    refine le_trans (Cartesian.calculation_count _ h.positive) ?_
    rw [List.length_finRange]
    exact (Size.basic h.directions).mul (Size.basic h.grid)
  have u := (Size.basic h.length).mul (location_bound h.dimension h.length).inc
  exact ((Size.basic h.padding).mul
    ((Size.basic h.grid).add (nodes.mul (u.add h.line_bound).inc))).widen (by decide)
end Room

theorem batch_bound (hn : n ≤ R) (hq : q ≤ R) (hj : J ≤ R) (ha : a ≤ R)
    (hv : N ≤ R) (hc : C ≤ R) (hd : Size R 8 d) (hf : Size R 40 f) :
    Size R 48 (batch n q J a N C d f) := by
  have addr := (Size.basic hq).mul ((Size.basic hn).add hd).inc
  have t := Size.basic ha
  have scan := (Size.basic hj).mul (t.mul (t.mul ((hd.add hd).add (.basic hn)).inc))
  have last := ((Size.basic hc).mul (Size.basic hv).inc).inc.mul hf.inc
  exact ((addr.add scan).add last).widen (by decide)

theorem grids_bound {G : ℕ} [NeZero J] [NeZero G] [NeZero K]
    (h : Room n b m e.slots R (e.plan n))
    (hq : J*(G*(e.plan n).length^b*K)+N ≤ R) :
    Size R 49 (grids n b m J N G K e) := by
  have p : 0 < (e.plan n).length^b := one_le_pow₀ h.positive
  have g := NeZero.pos G
  have hp : 0 < G*(e.plan n).length^b := Nat.mul_pos g p
  have z := (Nat.le_add_right _ _).trans hq
  have hj := (Nat.le_mul_of_pos_right J (Nat.mul_pos hp (NeZero.pos K))).trans z
  have ha := (Nat.le_mul_of_pos_right (G*(e.plan n).length^b) (NeZero.pos K)).trans
    ((Nat.le_mul_of_pos_left _ (NeZero.pos J)).trans z)
  have hg := (Nat.le_mul_of_pos_right G p).trans ha
  have hd := ((Size.basic h.directions).mul
    (location_bound h.dimension h.length).inc).add (.basic h.dimension)
  have hf := ((Size.basic hg).mul ((Size.basic h.grid).mul
    (hd.add h.grid_bound).inc)).add h.grid_bound
  exact h.library_bound.add (batch_bound h.dimension hq hj ha ((Nat.le_add_left _ _).trans hq)
    hj (hd.widen (by decide)) (hf.inc.widen (by decide)))

theorem short_bound (hn : n ≤ R) (hd : Bucket.bits n ≤ R) (hj : J ≤ R) (ha : a ≤ R)
    (hq : J*(a*K)+N ≤ R) (hs : v ≤ R) (hc : (v+1)*2 ≤ R) (he : v*n+1 ≤ R) :
    Size R 48 (short n J a K N v) := by
  have dim := Size.basic hn
  have s := Size.basic hs
  have u := s.mul (recover_bound hn hd ha)
  have t := (Size.basic he).mul (dim.add (s.mul dim)).inc
  exact batch_bound hn hq hj ha ((Nat.le_add_left _ _).trans hq) hc
    ((location_bound hn ha).widen (by decide)) ((((u.add t).add dim).add dim).widen (by decide))

end DNF.Run.Traversal

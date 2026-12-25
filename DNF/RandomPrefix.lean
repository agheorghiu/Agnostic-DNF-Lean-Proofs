import DNF.RandomTraining

/-! A single computation for all choices of output round. It samples
the maximum number of grids, and uses exactly the selected prefix. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Batch Color
variable {X Y : Type} {S : Set (X → ℝ)} {a b n m R B L : ℕ}

theorem all_seeds {μ : Law Y} {p : Y → Prop} {f : Word a → Y}
    (eq : (uniform _).map f = μ) (h : μ.Supports p) (z : Word a) : p (f z) := by
  classical
  subst μ
  by_contra bad
  have e := h (fun x => event (¬p x)) (fun _ => 0) (fun x hx => event_false (not_not.mpr hx))
  rw [Law.avg_map,Law.const,uniform,div_eq_zero_iff] at e
  have t : 0 < ∑ x, event (¬p (f x)) :=
    Finset.sum_pos' (fun _ _ => event_nonneg _)
      ⟨z,Finset.mem_univ _,by rw [event_true bad]; norm_num⟩
  exact e.elim (ne_of_gt t) (by positivity)

variable [NeZero b] [NeZero m] [NeZero B] [NeZero L] [hr : Fact (4 ≤ R)]
  (A : Algorithm n)

theorem fullDraw (hc : A.tape.Commutable) (h : A.queries b ≤ R)
    (d : Draw R (R^12) (tapes A.tape b m) (Grid A.tape R))
    (hp : Oracle.Precise B A) (power : Dyadic L) (two : Dyadic (B*m^2))
    (hl : L^2 ≤ R) (ht : 2*(L*(B*m^2)) ≤ R) :
    Draw R (R^15) (full A b m L B hc).draw (Trial R (full A b m L B hc)) := by
  let N := 2*(L*(B*m^2))
  have v := fin ((show Dyadic 2 from ⟨1,rfl⟩).mul (power.mul two)) ht
  have t := d.iid (L^2)
  have pair := t.pair v Prod.mk (T := fun S y =>
    (∀ j, Grid A.tape R S (fun x => (y x).1 j)) ∧ Index R S (fun x => (y x).2))
    fun u w => ⟨u,w⟩
  obtain ⟨f,eq,ok⟩ := pair.up (pair_le (times_le hl (le_refl (R^12))) (raise le_rfl (by decide)))
  have good (z : Word (R^14)) : ∀ j, Oracle.Good A b m B ((f z).1 j) := by
    apply all_seeds eq (p := fun y => ∀ j, Oracle.Good A b m B (y.1 j)) _ z
    intro v w e
    simp only [Law.avg_bind,Law.avg_map]
    apply Law.iid_support (Oracle.grid_precision hp) (L^2)
    intro a ha; exact Law.congr _ fun j => e _ ha
  have lim : R+R^14 ≤ R^15 := pair_le (raise le_rfl (by decide)) le_rfl
  apply Draw.up _ lim
  have d' : Draw R (R^14) ((tapes A.tape b m).iid (L^2) |>.bind fun a =>
      (uniform (Fin N)).map (Prod.mk a)) (fun S y =>
        (∀ j, Grid A.tape R S (fun x => (y x).1 j)) ∧ Index R S (fun x => (y x).2) ∧
          ∀ x j, Oracle.Good A b m B ((y x).1 j)) :=
    ⟨f,eq,fun z hz => ⟨(ok z hz).1,(ok z hz).2,fun x => good (z x)⟩⟩
  apply (fin (power.pow 2) hl).pair d' Prod.mk
  intro X S round y ix hcost
  obtain ⟨g,thr,prec⟩ := hcost
  refine ⟨fun j => (g j.1).sites j.2,?_⟩
  intro u z hu hv hz
  have base := hr.out
  have bound : N ≤ 2^(8*R) := ht.trans (Nat.lt_two_pow_self.le.trans (Cost.pow2 (by omega)))
  have val : Small S R 6 (fun x => Oracle.threshold _ (y x).2) := by
    apply Small.select (b := 0) (by simpa using ht) (idx := fun x => (y x).2)
      (u := fun _ j => Oracle.threshold _ j) thr
    intro j
    apply Small.lit
    simpa [Oracle.threshold,N] using ratio (R := R) ((Nat.succ_le_of_lt j.isLt).trans bound) bound
  have hb : B*m^2 ≤ 2^(4*R) := by
    have s : 0 < L := NeZero.pos L
    have l := Nat.le_mul_of_pos_left (B*m^2) s
    exact (show B*m^2 ≤ R by omega).trans (Nat.lt_two_pow_self.le.trans (Cost.pow2 (by omega)))
  have l : L ≤ R := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans hl
  let a (x : X) (i : Fin (L^2)) := take A (y x).1 i
  let out (x : X) (i : Fin (L^2)) := (predictAt A B L (a x i) (u x) (y x).2).val (z x)
  have cost (i : Fin (L^2)) : Small S R 89 (fun x => out x i) := by
    have hi := i.isLt.le.trans hl
    refine Build.pad (store A (c := R^88) h hi hl hb (a := fun x => a x i)
      (fun j => g (j.castLE i.isLt.le)) (fun x j => prec x (j.castLE i.isLt.le))
      u hu (fun j => hv (j.1.castLE i.isLt.le,j.2)) _ ?_) ?_
    · intro V sub prev
      have q := (((Small.lit i.val (natural hi)).two .mul
        (prev z (grow (extend hz sub) (by decide)))).two .div (.lit L (natural l))).one .clip
      exact ((((Small.lit 1 Fits.one).two .add q).two .div (.lit 2 Arithmetic.two)).two .sub
        (val.weaken sub)).one .sign
    · exact pair_le (times_le hi (Nat.pow_le_pow_right (by omega) (by decide))) le_rfl
  exact Small.select (by simpa using hl) (idx := round) (u := out) ix cost

end DNF.Dynamic

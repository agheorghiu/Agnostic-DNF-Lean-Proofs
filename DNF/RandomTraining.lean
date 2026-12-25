import DNF.RandomGrid

/-! Circuits for a sequence of grids. All training addresses, the
round chosen for output, and the rounding threshold may vary. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Batch Color Quadratic
variable {X : Type} {S : Set (X → ℝ)} {b n m i c R B L : ℕ}
  [NeZero b] [NeZero m] (A : Algorithm n)

theorem store [hr : Fact (4 ≤ R)] [NeZero B] [NeZero L] (h : A.queries b ≤ R)
    (hi : i ≤ R) (hl : L^2 ≤ R) (hb : B*m^2 ≤ 2^(4*R))
    {a : X → History A b m i} (g : ∀ j, Grid A.tape R S (fun x => a x j))
    (good : ∀ x j, Oracle.Good A b m B (a x j))
    (v : X → Score (Word n)) (prec : ∀ x, Local.Grid (L^2) (v x).val)
    (hv : ∀ j, Small S R 36 (fun x => (v x).val (address A (a x) j))) (f : X → ℝ)
    (cont : ∀ U : Set (X → ℝ), S ⊆ U →
      (∀ z : X → Word n, Bits U R 19 z →
        Small U R 81 (fun x => (state A (v x) (a x)).val (z x))) → Build R U f c) :
    Build R S f (i*R^85+c) := by
  induction i generalizing c with
  | zero =>
    rw [zero_mul,zero_add]
    exact cont S (Set.Subset.refl _) fun _ _ => (Small.lit (R := R) 0 Fits.zero).up (by decide)
  | succ i ih =>
    let p (x : X) := Fin.tail (a x)
    let addr (x : X) := site A.tape (a x 0)
    let d (j : Addresses b A.κ) (x : X) :=
      (input i (state A (v x) (p x)) (v x)).val (addr x j)
    rw [Nat.succ_mul,add_assoc]
    apply ih (c := R^85+c) (a := p) (by omega) (fun j => g j.succ) (fun x j => good x j.succ)
      (fun j => hv (j.1.succ,j.2))
    intro U sub prev
    have hd (j) : Small U R 84 (d j) := by
      have val := (hv (0,j)).weaken sub
      exact (((Small.lit i (natural (by omega))).two .mul
        (prev _ (extend ((g 0).sites j) sub))).two .add val).two .div
          (.lit ((i:ℝ)+1) (by simpa using natural hi))
    let V := U ∪ Set.range d
    have le : S ⊆ V := sub.trans Set.subset_union_left
    have step (z : X → Word n) (hz : Bits V R 19 z) :
        Small V R 81 (fun x => (state A (v x) (a x)).val (z x)) := by
      apply ((g 0).compute le (fun x j => d j x) z (fun j => Small.source (.inr ⟨j,rfl⟩)) hz).rewire
      intro x
      exact A.evaluates _ (input i (state A (v x) (p x)) (v x)) _
    have precD (j) (x) : Compact R (d j x) := by
      have q := Oracle.input_grid (prec x) (precise_state A (p x) (fun j => good x j.succ) (v x)) i
      apply Fits.grid (q (addr x j)) ((input i (state A (v x) (p x)) (v x)).property _)
      refine (Nat.mul_le_mul (Nat.mul_le_mul (power_limit hi) hb) (power_limit hl)).trans ?_
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine (Build.store d hd precD (cont V le step)).pad ?_
    rw [A.addresses]
    exact Nat.add_le_add_right (times_le h le_rfl) _

structure Trial (R : ℕ) (P : Arithmetic.Plan n) (S : Set (X → ℝ)) (t : X → P.Seed) : Prop where
  sites : ∀ j, Bits S R 19 (fun x => P.addr (t x) j)
  fit : ∀ (v : X → Score (Word n)) (z : X → Word n),
    (∀ x, Local.Grid P.K (v x).val) →
    (∀ j, Small S R 36 (fun x => (v x).val (P.addr (t x) j))) → Bits S R 0 z →
    Small S R 92 (fun x => (P.fit (t x) (v x)).val (z x))

theorem singleDraw [Fact (4 ≤ R)] (hc : A.tape.Commutable) (h : A.queries b ≤ R)
    (d : Draw R (R^12) (tapes A.tape b m) (Grid A.tape R)) :
    Draw R (R^14) (single A b m hc).draw (Trial R (single A b m hc)) := by
  obtain ⟨f,eq,ok⟩ := d.up (show R^12 ≤ R^14 from
    Nat.pow_le_pow_right (by have := Fact.out (p := 4 ≤ R); omega) (by decide))
  refine ⟨f,eq,?_⟩
  intro X S u hu
  have g := ok u hu
  refine ⟨g.sites,?_⟩
  intro v z prec hv hz
  let a := f ∘ u
  let w (j) (x : X) := (v x).val (site A.tape (a x) j)
  have sub : S ⊆ S ∪ Set.range w := Set.subset_union_left
  have q := g.compute sub (fun x j => w j x) z (fun j => Small.source (.inr ⟨j,rfl⟩))
    (grow (extend hz sub) (by decide))
  have t := (q.one .sign).rewire (g := fun x => (classify (Color.run A.tape (a x) (v x))).val (z x))
    (fun x => congrArg sgn (A.evaluates _ (v x) _))
  refine (Build.store w hv (fun j x => Fits.grid (prec x _) ((v x).property _)
    (one_le_pow₀ (by decide))) (t.up (show 82 ≤ 91 by decide))).pad ?_
  rw [A.addresses]
  exact pair_le (times_le h (Nat.pow_le_pow_right (by have := Fact.out (p := 4 ≤ R); omega)
    (by decide))) le_rfl

theorem prefixLaw {Y : Type} (μ : Law Y) {j : ℕ} (h : i ≤ j) (f : (Fin i → Y) → ℝ) :
    (μ.iid j).avg (fun y => f (fun k => y (k.castLE h))) = (μ.iid i).avg f := by
  induction i generalizing j with
  | zero =>
    conv_rhs => rw [Law.iid]
    have e (y : Fin j → Y) : (fun k : Fin 0 => y (k.castLE h)) = Fin.elim0 :=
      funext fun k => Fin.elim0 k
    simp only [e,Law.const,Law.avg_point]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have le : i ≤ j := by omega
      simp only [Law.iid,Law.avg_bind,Law.avg_map]
      apply μ.congr; intro y
      rw [← ih le (fun a => f (Fin.cons y a))]
      apply Law.congr; intro a
      apply congrArg f
      funext k
      cases k using Fin.cases <;> rfl

variable [NeZero B] [NeZero L]
abbrev Seed (b m L B : ℕ) [NeZero b] :=
  Fin (L^2) × History A b m (L^2) × Fin (2*(L*(B*m^2)))

def take (a : History A b m (L^2)) (i : Fin (L^2)) : History A b m i.val :=
  fun j => a (j.castLE i.isLt.le)

def full (b m L B : ℕ) [NeZero b] [NeZero m] [NeZero L] [NeZero B]
    (hc : A.tape.Commutable) : Arithmetic.Plan n where
  Seed := Seed A b m L B
  Pos := Fin (L^2) × Addresses b A.κ
  draw := (uniform _).bind fun i => ((tapes A.tape b m).iid (L^2)).bind fun a =>
    (uniform _).map fun j => (i,a,j)
  swap := by
    apply Law.Commutable.bind (Law.finite_comm _)
    intro i
    apply Law.Commutable.bind (Law.iid_comm (Oracle.tape_comm hc) _)
    intro a
    apply Law.Commutable.map (Law.finite_comm _)
  addr t := address A t.2.1
  marginal := by
    intro j f
    simp only [Law.avg_bind,Law.avg_map,Law.const]
    exact uniform_query _ _ _
  K := L^2
  fit t v := predictAt A B L (take A t.2.1 t.1) v t.2.2
  local_fit := by
    rintro ⟨i,a,j⟩ v w h
    have e : state A v (take A a i) = state A w (take A a i) := by
      apply depends
      intro x hx
      obtain ⟨⟨p,q⟩,_,rfl⟩ := Finset.mem_image.mp hx
      exact h (p.castLE i.isLt.le,q)
    simp only [predictAt,e]

theorem full_eq (hc : A.tape.Commutable) (hp : Oracle.Precise B A) (y : Score (Word n)) :
    (full A b m L B hc).run y = Quadratic.learn (fun _ => A.reconstruct b m) L y := by
  rw [← agn_eq A hc hp]
  apply Law.same; intro f
  simp only [Plan.run,Plan.sample_table,full,agn,pre,Law.avg_bind,Law.avg_map,Law.const]
  apply Law.congr; intro i
  exact prefixLaw (tapes A.tape b m) i.isLt.le fun a => (uniform _).avg fun j =>
    (table y (L^2)).avg fun x => f (predictAt A B L a x j)

end DNF.Dynamic

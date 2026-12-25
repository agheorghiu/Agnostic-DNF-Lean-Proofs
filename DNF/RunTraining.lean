import DNF.RunBatch

/-! One grid for realizable training, or an independently selected
prefix of a full array for agnostic training. The laws below include
the validation set and stochastic labels at repeated positions. -/
namespace DNF.Run
open Restriction Color Oracle
variable {n b m κ L B J N : ℕ} {S Y : Type}

def trials [Numbered S] [Nonempty S] {I : Type} [Numbered I] (J K N : ℕ) [NeZero J]
    (a : S → I → Word n) (fit : S → (I → ℚ) → Word n → Bool) : Learner n :=
  assemble J K N a (fun t d (i : Fin J) => fit (t i) (d i))

theorem empirical_eq (P : Arithmetic.Plan n) (t : P.Seed) (r : Fin P.K → Hyp P.Pos)
    (j : P.Pos) :
    (table (P.addr t) (fun k l => decide ((r k).val l = 1)) j : ℝ) =
      (P.empirical t (dedup P.addr t r)).val (P.addr t j) := by
  have mem : P.addr t j ∈ P.sites t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [Arithmetic.Plan.empirical,fill,dif_pos mem,uniform,Fintype.card_fin]
  exact table_eq P.addr t r j mem

theorem trials_eq [Fintype S] [Numbered S] [Nonempty S] (P : Arithmetic.Plan n)
    (J N : ℕ) [NeZero J] (a : S → P.Pos → Word n)
    (fit : S → (P.Pos → ℚ) → Word n → Bool) (g : S → P.Seed)
    (power : Dyadic (Fintype.card S)) (dist : (uniform _).map g = P.draw)
    (ha : ∀ t, a t = P.addr (g t))
    (hf : ∀ t (d : P.Pos → ℚ) (v : Score (Word n)), (∀ j, (d j : ℝ) = v.val (a t j)) →
      ∀ x, signOf (fit t d x) = (P.fit (g t) v).val x)
    (lab : Y → Score (Word n)) :
    (trials J P.K N a fit).Correct (P.calls J N) lab
      (fun y => validate (P.run (lab y)) (lab y) J N) := by
  have reads (y : Score (Word n)) : P.sample y = fun t =>
      ((labels (view (points P.addr t) y)).iid P.K).map
        (fun r => P.fit t (P.empirical t r)) := funext (P.reads y)
  simp_rw [Arithmetic.Plan.batch,reads]
  unfold trials
  refine assemble_eq J P.K N a (fun t d (i : Fin J) => fit (t i) (d i)) P.draw g P.addr
    (fun t r => P.fit t (P.empirical t r)) id power dist P.marginal ha ?_ lab
  intro t r i x
  refine hf (t i) _ (P.empirical (g (t i)) (dedup P.addr (g (t i)) (r i))) ?_ x
  intro j
  dsimp only [id]
  rw [ha]
  exact empirical_eq P (g (t i)) (r i) j

abbrev Grid (p : Procedure n κ) (b m : ℕ) := Procedure.Random n b m p.coins
abbrev Sequence (p : Procedure n κ) (b m L B : ℕ) :=
  Fin (L^2) × (Fin (L^2) → Grid p b m) × Fin (2*(L*(B*m^2)))

def pointsAt (p : Procedure n κ) (t : Sequence p b m L B)
    (j : Fin (L^2) × Addresses b κ) := p.locate (t.2.1 j.1) j.2

def rounded [NeZero b] (p : Procedure n κ) (t : Sequence p b m L B)
    (v : Fin (L^2) × Addresses b κ → ℚ) :=
  let i := t.1
  let a := fun j : Fin i.val => t.2.1 (j.castLE i.isLt.le)
  let state := p.history a (fun j => v (j.1.castLE i.isLt.le,j.2))
  let cut := (t.2.2.val+1:ℚ)/(2*(L*(B*m^2):ℕ))
  fun x => classify ((1+bound (i.val * state x / L))/2 - cut)

variable [NeZero b] [NeZero m] [NeZero B] [NeZero L]
  (A : Algorithm n) (p : Procedure n A.κ) (hc : A.tape.Commutable)
  {g : Grid p b m → Color.Random A.tape b m}

noncomputable def sequence (g : Grid p b m → Color.Random A.tape b m)
    (z : Sequence p b m L B) : Dynamic.Seed A b m L B :=
  (z.1,g ∘ z.2.1,z.2.2)

theorem sequence_law (h : Implements A p g) :
    (uniform _).map (sequence (L := L) (B := B) A p g) =
      (Dynamic.full A b m L B hc).draw := by
  apply Law.same; intro f
  rw [Law.avg_map,uniform_prod]
  simp only [Dynamic.full,Law.avg_bind,Law.avg_map]
  apply Law.congr; intro i
  rw [uniform_prod,← array_map h.law]; rfl

omit [NeZero b] [NeZero m] [NeZero B] [NeZero L] in
theorem sequence_power (hb : Dyadic b) (hl : Dyadic L) (hd : Dyadic (B*m^2)) :
    Dyadic (Fintype.card (Sequence p b m L B)) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin]
  exact (hl.pow _).mul (((p.dyadic _ hb).pow _).mul
    ((show Dyadic 2 from ⟨1,rfl⟩).mul (hl.mul hd)))

theorem rounded_eq (h : Implements A p g) (t : Sequence p b m L B)
    (d : Fin (L^2) × Addresses b A.κ → ℚ) (v : Score (Word n))
    (hv : ∀ j, (d j : ℝ) = v.val (pointsAt p t j)) (x : Word n) :
    signOf (rounded p t d x) = ((Dynamic.full A b m L B hc).fit
      (sequence A p g t) v).val x := by
  have e := Procedure.history_eq A p h v (fun j : Fin t.1.val => t.2.1 (j.castLE t.1.isLt.le))
    (fun j => d (j.1.castLE t.1.isLt.le,j.2)) (fun j => hv (j.1.castLE t.1.isLt.le,j.2)) x
  simp only [rounded,classify_eq,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_div,
    Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,bound_eq,e]
  rfl

include hc

omit [NeZero L] [NeZero B] in
theorem single_eq (h : Implements A p g) (hb : Dyadic b)
    (J N : ℕ) [NeZero J] :
    (trials J 1 N (p.locate (b := b) (m := m)) (fun t d => classify ∘ p.grid t d)).Correct
      (J*A.queries b+N) Threshold.label (fun y =>
        validate (((A.reconstruct b m).map (fun F => F (Threshold.label y))).map DNF.classify)
          (Threshold.label y) J N) := by
  have hf (t : Grid p b m) (d : Addresses b A.κ → ℚ) (v : Score (Word n))
      (hv : ∀ j, (d j : ℝ) = v.val (p.locate t j)) (x : Word n) :
      signOf (classify (p.grid t d x)) = (DNF.classify (Color.run A.tape (g t) v)).val x := by
    have same : rational d = v.val ∘ Color.site A.tape (g t) :=
      funext fun j => (hv j).trans (by rw [h.addr]; rfl)
    rw [classify_eq,h.grid,same,A.evaluates]; rfl
  have w := trials_eq (Arithmetic.single A b m hc) J N p.locate
    (fun t d => classify ∘ p.grid t d) g (p.dyadic _ hb) h.law h.addr hf Threshold.label
  simp_rw [Arithmetic.single_eq] at w
  have q : (Arithmetic.single A b m hc).calls J N = J*A.queries b+N := by
    change J*(Fintype.card (Addresses b A.κ)*1)+_ = _
    rw [A.addresses,mul_one]
  rw [q] at w
  exact w

theorem multi_eq (h : Implements A p g) (hb : Dyadic b) (hl : Dyadic L)
    (hd : Dyadic (B*m^2)) (prec : Precise B A) (J N : ℕ) [NeZero J] :
    (trials J (L^2) N (pointsAt (b := b) (m := m) (B := B) (L := L) p) (rounded p)).Correct
      (J*(L^2*A.queries b*L^2)+N) id
      (fun y => validate (Quadratic.learn (fun _ => A.reconstruct b m) L y) y J N) := by
  have w := trials_eq (Dynamic.full A b m L B hc) J N (pointsAt p) (rounded p)
    (sequence A p g) (sequence_power A p hb hl hd) (sequence_law A p hc h)
    (fun t => funext fun j => congrFun (h.addr (t.2.1 j.1)) j.2) (rounded_eq A p hc h) id
  simp_rw [Dynamic.full_eq _ _ prec] at w
  have q : (Dynamic.full A b m L B hc).calls J N = J*(L^2*A.queries b*L^2)+N := by
    change J*(Fintype.card (Fin (L^2) × Addresses b A.κ)*L^2)+_ = _
    rw [Fintype.card_prod,Fintype.card_fin,A.addresses]
  rw [q] at w
  exact w

end DNF.Run

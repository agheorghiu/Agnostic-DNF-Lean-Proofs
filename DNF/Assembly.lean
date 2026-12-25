import DNF.Device

/-! Assemble the address circuits and the classifier, using the very same
coin inputs for both. Flatten the fresh replies only at the boundary. -/
noncomputable section
namespace DNF.Dynamic
open Restriction Arithmetic Oracle
variable {I U V Y : Type} {n R q J K N : ℕ} [Fintype I] [Fact (4 ≤ R)]

abbrev Data (a n : ℕ) (I : Type) (J K N : ℕ) := Word a × Samples I J K N × Word n

def ports (e : Fin q ≃ Positions I J K N) (x : Data (R^17) n I J K N) :
    Fin (R^17) ⊕ Fin q ⊕ Fin n → ℝ :=
  Sum.elim (inputs x.1) (Sum.elim
    (Sum.elim (fun i => (x.2.1.1 i.1 i.2.1).val i.2.2) (fun j => signOf (x.2.1.2 j)) ∘ e)
    (inputs x.2.2))

omit [Fact (4 ≤ R)] [Fintype I] in
theorem portBits (e : Fin q ≃ Positions I J K N) (x : Data (R^17) n I J K N) :
    (fun i => decide (ports e x i = 1)) =
      Sum.elim x.1 (Sum.elim (answersAt x.2.1 ∘ e) x.2.2) := by
  funext i
  rcases i with i|i|i
  · cases h : x.1 i <;> simp [ports,inputs,h]
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ports,Sum.elim_inr,Sum.elim_inl,Function.comp_apply]
    rcases e i with i|j
    · simp [answersAt]
    · cases h : x.2.1.2 j <;> norm_num [answersAt,signOf,h]
  · cases h : x.2.2 i <;> simp [ports,inputs,h]

omit [Fact (4 ≤ R)] [Fintype I] in
theorem binary (e : Fin q ≃ Positions I J K N) :
    Boolean.binary (ports (n := n) (R := R) e) := by
  rintro (i|i|i)
  · exact .inr fun x => Boolean.input x.1 i
  · left; intro x
    simp only [ports,Sum.elim_inr,Sum.elim_inl,Function.comp_apply]
    rcases e i with ⟨j,k,l⟩|j
    · exact (x.2.1.1 j k).property l
    · cases h : x.2.1.2 j <;> simp [signOf,h]
  · exact .inr fun x => Boolean.input x.2.2 i

theorem assemble [Numbered I] (a : U → I → Word n) (μ : Law U) {P : Test U}
    (fit : ∀ x, Replies a K x → V)
    (out : (Fin J → V) → (Fin N → Word n × Bool) → Hyp (Word n))
    (draw : Draw R (R^15) μ P)
    (uniformity : ∀ j f, μ.avg (fun t => f (a t j)) = (uniform _).avg f)
    (addr : ∀ {X : Type} {S : Set (X → ℝ)} {t : X → U}, P S t →
      ∀ j, Bits S R 19 (fun x => a (t x) j))
    (size : J ≤ R) (val : N ≤ R) (dim : n ≤ R)
    (cost : ∀ {X : Type} {S : Set (X → ℝ)} (t : X → Fin J → U)
      (u : X → Fin N → Word n) (r : X → Samples I J K N) (z : X → Word n),
      (∀ i, P S (fun x => t x i)) → (∀ j, Bits S R 0 (fun x => u x j)) →
      (∀ i k j, Small S R 0 (fun x => (r x |>.1 i k).val j)) →
      (∀ j, Small S R 0 (fun x => signOf ((r x).2 j))) → Bits S R 0 z →
      Small S R 108 (fun x => (process a fit out (t x) (u x) (r x)).val (z x)))
    (label : Y → Score (Word n)) :
    Compiles R (J*(Fintype.card I*K)+N) label (fun y =>
      (μ.iid J).bind fun t => ((uniform (Word n)).iid N).bind fun u =>
        (Law.sequence (fun x => ((labels (view (points a x) (label y))).iid K).map (fit x)) t).bind
          fun v => (Law.sequence (Plan.labelAt (label y)) u).map (out v)) := by
  let q := J*(Fintype.card I*K)+N
  let e : Fin q ≃ Positions I J K N :=
    (finCongr Oracle.count.symm).trans (Numbered.fin _).symm
  have d := (draw.iid J).pair ((word R n).iid N) Prod.mk
    (T := fun S v => (∀ i, P S (fun x => (v x).1 i)) ∧
      ∀ j, Bits S R 0 (fun x => (v x).2 j)) fun h k => ⟨h,k⟩
  obtain ⟨f,eq,ok⟩ := d.up (show J*R^15+N*n ≤ R^17 from
    pair_le (times_le size le_rfl) (times_le val (raise dim (by decide))))
  let loc (z) := site a (K := K) (f z).1 (f z).2 ∘ e
  have sites (i : Fin q) (j : Fin n) :
      ∃ p : Boolean.Netlist (Fin (R^17)) (gates n q R), ∀ z, p.eval z = loc z i j := by
    apply addressBit (u := fun z => loc z i j)
    have h := ok (S := Set.range fun k => fun z : Word (R^17) => inputs z k)
      id (fun k => Small.source ⟨k,rfl⟩)
    simp only [loc,Function.comp_apply]
    rcases e i with ⟨l,_,k⟩|k
    · exact addr (h.1 l) k j
    · exact (h.2 k j).up (by decide)
  choose circuits correct using sites
  let X := Data (R^17) n I J K N
  let S := Set.range fun i (x : X) => ports e x i
  let result (x : X) := process a fit out (f x.1).1 (f x.1).2 x.2.1
  have setup := ok (S := S) (fun x : X => x.1) (fun i => Small.source ⟨.inl i,rfl⟩)
  have compute : Small S R 108 (fun x : X => (result x).val x.2.2) := by
    apply cost (X := X) (S := S) (fun x => (f x.1).1) (fun x => (f x.1).2) (fun x => x.2.1)
      (fun x => x.2.2) setup.1 setup.2
    · intro i k j
      exact Small.source ⟨.inr (.inl (e.symm (.inl (i,k,j)))),by
        simp only [ports,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,Equiv.apply_symm_apply]⟩
    · intro j
      exact Small.source ⟨.inr (.inl (e.symm (.inr j))),by
        simp only [ports,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,Equiv.apply_symm_apply]⟩
    · exact fun i => Small.source ⟨.inr (.inr i),rfl⟩
  obtain ⟨p,hp⟩ := compileBit (q := q) (n := n) (ports e) (binary e)
    (by simp) (fun x => (result x).property x.2.2) compute
  let device : Device n q (R^17) (gates n q R) := ⟨circuits,p⟩
  have same (z) : (device.prepare z).1 = loc z := funext fun i => funext fun j => correct i j z
  refine ⟨device,?_,?_⟩
  · intro i g
    simp_rw [same]
    change ((uniform _).map f).avg (fun v => g (site a v.1 v.2 (e i))) = _
    rw [eq]
    rcases e i with ⟨i,k,j⟩|i
    · simp only [site,Sum.elim_inl,Law.avg_bind,Law.avg_map,Law.const]
      exact ((μ.iid_coord i _).trans (uniformity j g))
    · simp only [site,Sum.elim_inr,Law.avg_bind,Law.avg_map,Law.const]
      exact Law.iid_coord _ _ _
  intro y
  let after := fun v : (Fin J → U) × (Fin N → Word n) =>
    (observe a (label y) K v.1 v.2).map (process a fit out v.1 v.2)
  refine Eq.trans (b := ((uniform _).map f).bind after) ?_ ?_
  · apply Law.same; intro g
    rw [Law.avg_bind,Law.avg_bind,Law.avg_map]
    apply Law.congr; intro z
    rw [query,same]
    unfold loc
    rw [← transcript a (f z).1 (f z).2 (label y) e]
    simp only [after,Law.avg_map]
    apply Law.congr; intro r
    apply congrArg g
    apply Subtype.ext; funext w
    let x : X := (z,r,w)
    change signOf ((deliver (device.prepare z).2 _).eval w) = (result x).val w
    rw [device.predicts]
    have b := hp x
    rw [portBits] at b
    change signOf (p.eval (Sum.elim x.1 (Sum.elim (answersAt x.2.1 ∘ e) x.2.2))) = _
    change _ ↔ (result x).val w = 1 at b
    rcases (result x).property w with h|h <;> norm_num [signOf,b,h]
  · rw [eq]
    have law (v : (Fin J → U) × (Fin N → Word n)) := independent a fit out (label y) v.1 v.2
    simp only [after,law]
    rfl

theorem plan [NeZero J] (P : Plan n) (t : Draw R (R^15) P.draw (Trial R P))
    (hn : n ≤ R) (hk : P.K ≤ R) (hj : J ≤ R) (hv : N ≤ R)
    (hi : Fintype.card P.Pos ≤ R) (label : Y → Score (Word n)) :
    Compiles R (P.calls J N) label (fun y => validate (P.run (label y)) (label y) J N) := by
  simp_rw [Plan.batch]
  apply assemble P.addr P.draw (fun x r => P.fit x (P.empirical x r)) DNF.select t
    P.marginal (fun h => h.sites) hj hv hn _ label
  intro X S a u r z ha hu hr hw hz
  let v (x : X) (i : Fin J) := P.empirical (a x i) (dedup P.addr (a x i) ((r x).1 i))
  apply validateCost (by simpa using hj) hv (fun x i => P.fit (a x i) (v x i)) u
    (fun x => (r x).2) z _ hu hw hz
  intro i w h
  apply (ha i).fit _ _ (fun x => P.precision _ _) _ h
  intro j
  have mem (x) : P.addr (a x i) j ∈ P.sites (a x i) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp only [v,Plan.empirical,fill,dif_pos (mem _),uniform]
  exact (Small.sum (by simpa using hk) (dedupCost P.addr hi hn (ha i).sites
    (fun x => (r x).1 i) (hr i) j)).two .div
      (.lit (Fintype.card (Fin P.K)) (natural (by simpa using hk)))

end DNF.Dynamic

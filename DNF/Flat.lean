import DNF.Delivery

/-! Fixed-length binary transcripts for all the learning results. A seed
selects the query array and the gate list. In particular both are
independent of the label distribution, even for agnostic learning. -/
noncomputable section
namespace DNF
open Restriction
variable {n q E R J N : ℕ} {ε δ : ℝ}

namespace Arithmetic
variable {Y : Type} {label : Y → Score (Word n)} {μ : Y → Law (Hyp (Word n))}

theorem Realizes.flat (h : Realizes R q label μ) :
    Implements q (Plan.bits n R) (Boolean.size (q+n) (16*R) (R^106)) label μ := by
  obtain ⟨P,J,N,inst,f,eq,unif,ok,law,_⟩ := h.protocol
  subst q
  let e : Fin (P.calls J N) ≃ Oracle.Positions P.Pos J P.K N :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Oracle.count]; rfl)
  let fit := fun x v => P.fit x (P.empirical x v)
  have compiled (z) := Oracle.rewire P.addr (f z).1 fit DNF.select (f z).2 e (ok z).2
  choose p hp using compiled
  refine ⟨fun z => (Oracle.site P.addr (f z).1 (f z).2 ∘ e,p z),?_,?_⟩
  · intro i g
    simp only [Function.comp_apply]
    rcases e i with ⟨i,k,j⟩|i
    · exact unif.1 i j k g
    · exact unif.2 i g
  · intro y
    rw [← law]
    apply Law.same; intro v
    rw [Law.avg_bind,Law.avg_bind]
    apply Law.congr; intro z
    exact congrArg (fun l => Law.avg l v) (hp z (label y))

theorem Realizes.bounded (h : Realizes (bound n E δ) q label μ) (hq : q ≤ bound n E δ) :
    ∃ b g, q*n ≤ Cost.allowance n E δ ∧ b ≤ Cost.allowance n E δ ∧
      g ≤ Cost.allowance n E δ ∧ Implements q b g label μ := by
  obtain ⟨x,y,z⟩ := Cost.protocol_size n E δ hq
  exact ⟨_,_,x,y,z,h.flat⟩

end Arithmetic

namespace Parity
open Bucket Cost

theorem flat (n r : ℕ) (signed : Bool) (he : 0 < ε) (hd : 0 < δ) :
    let q := batchSize n r ε δ
    let R := base n r ε δ
    Implements q (q*(2*n)) (Boolean.size (q+n) (16*R) (R^70)) id
      (fun y : Score (Word n) => train signed y r ε (repeats ε) (Threshold.trials δ) (tests n r ε δ)) := by
  let J := Threshold.trials δ
  let N := tests n r ε δ
  let m := repeats ε
  let P := plan n r (ε/4)
  let I := Fin (repetitions (ε/4) (1/8)) × Position P
  let e : Fin (batchSize n r ε δ) ≃ Oracle.Positions I J (m^2) N :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Oracle.count]; rfl)
  obtain ⟨f,hf⟩ := coins n r ε δ
  have compiled (z) := Oracle.rewire (sites P) (f z).1 (observe (m := m))
    (fun v => DNF.select (choice signed v)) (f z).2 e
    (boolean signed he hd (f z).1 (f z).2)
  choose p hp using compiled
  refine ⟨fun z => (Oracle.site (sites P) (f z).1 (f z).2 ∘ e,p z),?_,?_⟩
  · intro i g
    change ((uniform _).map f).avg (fun v => g (Oracle.site (sites P) v.1 v.2 (e i))) = _
    rw [hf]
    rcases e i with ⟨i,k,j⟩|i
    · simp only [Oracle.site,Sum.elim_inl,Law.avg_bind,Law.avg_map,Law.const]
      exact uniform_site i j g
    · simp only [Oracle.site,Sum.elim_inr,Law.avg_bind,Law.avg_map,Law.const]
      exact Law.iid_coord _ _ _
  · intro y
    dsimp only [id]
    rw [nonadaptive]
    let after := fun v : (Fin J → Tapes n r ε) × (Fin N → Word n) =>
      (Law.sequence (readTape y m) v.1).bind fun w =>
        (Law.sequence (Arithmetic.Plan.labelAt y) v.2).map (DNF.select (choice signed w))
    refine Eq.trans (b := ((uniform _).map f).bind after) ?_ ?_
    · apply Law.same; intro u
      rw [Law.avg_bind,Law.avg_bind,Law.avg_map]
      apply Law.congr; intro z
      exact congrArg (fun l => Law.avg l u) (hp z y)
    · rw [hf]; rfl

theorem verified (n r : ℕ) (signed : Bool) (he : 0 < ε) (hd : 0 < δ) :
    let μ := fun y : Score (Word n) =>
      train signed y r ε (repeats ε) (Threshold.trials δ) (tests n r ε δ)
    let w := 2^64*(parityFactor r (8*(n+2)) ε δ)^30720
    ∃ q b g, q ≤ (parityFactor r (2*(dim n+1)) ε δ)^50 ∧ b ≤ w ∧ g ≤ w ∧
      Implements q b g id μ ∧
      ∀ y, (μ y).Supports (output signed r) ∧
        (μ y).prob (fun h => ∃ s b, (support s).card ≤ r ∧
          risk y.val (parity signed b s).val + ε < risk y.val h.val) ≤ δ := by
  obtain ⟨x,y,z⟩ := parity_size n r he hd
  exact ⟨_,_,_,x,y,z,flat n r signed he hd,(agnostic_parities n r signed he hd).2.2⟩

end Parity
end DNF

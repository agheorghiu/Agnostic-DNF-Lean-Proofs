import DNF.Learning

/-! Size bounds and internal negations. A finite family of gates can be
renumbered and padded by unused constant gates. For a circuit with signed
edges we use the two De Morgan polarities of each gate at the same rank. -/
noncomputable section
namespace DNF.Circuit
open Finset Restriction
variable {I : Type} {n s t h d : ℕ} {f : Pred n}

theorem number (e : I ↪ Fin t) (op : I → Bool) (src : I → Finset I)
    (direct : I → Group n) (rank : I → ℕ)
    (earlier : ∀ i, ∀ j ∈ src i, rank j < rank i)
    (v : I → Pred n) (valid : ∀ i x, v i x ↔ ((holds (direct i) x ∧
      ∀ j ∈ src i, v j x ↔ op i = true) ↔ op i = true))
    (i : I) (hi : rank i < h) : Computes t h (v i) := by
  let g (i) := Gate.mk (op i) ((src i).map e)
  let G := Function.extend e g (fun _ => ⟨true,∅⟩)
  let A := Function.extend e direct (fun _ => none)
  let r := Function.extend e rank (fun _ => 0)
  let w := Function.extend e v (fun _ _ => False)
  have ord (a) : ∀ b ∈ (G a).src, r b < r a := by
    by_cases ha : ∃ i, e i = a
    · obtain ⟨j,rfl⟩ := ha
      rw [show G (e j) = g j from e.injective.extend_apply ..]
      intro b hb
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
      simpa only [r,e.injective.extend_apply] using earlier j k hk
    · simp [G,Function.extend_apply' _ _ a ha]
  let H : DAG n t := ⟨G,A,r,ord⟩
  refine ⟨H,w,e i,?_,by simpa [H,r,e.injective.extend_apply] using hi,
    e.injective.extend_apply ..⟩
  intro a x
  by_cases ha : ∃ i, e i = a
  · obtain ⟨j,rfl⟩ := ha
    simpa only [H,w,G,A,g,e.injective.extend_apply,forall_mem_map] using valid j x
  · simp [H,w,G,A,Function.extend_apply' _ _ a ha,holds]

theorem Computes.mono (hf : Computes s h f) (size : s ≤ t) (depth : h ≤ d) :
    Computes t d f := by
  obtain ⟨G,v,i,valid,hi,rfl⟩ := hf
  exact number (Fin.castLEEmb size) (fun i => (G.gate i).isAnd) (fun i => (G.gate i).src)
    G.direct G.rank G.earlier v valid i (hi.trans_le depth)

theorem computes_iff : Computes s h f ↔ ∃ m ≤ s, ∃ a ≤ h, Computes m a f :=
  ⟨fun hf => ⟨s,le_rfl,h,le_rfl,hf⟩,by rintro ⟨m,hm,a,ha,hf⟩; exact hf.mono hm ha⟩

theorem literal_group (hs : 1 ≤ s) (hh : 1 ≤ h) (g : Group n) (b : Bool) :
    Computes s h (output g b) := by
  let G : DAG n s := ⟨fun _ => ⟨b,∅⟩,fun _ => g,fun _ => 0,by simp⟩
  exact ⟨G,fun _ => output g b,⟨0,hs⟩,by simp [DAG.Valid,G,output],hh,rfl⟩

structure SignedDAG (n s : ℕ) where
  isAnd : Fin s → Bool
  src : Fin s → Finset (Fin s × Bool)
  direct : Fin s → Group n
  rank : Fin s → ℕ
  earlier : ∀ i, ∀ j ∈ src i, rank j.1 < rank i

namespace SignedDAG
variable (G : SignedDAG n s)

def read (v : Fin s → Pred n) (i : Fin s × Bool) : Pred n :=
  fun x => v i.1 x ↔ i.2 = true

def Valid (v : Fin s → Pred n) :=
  ∀ i x, v i x ↔ ((holds (G.direct i) x ∧
    ∀ j ∈ G.src i, read v j x ↔ G.isAnd i = true) ↔ G.isAnd i = true)

def flip (b : Bool) : (Fin s × Bool) ↪ (Fin s × Bool) where
  toFun j := (j.1,j.2 == b)
  inj' := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> cases b <;> simp

theorem push {v : Fin s → Pred n} (hv : G.Valid v) (i : Fin s) (hi : G.rank i < h)
    (b : Bool) : Computes (2*s) h (read v (i,b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s × Bool) ≤ Fintype.card (Fin (2*s)) by simp [mul_comm])
  refine number e (fun j => G.isAnd j.1 == j.2) (fun j => (G.src j.1).map (flip j.2))
    (fun j => G.direct j.1) (fun j => G.rank j.1) ?_ (read v) ?_ (i,b) hi
  · rintro ⟨j,c⟩ a ha
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    exact G.earlier j u hu
  · rintro ⟨j,c⟩ x
    have same (u : Fin s × Bool) :
        (read v (flip c u) x ↔ (G.isAnd j == c) = true) ↔
          (read v u x ↔ G.isAnd j = true) := by
      rcases u with ⟨k,_|_⟩ <;> cases c <;> cases G.isAnd j <;> simp [read,flip]
    simp only [forall_mem_map,same]
    change (v j x ↔ c = true) ↔ _
    rw [hv j x]
    cases c <;> cases G.isAnd j <;> simp

end SignedDAG

/-- The actual lists of unit-sign CNF summands can be chosen for every
mask, including masks of probability zero. -/
theorem signed_terms (hf : Computes s (d+2) f) :
    let m := positions s (d+2)
    let p := Params.rate (Threshold.beta m d)
    ∃ L : Mask n → Terms n (Switch.residualDepth m),
      (∀ r, Reverse.value (L r) = bit f ∘ complete r) ∧
      (p.coin n).avg (fun r => ((L r).length : ℝ)) ≤ 2*factor m^(d+1) := by
  let m := positions s (d+2)
  have hm : 1 ≤ m := (space _ _).1
  choose L e len using fun r : Mask n => achieve (log_pos hm) (f ∘ complete r)
  refine ⟨L,e,?_⟩
  simp only [len,Threshold.stages]
  exact price_bound hm le_rfl (Params.small 1) (Params.small _) (layered hf (space _ _).2)

end DNF.Circuit

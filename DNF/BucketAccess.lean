import DNF.Access

/-! A fixed array representation of the output list of the bucket
algorithm. Each slot contains an inclusion flag and an incidence vector.
`records` ties this representation to the exact set used in the proof. -/
noncomputable section
open Finset
namespace DNF.Access
open Restriction Bucket Cost
variable {n r L : ℕ} {θ ξ : ℝ}

abbrev Slot (P : Plan n) (r : ℕ) := Fin r × Word P.l

def entry (P : Plan n) (t : Fin r → Tape P) (v : Fin r × Position P → ℝ)
    (j : Slot P r) := attempt P.addr (t j.1).1 (fun i z => v (j.1,i,z)) j.2

def record (P : Plan n) (L : ℕ) (t : Fin r → Tape P) (v : Fin r × Position P → ℝ)
    (_ : Word n) (o : Slot P r × Option (Fin n)) : ℝ :=
  match o.2 with
  | none => event ((support (entry P t v o.1)).card ≤ L)
  | some i => event (entry P t v o.1 i = true)

theorem records (P : Plan n) (t : Fin r → Tape P) (v : Fin r × Position P → ℝ)
    (x s : Word n) :
    s ∈ search P L t v ↔ ∃ j, record P L t v x (j,none) = 1 ∧
      ∀ i, record P L t v x (j,some i) = event (s i = true) := by
  have eq (j : Slot P r) :
      (∀ i, record P L t v x (j,some i) = event (s i = true)) ↔ entry P t v j = s := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    change event (entry P t v j i = true) = event (s i = true) ↔ _
    cases entry P t v j i <;> cases s i <;> simp
  simp only [eq,search,mem_biUnion,mem_univ,true_and,output,mem_filter,mem_image]
  simp only [record]
  constructor
  · rintro ⟨i,⟨z,h⟩,le⟩
    have e : entry P t v (i,z) = s := h
    exact ⟨(i,z),by rw [e,event_true le],e⟩
  · rintro ⟨⟨i,z⟩,ok,rfl⟩
    refine ⟨i,⟨z,rfl⟩,?_⟩
    by_contra h
    rw [event_false h] at ok
    norm_num at ok

theorem bucket (n L : ℕ) (ht : 0 < θ) (hx : 0 < ξ) :
    let l := lg L
    let p := Params.bits (1/θ)
    let s := Params.bits (1/ξ)
    let P := plan n L θ
    let J := repetitions θ ξ
    Fintype.card (Fin J × Position P) ≤ (s+p*2)*2^(4*l+2*over n+18+p*2) ∧
    Fintype.card (Slot P J) ≤ (s+p*2)*2^(2*l+over n+12+p*2) ∧
    Implemented (Arithmetic.bound n (l+p+1) ξ) (uniform (Fin J → Tape P))
      (sites P) (record P L) ∧
    ∀ f, Bounded f → (uniform (Fin J → Tape P)).prob (fun v =>
      missing L θ f (run P L f v)) ≤ ξ := by
  let l := lg L
  let p := Params.bits (1/θ)
  let s := Params.bits (1/ξ)
  let P := plan n L θ
  let J := repetitions θ ξ
  let R := Arithmetic.bound n (l+p+1) ξ
  have a : 1/θ ≤ (2:ℝ)^p := Params.bits_le.mp le_rfl
  have b : 1/ξ ≤ (2:ℝ)^s := Params.bits_le.mp le_rfl
  obtain ⟨q,v⟩ := Cost.bucket n (lg_bound L) ht a b
  refine ⟨q,by simpa only [Slot,Fintype.card_prod,Fintype.card_fin,Word,
    Fintype.card_fun,Fintype.card_bool] using v,?_,fun _ f => find_short L ht hx f⟩
  have o : over n ≤ dim n := c2 Nat.lt_two_pow_self.le
  obtain ⟨hn,hd⟩ := Arithmetic.room n (l+p+1) ξ
  have hq : P.q ≤ R := grow (Dynamic.bin_bound (lg_bound L)) (by unfold l; omega)
  have hl : 2^P.l ≤ R := grow (pow2 (buckets n (lg_bound L) ht a)) (by unfold l; omega)
  have hr : J ≤ R := by
    have u : s ≤ 2^conf ξ := lg_bound s
    have m : p*2 ≤ 2^(p+1) := times Nat.lt_two_pow_self.le (by decide : 2 ≤ 2^1)
    exact (Cost.repeats ht a b).trans
      (grow (plus (grow u (by omega : _ ≤ conf ξ + (p+1))) (grow m (by omega))) (by omega))
  have draw := ((Dynamic.affine P ⟨_,rfl⟩ hq hn hl).array J).up (Dynamic.times_le hr le_rfl)
  apply implement draw (by decide) (sites_uniform P)
  · exact fun h j => Dynamic.grow ((h j.1).sites j.2) (by decide)
  intro X S t h y _ hy _ o
  have d : Arithmetic.Bits S R 13 (fun x => entry P (t x) (y x) o.1) :=
    Dynamic.decode (h o.1.1) (Set.Subset.refl _) hd hq hl
      (v := fun x i z => y x (o.1.1,i,z)) (fun _ _ => hy _) _
  rcases o with ⟨j,_|i⟩
  · exact (Arithmetic.short_test d hn L).up (by decide)
  · exact (d i).up (by decide)

end DNF.Access

import DNF.Trees

/-! Encoding a failed common-tree bound. The three markers start a new
phase, start a new term, or continue the current term. `state.h` overrides
the actual answers by the local ones until the next phase starts. -/
noncomputable section
open Finset
namespace DNF.Switch
open Restriction
variable {n m t a j c l : ℕ} {C : Family n m}

structure State (n m : ℕ) where
  id : Fin m
  term : Pattern n
  h : Mask n

abbrev Action (t : ℕ) := Fin 3 × Fin t × Bool × Bool

def prepare (C : Family n m) (s : State n m) (k : Fin 3)
    (ids : List (Fin m)) (q : Mask n) : State n m × List (Fin m) :=
  if k = 0 then (s,ids)
  else if k = 1 then
    (⟨s.id,(first (C s.id) (overlay s.h q)).getD s.term,s.h⟩,ids)
  else
    let u := ids.headD s.id
    (⟨u,(first (C u) q).getD s.term,blank⟩,ids.tail)

def decode (C : Family n m) : List (Action t) → State n m → List (Fin m) → Mask n → Mask n
  | [], _, _, q => q
  | (k,z,b,y)::w, s, ids, q =>
    let (v,next) := prepare C s k ids q
    match v.term.vars.toList[z.val]? with
    | none => q
    | some i =>
      Function.update (decode C w {v with h := put v.h i b} next (put q i y)) i none

variable {s : State n m} {r : Mask n} {S : Finset (Fin n)}

def compatible (s : State n m) (S : Finset (Fin n)) (q : Mask n) :=
  ∀ i ∈ S, q i = none ∨ q i = some (s.term.val i)

structure Legal (C : Family n m) (t : ℕ) (s : State n m) (r : Mask n)
    (S : Finset (Fin n)) (c : ℕ) : Prop where
  sync : ∀ i, r i = none → s.h i = none
  size : s.term.vars.card ≤ t
  pending : ∀ i ∈ S, i ∈ s.term.vars ∧ r i = none
  hard : ∀ d, c = d+1 → ¬Tree (Fixed (cnf (C s.id))) (overlay s.h r) d

private theorem start_term (width : Width C t)
    (sync : ∀ i, r i = none → s.h i = none)
    (hard : ¬Tree (Fixed (cnf (C s.id))) (overlay s.h r) c) :
    ∃ T S, S.Nonempty ∧ Legal C t {s with term := T} r S (c+1) ∧
      ∀ q, Ext r q → compatible {s with term := T} S q →
        first (C s.id) (overlay s.h q) = some T := by
  obtain ⟨T,hf,ne⟩ := first_hard hard
  obtain ⟨hm,hp,he⟩ := first_info hf
  have mem (i) (hi : i ∈ (T.rest (overlay s.h r)).vars) :
      i ∈ T.vars ∧ r i = none := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    refine ⟨hi,?_⟩
    cases hh : s.h i <;> simp [overlay,hh] at hv
    exact hv
  refine ⟨T,_,ne,⟨sync,width _ _ hm,mem,fun d e => by
    cases Nat.succ.inj e; exact hard⟩,fun q eq ok => he _ (eq.overlay_left _) ?_⟩
  intro i hi
  rcases hp i hi with h|h
  · have hq := ok i (mem_filter.mpr ⟨hi,h⟩)
    have hv := sync i (mem i (mem_filter.mpr ⟨hi,h⟩)).2
    simpa [overlay,hv] using hq
  · exact .inr (eq.overlay_left _ _ _ h)

theorem advance (width : Width C t) (bad : ¬Tree (Ready C a) r (j+1))
    (old : Legal C t s r S c) (room : j+1 ≤ l*(a+1)+c) :
    ∃ (v : State n m) (A : Finset (Fin n)) (d p : ℕ) (k : Fin 3)
      (push : List (Fin m) → List (Fin m)),
      A.Nonempty ∧ Legal C t v r A d ∧ j+1 ≤ p*(a+1)+d ∧
      (∀ ids, ids.length = p → (push ids).length = l) ∧
      (∀ q, Ext r q → compatible v A q →
        compatible s S q ∧ ∀ ids, prepare C s k (push ids) q = (v,ids)) := by
  by_cases ne : S.Nonempty
  · exact ⟨s,S,c,l,0,id,ne,old,room,fun _ h => h,
      fun _ _ h => ⟨h,fun _ => rfl⟩⟩
  have empty (q) : compatible s S q := fun i h => (ne ⟨i,h⟩).elim
  cases c with
  | succ c =>
    obtain ⟨T,A,ha,hv,ok⟩ := start_term width old.sync (old.hard c rfl)
    exact ⟨_,A,c+1,l,1,id,ha,hv,room,fun _ h => h,fun q e h =>
      ⟨empty q,fun ids => by simp [prepare,ok q e h]⟩⟩
  | zero =>
    cases l with
    | zero => simp at room
    | succ l =>
      have nr : ¬Ready C a r := fun h => bad (.leaf h)
      unfold Ready at nr
      push_neg at nr
      obtain ⟨i,hi⟩ := nr
      let s' : State n m := ⟨i,s.term,blank⟩
      obtain ⟨T,A,ha,hv,ok⟩ := start_term (s := s') (r := r) width (fun _ _ => rfl) hi
      rw [Nat.succ_mul,add_zero] at room
      exact ⟨_,A,a+1,l,2,List.cons i,ha,hv,room,fun ids h => by simp [h],fun q e h =>
        ⟨empty q,fun ids => by
          have he : first (C i) q = some T := ok q e h
          simp [prepare,he,s']⟩⟩

theorem continue_term (ok : Legal C t s r S c) {i : Fin n} (hi : i ∈ S) (y : Bool) :
    ∃ b, Legal C t {s with h := put s.h i b} (put r i y) (S.erase i) (c-1) := by
  have free := (ok.pending i hi).2
  have choice : ∃ b, ∀ d, c-1 = d+1 →
      ¬Tree (Fixed (cnf (C s.id))) (put (overlay s.h r) i b) d := by
    by_cases h : 2 ≤ c
    · have hk := ok.hard (c-2+1) (by omega)
      obtain ⟨b,hb⟩ := Tree.bad_answer hk i (by simp [overlay,ok.sync i free,free])
      exact ⟨b,fun d e => by rw [show d = c-2 by omega]; exact hb⟩
    · exact ⟨false,fun d e => by omega⟩
  obtain ⟨b,hb⟩ := choice
  refine ⟨b,⟨?_,ok.size,?_,?_⟩⟩
  · intro k hk
    by_cases h : k = i
    · simp [h] at hk
    · rw [put_other _ _ h] at hk
      exact (put_other _ _ h).trans (ok.sync k hk)
  · intro k hk
    obtain ⟨ne,hm⟩ := mem_erase.mp hk
    exact ⟨(ok.pending k hm).1,(put_other _ _ ne).trans (ok.pending k hm).2⟩
  · simpa only [overlay_put] using hb

def weight (p : ℝ) (r : Mask n) := ∏ i, wt (1-p) (r i)

theorem weight_ratio {p : ℝ} (hp : p < 1) {i : Fin n} (hi : r i = none) (x y : Bool) :
    weight p r = 2*p/(1-p)*weight p (put r i x) ∧
    weight p (put r i x) = weight p (put r i y) := by
  have e (b : Bool) :
      weight p (put r i b) = (∏ k ∈ univ.erase i, wt (1-p) (r k))*((1-p)/2) := by
    rw [weight,← prod_erase_mul _ _ (mem_univ i),put_self,wt]
    congr 1
    exact prod_congr rfl fun k hk => by rw [put_other _ _ (mem_erase.mp hk).1]
  rw [e,e]
  refine ⟨?_,rfl⟩
  rw [weight,← prod_erase_mul _ _ (mem_univ i),hi,wt]
  have := sub_pos.mpr hp
  field_simp
  ring

theorem encode {p : ℝ} (hp : p < 1) (width : Width C t)
    (bad : ¬Tree (Ready C a) r j) (old : Legal C t s r S c)
    (room : j ≤ l*(a+1)+c) :
    ∃ (w : List (Action t)) (ids : List (Fin m)) (q : Mask n),
      w.length = j ∧ ids.length = l ∧ Ext r q ∧ compatible s S q ∧
      decode C w s ids q = r ∧ weight p r = (2*p/(1-p))^j * weight p q := by
  induction j generalizing s r S c l with
  | zero =>
    exact ⟨[], List.replicate l s.id, r, rfl, List.length_replicate,fun _ _ h => h,
      fun i hi => .inl (old.pending _ hi).2,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨v,A,d,L,k,push,⟨i,hi⟩,ok,le,plen,prep⟩ := advance width bad old room
    obtain ⟨hm,free⟩ := ok.pending i hi
    obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp (mem_toList.mpr hm)
    have hz' : z < t := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hz).choose
      (by simpa using ok.size)
    obtain ⟨y,hy⟩ := Tree.bad_answer bad i free
    obtain ⟨b,hb⟩ := continue_term ok hi y
    obtain ⟨w,ids,q,hw,hlen,ext,compat,dec,ratio⟩ := ih hy hb (l := L) (by omega)
    let x := v.term.val i
    let q' := put q i x
    have eq : Ext r q' := by
      intro j z h
      have ne : j ≠ i := fun e => by simp [e,free] at h
      unfold q'
      rw [put_other _ _ ne]
      exact ext _ _ (by rw [put_other _ _ ne,h])
    have hc : compatible v A q' := by
      intro j hj
      by_cases e : j = i
      · simp [q',e,x]
      · unfold q'
        rw [put_other _ _ e]
        exact compat j (mem_erase.mpr ⟨e,hj⟩)
    obtain ⟨fin,hprep⟩ := prep q' eq hc
    have hq : put q' i y = q := by
      have ey : q i = some y := ext i y (put_self _ _ _)
      simp only [q',put,Function.update_idem,← ey,Function.update_eq_self]
    refine ⟨(k,⟨z,hz'⟩,b,y)::w,push ids,q',by simp [hw],plen ids hlen,eq,fin,?_,?_⟩
    · simp only [decode,hprep,hz,hq,dec]
      simp only [put,Function.update_idem,← free,Function.update_eq_self]
    · have hq' : weight p q' = weight p q := by
        have ey : q i = some y := ext i y (put_self _ _ _)
        let q0 := Function.update q i none
        have h := (weight_ratio (r := q0) (i := i) hp (by simp [q0]) x y).2
        simpa only [q0,put,Function.update_idem,← ey,Function.update_eq_self] using h
      rw [(weight_ratio hp free y y).1,ratio,hq',pow_succ']
      ring

end DNF.Switch

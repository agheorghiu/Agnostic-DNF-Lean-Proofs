import DNF.Dictionary

/-! Local truth tables suffice to decode even ill-formed descriptions.
At a hit instruction extensional equality in `branch` is tested on the
first k coordinates. The lexicographic menu needs no global counting. -/
noncomputable section
open Finset Classical
namespace DNF.Naming
open Restriction Description
variable {n k D : ℕ} {F : Region n} {J : Names n}

theorem lit_scope (r : List (Lit k)) : (literals r : Names n) ⊆ first n k := by
  intro i hi
  obtain ⟨a,_,_⟩ := (mem_filter.mp hi).2
  exact first_mem.mpr a

theorem check_scope (r : List (Lit k)) : onVars (check r : Region n) (literals r) := by
  intro x y e hx i h b hb
  exact (e i (mem_filter.mpr ⟨mem_univ _,h,b,hb⟩)).symm.trans (hx i h b hb)

theorem scope_decode (O : Order n D) (u : List (Token k)) :
    let st := decode O u
    onVars st.1 st.2.1 ∧ st.2.1 ⊆ first n k ∧ st.2.2.length ≤ u.length := by
  induction u with
  | nil => simp [decode,start,onVars]
  | cons a u ih =>
    change let st := consume O a (decode O u)
           onVars st.1 st.2.1 ∧ st.2.1 ⊆ first n k ∧ st.2.2.length ≤ (a::u).length
    obtain ⟨dep,sub,sz⟩ := ih
    generalize decode O u = st at *
    obtain ⟨F,J,r⟩ := st
    rcases a with _|⟨_|(_|_),i⟩
    · exact ⟨dep,sub,Nat.le_succ_of_le sz⟩
    · exact ⟨dep,sub,Nat.succ_le_succ sz⟩
    · refine ⟨?_,union_subset sub (lit_scope _),Nat.zero_le _⟩
      rintro x y e ⟨hx,h⟩
      exact ⟨dep x y (fun j hj => e _ (mem_union_left _ hj)) hx,
        fun hy => h (check_scope _ y x (fun j hj => (e _ (mem_union_right _ hj)).symm) hy)⟩
    · refine ⟨?_,sub,Nat.zero_le _⟩
      rintro x y e ⟨j,hj,hx⟩
      exact ⟨j,hj,(O F J).child_local dep j x y e hx⟩

theorem equal_local (h : onVars F (first n k)) {G : Region n}
    (g : onVars G (first n k)) :
    F = G ↔ ∀ x : Word k, F (load x) ↔ G (load x) := by
  refine ⟨fun e => by simp [e], fun eq => ?_⟩
  funext y
  let x : Word k := fun j => if h : j.val < n then y ⟨_,h⟩ else false
  have e (i) (hi : i ∈ first n k) : load x i = y i := by
    simp [load,x,first_mem.mp hi,i.isLt]
  exact propext ⟨fun a => g _ _ e ((eq x).mp (h _ _ (fun i hi => (e i hi).symm) a)),
    fun a => h _ _ e ((eq x).mpr (g _ _ (fun i hi => (e i hi).symm) a))⟩

theorem local_branch (M : Menu D F J) (h : J ⊆ first n k) (r : List (Lit k)) (x : Word n) :
    branch M r x ↔ ∃ i, (∀ y : Word k, (M.item i).holds (load y) ↔ check r (load y : Word n))
      ∧ M.child i x := by
  apply exists_congr; intro i
  apply and_congr_left; intro _
  apply equal_local
  · intro y z e hy a ha
    exact (e _ (h ((M.valid i).1 ha))).symm.trans (hy _ ha)
  · exact fun y z e => check_scope r y z (fun a ha => e a (lit_scope _ ha))

def counted (D : ℕ) (F : Region n) (J : Names n) :=
  ((patterns J.card).map (literalSet J)).filter fun T =>
    decide (0 < T.vars.card ∧ T.vars.card ≤ D ∧ hits J (meet F T)*2^(32*D) < hits J F)

theorem table_menu (h : onVars F J) : menuList D F J = counted D F J := by
  unfold menuList counted
  apply List.filter_congr
  intro T ht
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  simp only [count_rare h _ (show (literalSet J r).vars ⊆ J from filter_subset _ _)]

theorem decoder_bounds (u : List (Token k)) (hd : D ≤ k) :
    let st := decode (canonical n D) u
    let G := push (sort st.2.1) st.1
    let K := st.2.1.image (sort st.2.1)
    menuList D G K = counted D G K ∧ (patterns K.card).length ≤ 3^k ∧
    (canonical n D st.1 st.2.1).m ≤ 3^k ∧
    Fintype.card (K → Bool) ≤ 2^k ∧
    ∀ T, hits K (meet G T)*2^(32*D) ≤ 2^(33*k) := by
  dsimp only
  generalize h : decode (canonical n D) u = st
  have d := scope_decode (canonical n D) u
  rw [h] at d
  obtain ⟨dep,sub,_⟩ := d
  have c : st.2.1.card ≤ k := by
    let f (i : st.2.1) : Fin k := ⟨i.val.val,first_mem.mp (sub i.property)⟩
    have inj : Function.Injective f := fun i j e => Subtype.ext (Fin.ext (congrArg (@Fin.val k) e))
    simpa using Fintype.card_le_of_injective f inj
  have e := card_image_of_injective st.2.1 (sort st.2.1).injective
  refine ⟨table_menu (fun x y he => dep _ _ (fun i hi =>
    he _ (mem_image_of_mem _ hi))),?_,(menu_size _ _ _).trans (Nat.pow_le_pow_right (by decide) c),
    ?_,?_⟩
  · rw [pattern_count,e]; exact Nat.pow_le_pow_right (by decide) c
  · simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,e]
    exact Nat.pow_le_pow_right (by decide) c
  · intro T
    refine (Nat.mul_le_mul_right _ (hit_bound _ _)).trans ?_
    rw [← pow_add,e]; exact Nat.pow_le_pow_right (by decide) (by omega)

end DNF.Naming

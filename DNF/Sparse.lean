import DNF.Petals
import DNF.Avoidance

/-! Disjoint explicit CNFs. We count terminal regions using the same
first-hit argument as for descriptions: only the branches which force
a core contribute literals to a path certificate. -/
noncomputable section
open Finset Real
namespace DNF.Sparse
open Restriction Description
variable {n D j u : ℕ} {F : Family n} {T H U : Clause n}
  {C : List (Pattern n)} {O : Order n D}

def limit (D u : ℕ) := 128*D^3*M D^(D-1)*u
def length (C : List (Pattern n)) := (C.map fun t => t.vars.card).sum
def Explicit (D u : ℕ) (Q : Region n) :=
  ∃ C : List (Pattern n), (∀ T ∈ C, T.vars.card ≤ D) ∧ length C ≤ limit D u ∧
    Q = satisfies C

def zone (F : Family n) (U : Clause n) : Region n := fun x => avoids F x ∧ hit U x
abbrev Result (C : List (Pattern n)) (O : Order n D) (u : ℕ) (F : Family n) (U : Clause n) :=
  Cover C O u (zone F U) (hit U) (Explicit D u)

theorem available (hd : 1 ≤ D) (h : Good D F) (live : ¬tiny u (zone F U)) :
    mass D F ≤ 128*D*u := by
  have le : prob (zone F U) ≤ prob (avoids F) := Law.prob_mono _ fun _ e => e.1
  have a : exp (-(2*(u:ℝ))) ≤ 1/(2:ℝ)^(2*u) := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (2:ℝ)*u = ((2*u:ℕ):ℝ) * 1 by push_cast; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have b : 1/(2:ℝ)^(2*u) ≤ prob (zone F U) :=
    (div_le_iff₀ (by positivity)).mpr (le_of_not_gt live)
  have k := exp_le_exp.mp (a.trans (b.trans (le.trans (measure hd h))))
  have q : mass D F/(64*D) ≤ 2*u := by linarith
  linarith [(div_le_iff₀ (by positivity : (0:ℝ)<64*D)).mp q]

theorem count (hd : 1 ≤ D) (h : Good D F) (le : mass D F ≤ 128*D*u) :
    F.card ≤ 128*D*M D^(D-1)*u := by
  have a : (F.card:ℝ)*z D D ≤ mass D F := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := F)
      (fun T ht => zm hd (h.valid T ht).2.1)
  have k := mul_le_mul_of_nonneg_right (a.trans le) (pow_nonneg (pos hd).le (D-1))
  have e : z D D * base D^(D-1) = 1 := by
    have q := step hd (D-1) 1
    rw [Nat.sub_add_cancel hd] at q
    rw [q,z,pow_one,mul_div_cancel₀ _ (pos hd).ne']
  rw [mul_assoc,e,mul_one,mul_right_comm] at k
  unfold base at k
  exact_mod_cast k

open Classical in
def asPattern (T : Clause n) : Pattern n :=
  ⟨vars T,if e : ∃ x, hit T x then Classical.choose e else fun _ => false⟩
def unit (a : Lit n) : Pattern n := ⟨{a.1},fun _ => !a.2⟩

theorem explicit_zone (hd : 1 ≤ D) (h : Good D F) (le : mass D F ≤ 128*D*u)
    (sz : U.card ≤ u) (small : D = 1 → U.card = 0) : Explicit D u (zone F U) := by
  let L := F.toList.map asPattern ++ U.toList.map unit
  have hw (T) (ht : T ∈ L) : T.vars.card ≤ D := by
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp ht
      exact card_image_le.trans (h.valid _ (mem_toList.mp ha)).2.1
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      simpa [unit] using hd
  refine ⟨L,hw,?_,?_⟩
  · have k := List.sum_le_card_nsmul (L.map fun t => t.vars.card) D (by
      intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact hw a ha)
    simp only [nsmul_eq_mul,List.length_map,List.length_append,L,length_toList] at k
    refine k.trans ?_
    have cf := count hd h le
    by_cases d : D = 1
    · simpa [d,small d,limit] using cf
    have a : 1 ≤ M D^(D-1) := one_le_pow₀ (by
      unfold M; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    have z1 := Nat.mul_le_mul_right u a
    have z2 : 2*D ≤ D^2 := by nlinarith [show 2 ≤ D by omega]
    have b : F.card + U.card ≤ 128*D^2*M D^(D-1)*u := by
      nlinarith [Nat.mul_le_mul_right (M D^(D-1)*u) z2,
        Nat.le_mul_of_pos_left (M D^(D-1)*u) hd]
    exact (Nat.mul_le_mul_right D b).trans_eq (by unfold limit; ring)
  · funext x
    have e (A) (ha : A ∈ F) : (asPattern A).holds = hit A := by
      have b := (h.valid _ ha).2.2
      rw [asPattern,dif_pos b]; exact (pattern _ (Classical.choose_spec b)).2.symm
    have p (a : Lit n) : ¬(unit a).holds x ↔ x a.1 = a.2 := by
      simp [unit,Pattern.holds]
    simp only [zone,satisfies,L,List.mem_append,List.mem_map,mem_toList]
    refine propext ⟨?_,?_⟩
    · rintro ⟨a,b⟩ T (⟨A,ha,rfl⟩|⟨i,hi,rfl⟩)
      · rw [e A ha]; exact a _ ha
      · exact (p i).mpr (b i hi)
    · exact fun a => ⟨fun A ha => by rw [← e A ha]; exact a _ (.inl ⟨A,ha,rfl⟩),
        fun i hi => (p _).mp (a _ (.inr ⟨i,hi,rfl⟩))⟩

theorem finish (size : 8*U.card ≤ u)
    (done : tiny u (zone F U) ∨ Explicit D u (zone F U) ∧ ∀ x, zone F U x → satisfies C x) :
    Nonempty (Result C O u F U) := by
  refine terminal_for (S := vars U) ?_ ((Nat.mul_le_mul_left _ card_image_le).trans size)
    done ?_
  · exact fun x hx y e a ha => (e _ (mem_image_of_mem _ ha)).trans (hx.2 _ ha)
  · intro x y hx hy i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (hx.2 a ha).trans (hy.2 a ha).symm

theorem split (left : Result C O u (put F {H}) U)
    (right : Result C O u (put F (petals F j H)) (U ∪ H)) :
    Nonempty (Result C O u F U) := by
  let L := Sum.elim left.leaf right.leaf
  let P := Sum.elim left.tag right.tag
  refine ⟨⟨left.I ⊕ right.I,L,P,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro (i|i)
    · exact left.small i
    · exact right.small i
  · rintro (i|i) x hx
    · have t := left.below i _ hx
      exact ⟨((swap_one _ _ _).mp t.1).1,t.2⟩
    · have t := right.below i _ hx
      exact ⟨((swap_in _ _ _).mp t.1).1,hit_sub subset_union_left t.2⟩
  · rintro (i|i)
    · exact left.inside i
    · exact right.inside i
  · rintro (i|i) x hx
    · exact left.path i _ hx
    · exact hit_sub subset_union_left (right.path i _ hx)
  · rintro (i|i) (j|j) ne x y hx hy ⟨a,b⟩
    · exact left.separate _ _ (fun e => ne (by rw [e])) _ _ hx hy ⟨a,b⟩
    · exact ((swap_one _ _ _).mp (left.below i _ hx).1).2
        (hit_sub subset_union_right (right.path j _ b))
    · exact ((swap_one _ _ _).mp (left.below j _ hy).1).2
        (hit_sub subset_union_right (right.path i _ a))
    · exact right.separate _ _ (fun e => ne (by rw [e])) _ _ hx hy ⟨a,b⟩
  · rintro (i|i)
    · exact left.final _
    · exact right.final _
  · rintro x ⟨a,b⟩ hc
    by_cases hx : hit H x
    · obtain ⟨i,hi⟩ := right.cover x ⟨(Core.right_eq hx).mpr a,
        by simpa only [hit,forall_mem_union] using And.intro b hx⟩ hc
      exact ⟨.inr i,hi⟩
    · obtain ⟨i,hi⟩ := left.cover x ⟨(swap_one _ _ _).mpr ⟨a,hx⟩,b⟩ hc
      exact ⟨.inl i,hi⟩

def signed (T : Pattern n) : Clause n := T.vars.image (fun i => (i,T.val i))
theorem signed_hit (T : Pattern n) (x) : hit (signed T) x ↔ T.holds x := by
  simp only [signed,hit,forall_mem_image,Pattern.holds]

theorem jump (hd : 1 ≤ D) :
    2048*D*(D:ℝ) ≤ base D/(16*D) := by
  rw [le_div_iff₀ (by positivity)]
  have h : (16:ℝ)*D ≥ 1 := by linarith [show (1:ℝ) ≤ D by exact_mod_cast hd]
  have e := pow_le_pow_right₀ h (by decide : 4 ≤ 8)
  simp only [base,M,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) D) 3)
    (sub_nonneg.mpr (show (1:ℝ) ≤ D by exact_mod_cast hd))]

theorem build (hd : 1 ≤ D) (hu : 16*D ≤ u) (hw : ∀ T ∈ C, T.vars.card ≤ D)
    (fuel : ℕ) (h : Good D F) (room : 128*D*(u:ℝ) < mass D F + fuel*(z D D/2))
    (size : 8*U.card ≤ u) (small : D = 1 → U.card = 0)
    (tags : 2048*D*(U.card:ℝ) ≤ mass D F) :
    Nonempty (Result C O u F U) := by
  induction fuel generalizing F U with
  | zero =>
    refine finish size (.inl ?_)
    by_contra live
    rw [Nat.cast_zero,zero_mul,add_zero] at room
    exact (not_le.mpr room) (available hd h live)
  | succ fuel ih =>
    by_cases drop : tiny u (zone F U)
    · exact finish size (.inl drop)
    have a := available hd h drop
    have s16 : 16*U.card ≤ u := by
      have r : (16:ℝ)*U.card ≤ u := by
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 128*D)
        linarith
      exact_mod_cast r
    have more (G : Family n) (k : mass D F + z D D/2 ≤ mass D G) :
        128*D*(u:ℝ) < mass D G + fuel*(z D D/2) := by
      rw [Nat.cast_succ] at room; linarith
    by_cases quiet : ∀ j, Quiet D F j
    · by_cases stop : ∀ x, zone F U x → satisfies C x
      · exact finish size (.inr ⟨explicit_zone hd h a (by omega) small,stop⟩)
      unfold satisfies at stop
      push_neg at stop
      obtain ⟨x,hx,T,ht,t⟩ := stop
      by_cases he : T.vars = ∅
      · have none (x) (h : satisfies C x) : False := h T ht (by simp [Pattern.holds,he])
        exact ⟨⟨Empty,Empty.elim,Empty.elim,by simp,by simp,by simp,by simp,by simp,by simp,
          fun x _ hc => (none x hc).elim⟩⟩
      have e : (signed T).card = T.vars.card :=
        card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
      have v : Valid D (signed T) := ⟨by rw [e]; exact card_pos.mpr (nonempty_iff_ne_empty.mpr he),
        e.le.trans (hw _ ht),x,(signed_hit _ _).mpr t⟩
      obtain ⟨hg,mg⟩ := singleton hd h v (quiet _)
        (fun B hb sub => hx.1 B hb (hit_sub sub ((signed_hit _ _).mpr t)))
      obtain ⟨q⟩ := ih hg (more _ mg) size small (by linarith [zp hd D])
      exact ⟨{q with
        below := fun i y hy => ⟨((swap_one _ _ _).mp (q.below i y hy).1).1,(q.below i y hy).2⟩
        cover := fun y hy hc => q.cover y ⟨(swap_one _ _ _).mpr
          ⟨hy.1,fun z => hc T ht ((signed_hit T y).mp z)⟩,hy.2⟩ hc}⟩
    obtain ⟨j,H,c⟩ := find quiet
    obtain ⟨hl,ml⟩ := c.left hd h
    obtain ⟨hr,mr⟩ := c.right hd h
    obtain ⟨l⟩ := ih hl (more _ ml) size small (by linarith [zp hd D])
    have hj := (c.head hd h).2.1
    have hh := c.hi
    have hp := c.lo
    have le : (U ∪ H).card ≤ U.card+D := (card_union_le _ _).trans (by omega)
    have zz : z D D ≤ 1 := by
      refine (zm hd hd).trans_eq ?_
      rw [z,pow_one,mul_div_cancel₀ _ (pos hd).ne']
    have ju := jump hd
    have mg : mass D F + z D D/2 ≤ mass D (put F (petals F j H)) := by
      have d : (1:ℝ) ≤ D := by exact_mod_cast hd
      nlinarith
    have ts : 2048*D*((U ∪ H).card:ℝ) ≤ mass D (put F (petals F j H)) := by
      have k := mul_le_mul_of_nonneg_left (show ((U ∪ H).card:ℝ) ≤ U.card+D by exact_mod_cast le)
        (by positivity : (0:ℝ) ≤ 2048*D)
      linarith
    obtain ⟨r⟩ := ih hr (more _ mg) (by omega) (by omega) ts
    exact split l r

theorem sparse (hd : 1 ≤ D) (hu : 1024*D^2 ≤ u)
    (C : List (Pattern n)) (hw : ∀ T ∈ C, T.vars.card ≤ D) :
    ∃ (m : ℕ) (L : Fin m → List (Pattern n)), m ≤ 2^u ∧
      (∀ i, (∀ T ∈ L i, T.vars.card ≤ D) ∧ length (L i) ≤ 128*D^3*((16*D)^8)^(D-1)*u) ∧
      (∀ i j x, satisfies (L i) x → satisfies (L j) x → i = j) ∧
      (∀ x, ∑ i, cnf (L i) x ≤ cnf C x) ∧
      (uniform _).avg (fun x => cnf C x - ∑ i, cnf (L i) x) ≤ 1/2^u := by
  classical
  have good : Good D (∅ : Family n) :=
    ⟨by simp,by simp,fun H _ _ _ => by
      simpa [atWidth,star,level,mass] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (qp hd H.card).le⟩
  obtain ⟨fuel,f⟩ := exists_nat_gt (128*D*(u:ℝ)/(z D D/2))
  obtain ⟨q⟩ := build (O := Classical.choice (order_exists n D)) (U := ∅)
    hd (by nlinarith) hw fuel good (by simpa [mass] using (div_lt_iff₀ (half_pos (zp hd D))).mp f)
    (by simp) (by simp) (by simp [mass])
  let e := (Fintype.equivFin q.keep).symm
  choose L width len eq using fun i => (q.kept (e i).property).1
  have a (x) : ∑ i, cnf (L i) x = ∑ i ∈ q.keep, event (q.leaf i x) := by
    rw [sum_subtype q.keep (fun i => Iff.rfl)]
    simp_rw [cnf_event,← eq]
    exact e.sum_comp (fun i => event (q.leaf i.val x))
  refine ⟨_,L,by simpa using q.few,fun i => ⟨width i,len i⟩,?_,?_,?_⟩
  · intro i j x hi hj
    rw [← eq] at hi hj
    exact e.injective (Subtype.ext (q.disjoint x _ _ hi hj))
  · intro x; rw [a]; exact q.below_cnf _
  · simp_rw [a]
    exact q.error (by simp [zone,avoids,hit])

end DNF.Sparse

import DNF.Overlap
import DNF.Projection

/-! A direct avoidance estimate on signed literals. Each clause is
activated independently with probability proportional to its charge
times 2^width. Removing the factors that touch a test pattern leaves
its probability unchanged. Induction bounds the cost of restoring them.
This argument does not require a correlation inequality. -/
noncomputable section
open Finset Real
namespace DNF.Sparse
open Restriction
variable {n D : ℕ} {F G : Family n} {H T : Clause n}

def normHit (T : Clause n) (x : Word n) := (2:ℝ)^T.card * event (hit T x)
def charge (D : ℕ) (T : Clause n) := z D T.card / (32*D)
def cost (D : ℕ) (T : Clause n) (x : Word n) := charge D T * normHit T x
def soft (D : ℕ) (F : Family n) (x : Word n) := ∏ T ∈ F, (1-cost D T x)
def Z (D : ℕ) (F : Family n) := (uniform _).avg (soft D F)
def test (D : ℕ) (F : Family n) (T : Clause n) :=
  (uniform _).avg fun x => normHit T x * soft D F x

theorem nh (T : Clause n) (x : Word n) : 0 ≤ normHit T x :=
  mul_nonneg (by positivity) (event_nonneg _)

theorem cp (hd : 1 ≤ D) (T : Clause n) : 0 < charge D T :=
  div_pos (zp hd _) (by positivity)

theorem cn (hd : 1 ≤ D) (T : Clause n) (x : Word n) : 0 ≤ cost D T x :=
  mul_nonneg (cp hd _).le (nh _ _)

theorem cl (hd : 1 ≤ D) (v : Valid D T) (x : Word n) : cost D T x ≤ 1 := by
  have a : z D T.card * 2^T.card ≤ 2 := by
    have h : (1:ℝ) ≤ D := by exact_mod_cast hd
    have hb := pos hd
    rw [z,mul_assoc,← mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (by rw [div_mul_eq_mul_div,div_le_one hb]; linarith [big hd]) v.1) hb.le).trans ?_
    rw [pow_one]; exact le_of_eq (by field_simp)
  unfold cost normHit
  rw [← mul_assoc]
  refine (mul_le_of_le_one_right (mul_nonneg (cp hd _).le (by positivity))
    (event_le _)).trans ?_
  rw [charge,div_mul_eq_mul_div,div_le_one (by positivity)]
  linarith [show (1:ℝ) ≤ D by exact_mod_cast hd]

theorem sn (hd : 1 ≤ D) (h : Good D F) (x) : 0 ≤ soft D F x :=
  prod_nonneg fun _ ht => sub_nonneg.mpr (cl hd (h.valid _ ht) _)

theorem zn (hd : 1 ≤ D) (h : Good D F) : 0 ≤ Z D F := Law.ge _ (sn hd h)

theorem union_hit (T H : Clause n) (x : Word n) :
    normHit T x * normHit H x = 2^(T ∩ H).card * normHit (T ∪ H) x := by
  have e : hit (T ∪ H) x ↔ hit T x ∧ hit H x := by simp only [hit,forall_mem_union]
  have a : (2:ℝ)^(T ∩ H).card * 2^(T ∪ H).card = 2^T.card * 2^H.card := by
    rw [mul_comm,← pow_add,card_union_add_card_inter,pow_add]
  by_cases t : hit T x <;> by_cases r : hit H x <;> simp [normHit,e,t,r,a]

theorem pattern (u : Word n) (ht : hit T u) :
    (vars T).card = T.card ∧ hit T = (Pattern.mk (vars T) u).holds := by
  refine ⟨card_image_of_injOn (fun a ha b hb eq => Prod.ext eq
    ((ht a ha).symm.trans (by rw [eq,ht b hb]))),?_⟩
  funext x
  refine propext ⟨fun h i hi => ?_,fun h a ha =>
    (h _ (mem_image_of_mem _ ha)).trans (ht _ ha)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (h _ ha).trans (ht _ ha).symm

theorem nh_mean (ht : ∃ x, hit T x) : (uniform _).avg (normHit T) = 1 := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨a,b⟩ := pattern x hx
  unfold normHit
  rw [Law.scale,← prob_event,b,Pattern.probability]
  dsimp only
  rw [a,← mul_pow]; norm_num

theorem independent (T : Clause n) (F : Family n) (D : ℕ) :
    test D (far T F) T = (uniform _).avg (normHit T) * Z D (far T F) := by
  let I := vars T
  have e (x y : Word n) : normHit T (Local.maskBit I x y) = normHit T x := by
    have a (u) (hu : u ∈ T) : Local.maskBit I x y u.1 = x u.1 :=
      if_pos (mem_image_of_mem _ hu)
    have b : hit T (Local.maskBit I x y) ↔ hit T x :=
      forall_congr' fun u => forall_congr' fun hu => by rw [a u hu]
    simp only [normHit,b]
  have f (x y : Word n) : soft D (far T F) (Local.maskBit I x y) = soft D (far T F) y := by
    apply prod_congr rfl
    intro H hh
    have a (u) (hu : u ∈ H) : Local.maskBit I x y u.1 = y u.1 := if_neg
      (fun hi => disjoint_left.mp (mem_filter.mp hh).2 hu ((in_shadow u).mpr hi))
    have b : hit H (Local.maskBit I x y) ↔ hit H y :=
      forall_congr' fun u => forall_congr' fun hu => by rw [a u hu]
    simp [cost,normHit,b]
  rw [test,← Local.uniform_mask I]
  simp only [e,f,Law.mul,Law.scale,Z]

theorem prod_lower (hd : 1 ≤ D) (h : Good D F) (x) :
    1-∑ T ∈ F, cost D T x ≤ soft D F x := by
  induction F using Finset.induction_on with
  | empty => simp [soft]
  | @insert a F out ih =>
    have e := ih (h.sub hd (subset_insert _ _))
    have b := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (cl hd (h.valid a
      (mem_insert_self _ _)) x))
    rw [sum_insert out,soft,prod_insert out]
    refine le_trans ?_ b
    linarith [mul_nonneg (cn hd a x) (sum_nonneg (s := F) fun t _ => cn hd t x)]

theorem split_soft (T : Clause n) (F : Family n) (D : ℕ) (x) :
    soft D F x = soft D (far T F) x * soft D (near T F) x :=
  (prod_filter_mul_prod_filter_not F (fun H => Disjoint H (shadow T)) _).symm

theorem remove (hd : 1 ≤ D) (h : Good D F) (T : Clause n) (x) :
    soft D F x ≤ soft D (far T F) x := by
  rw [split_soft T]
  exact mul_le_of_le_one_right (sn hd (h.sub hd (filter_subset _ _)) _)
    (prod_le_one (fun H hh => sub_nonneg.mpr (cl hd (h.valid _ (mem_filter.mp hh).1) _))
      fun H _ => sub_le_self _ (cn hd _ _))

theorem restore (hd : 1 ≤ D) (h : Good D F) (T : Clause n) (g : Word n → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    (uniform _).avg (fun x => g x * soft D (far T F) x) -
      (∑ H ∈ near T F, charge D H * (uniform _).avg
        (fun x => g x * normHit H x * soft D (far T F) x)) ≤
      (uniform _).avg (fun x => g x * soft D F x) := by
  simp_rw [← Law.scale,← Law.sum,← Law.sub]
  apply Law.mono
  intro x
  rw [split_soft T F]
  have ha := sn hd (h.sub hd (show far T F ⊆ F from filter_subset _ _)) x
  have hb := prod_lower hd (h.sub hd (show near T F ⊆ F from filter_subset _ _)) x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ha) (hg x))
  rw [mul_sub,mul_one,mul_sub, mul_sum, mul_sum]
  exact sub_le_sub_left (sum_le_sum fun _ _ => le_of_eq (by unfold cost; ring)) _

theorem upper (hd : 1 ≤ D) (h : Good D F) (ht : T.card ≤ 2*D) :
    test D F T ≤ 2 * Z D F := by
  induction F using Finset.strongInductionOn generalizing T with
  | _ F ih =>
    let A := far T F
    have hA := h.sub hd (show A ⊆ F from filter_subset _ _)
    have e : test D F T ≤ Z D A := by
      refine le_trans (b := test D A T) (Law.mono _ fun x =>
        mul_le_mul_of_nonneg_left (remove hd h _ _) (nh T x)) ?_
      rw [show A = far T F by rfl,independent]
      apply mul_le_of_le_one_left (zn hd hA)
      by_cases v : ∃ x, hit T x
      · exact (nh_mean v).le
      · push_neg at v
        exact Law.le _ fun x => by simp [normHit,v]
    by_cases a : A = F
    · rw [a] at e; linarith [zn hd h]
    have ss := Finset.ssubset_iff_subset_ne.mpr ⟨show A ⊆ F from filter_subset _ _,a⟩
    have le (H) (hh : H ∈ near T F) :
        charge D H * test D A H ≤ z D H.card * (2*Z D A/(32*D)) := by
      have k := (h.valid _ (mem_filter.mp hh).1).2.1
      refine (mul_le_mul_of_nonneg_left (ih A ss hA (T := H) (by omega)) (cp hd H).le).trans_eq ?_
      unfold charge; ring
    have q := sum_le_sum le
    rw [← sum_mul] at q
    have lim : (∑ H ∈ near T F, charge D H * test D A H) ≤ Z D A/2 := by
      refine q.trans ((mul_le_mul_of_nonneg_right (incidence h hd ht)
        (div_nonneg (mul_nonneg (by norm_num) (zn hd hA)) (by positivity))).trans_eq ?_)
      have : (0:ℝ) < D := by positivity
      field_simp; ring
    have r := restore hd h T (fun _ => 1) (fun _ => zero_le_one)
    simp only [one_mul] at r
    change Z D A - ∑ H ∈ near T F, charge D H * test D A H ≤ Z D F at r
    linarith

theorem lower (hd : 1 ≤ D) (h : Good D F) (v : Valid D T) :
    Z D F/2 ≤ test D F T := by
  let A := far T F
  have hA := h.sub hd (show A ⊆ F from filter_subset _ _)
  let g := fun (H : Clause n) x => normHit T x * normHit H x * soft D A x
  have le (H) (hh : H ∈ near T F) :
      charge D H * (uniform _).avg (g H) ≤
        z D H.card * 2^(T ∩ H).card * (2*Z D A/(32*D)) := by
    have hw := (h.valid _ (mem_filter.mp hh).1).2.1
    have a : (T ∪ H).card ≤ 2*D := by have := v.2.1; have := card_union_le T H; omega
    have eq : (uniform _).avg (g H) = 2^(T ∩ H).card * test D A (T ∪ H) := by
      simp only [g,union_hit,mul_assoc,Law.scale,test]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (upper hd hA a)
      (by positivity)) (cp hd H).le).trans_eq ?_
    unfold charge; ring
  have q := sum_le_sum le
  rw [← sum_mul] at q
  have lim : (∑ H ∈ near T F, charge D H * (uniform _).avg (g H)) ≤ Z D A/2 := by
    refine q.trans ((mul_le_mul_of_nonneg_right (intersection h hd v.2.1)
      (div_nonneg (mul_nonneg (by norm_num) (zn hd hA)) (by positivity))).trans_eq ?_)
    have : (0:ℝ) < D := by positivity
    field_simp; ring
  have r := restore hd h T _ (nh T)
  change test D (far T F) T - ∑ H ∈ near T F, charge D H * (uniform _).avg (g H) ≤
    test D F T at r
  rw [independent,nh_mean v.2.2,one_mul] at r
  have e : Z D F ≤ Z D A := Law.mono _ (remove hd h _)
  unfold A at *
  linarith

theorem decay (hd : 1 ≤ D) (h : Good D F) :
    Z D F ≤ exp (-(mass D F/(64*D))) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Z,mass,sum_empty,zero_div,neg_zero,exp_zero]
    exact Law.le _ fun x => by simp [soft]
  | @insert T F out ih =>
    have hF := h.sub hd (subset_insert _ _)
    have e : Z D (insert T F) = Z D F - charge D T * test D F T := by
      rw [Z,Z,test,← Law.scale,← Law.sub]
      apply Law.congr
      intro x
      simp only [soft,prod_insert out,sub_mul,one_mul,cost,mul_assoc]
    have k := mul_le_mul_of_nonneg_left (lower hd hF (h.valid _ (mem_insert_self _ _)))
      (cp hd T).le
    rw [e,mass,sum_insert out,add_div,neg_add,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hF) (exp_pos _).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg _) (zn hd hF))
    unfold charge at k ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at k ⊢
    linarith

theorem measure (hd : 1 ≤ D) (h : Good D F) :
    Description.prob (avoids F) ≤ exp (-(mass D F/(64*D))) := by
  refine le_trans ?_ (decay hd h)
  rw [Description.prob,prob_event]
  apply Law.mono
  intro x
  by_cases e : avoids F x
  · rw [event_true e]
    exact (prod_eq_one (fun T ht => by simp [cost,normHit,e T ht])).ge
  · rw [event_false e]; exact sn hd h x

end DNF.Sparse

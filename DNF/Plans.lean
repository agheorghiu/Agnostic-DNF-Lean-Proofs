import DNF.Protocol

/-! The validation protocol instantiated with a random prefix of independent
grids, or with a single grid. A uniform filler pads the unused positions
of the random prefix so the whole array has a deterministic length. -/
noncomputable section
namespace DNF.Arithmetic
open Restriction Color Batch Oracle
variable {n R b m L B : ℕ} [NeZero b] [NeZero m] [NeZero L] [NeZero B]
  (A : Algorithm n)

theorem together {X : Type} {μ : Law X} {p q : X → Prop} (h : μ.Supports p)
    (k : μ.Supports q) : μ.Supports (fun x => p x ∧ q x) := by
  classical
  intro f g eq
  refine (h f (fun x => if p x then f x else g x) (fun x hx => (if_pos hx).symm)).trans ?_
  apply k
  intro x hx
  split
  · exact eq _ ⟨by assumption,hx⟩
  · rfl

abbrev Prefix (b m L B : ℕ) [NeZero b] :=
  Σ i : Fin (L^2), History A b m i.val × Fin (2*(L*(B*m^2))) × Word n

def pre (b m L B : ℕ) [NeZero b] [NeZero m] [NeZero L] [NeZero B] :
    Law (Prefix A b m L B) :=
  (uniform _).bind fun i => ((tapes A.tape b m).iid i.val).bind fun a =>
    (uniform _).bind fun j => (uniform _).map fun u => ⟨i,a,j,u⟩

theorem pre_coins (h : (tapes A.tape b m).Coins (RandomBits.gridBudget n R))
    (hl : L^2 ≤ R) (hp : Dyadic L) (ht : Dyadic (B*m^2)) (hb : B*m^2 ≤ 2^(4*R)) :
    (pre A b m L B).Coins (RandomBits.seedBudget n R) := by
  have hi := Law.Coins.fin (hp.pow 2) (hl.trans Nat.lt_two_pow_self.le)
  have pl : L ≤ R := (by nlinarith : L ≤ L^2).trans hl
  have hj := Law.Coins.fin ((show Dyadic 2 from ⟨1,rfl⟩).mul (hp.mul ht))
    (show 2*(L*(B*m^2)) ≤ 2^(1+R+4*R) by
      rw [add_assoc,pow_add,pow_add,pow_one]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (pl.trans Nat.lt_two_pow_self.le) hb))
  exact hi.bind fun i => ((h.iid i.val).up (Nat.mul_le_mul_right _ (i.isLt.le.trans hl))).bind
    fun _ => hj.bind fun _ => (Law.Coins.word _).map _

omit [NeZero m] [NeZero L] [NeZero B] in
def pad (t : Prefix A b m L B) (p : Fin (L^2) × Addresses b A.κ) :=
  if h : p.1.val < t.1.val then address A t.2.1 (⟨p.1.val,h⟩,p.2) else t.2.2.2

def agn (b m L B : ℕ) [NeZero b] [NeZero m] [NeZero L] [NeZero B]
    (hc : A.tape.Commutable) : Plan n where
  Seed := Prefix A b m L B
  Pos := Fin (L^2) × Addresses b A.κ
  draw := pre A b m L B
  swap := by
    unfold pre
    apply Law.Commutable.bind (Law.finite_comm _)
    intro i
    apply Law.Commutable.bind (Law.iid_comm (tape_comm hc) _)
    intro a
    apply Law.Commutable.bind (Law.finite_comm _)
    intro j
    apply Law.Commutable.map (Law.finite_comm _)
  addr := pad A
  marginal := by
    intro p f
    rw [pre,Law.avg_bind]
    conv_rhs => rw [← (uniform (Fin (L^2))).const ((uniform _).avg f)]
    apply Law.congr
    intro i
    by_cases h : p.1.val < i.val
    · simp only [Law.avg_bind,Law.avg_map,pad,dif_pos h,Law.const]
      refine Eq.trans ?_ (uniform_query (b := b) (m := m) (i := i.val) A (⟨p.1.val,h⟩,p.2) f)
      apply Law.congr; intro a
      exact Eq.trans (Law.const _ ((uniform (Word n)).avg
        (fun _ => f (address A a (⟨p.1.val,h⟩,p.2))))) (Law.const _ _)
    · simp only [Law.avg_bind,Law.avg_map,pad,dif_neg h,Law.const]
  K := L^2
  fit t v := predictAt A B L t.2.1 v t.2.2.1
  local_fit := by
    rintro ⟨i,a,j,u⟩ v w h
    have e : state A v a = state A w a := by
      apply depends
      intro x hx
      obtain ⟨⟨p,q⟩,_,rfl⟩ := Finset.mem_image.mp hx
      simpa only [pad,Fin.coe_castLE,dif_pos p.isLt] using h (p.castLE i.isLt.le,q)
    simp only [predictAt,e]

theorem agn_eq (hc : A.tape.Commutable) (hp : Precise B A) (y : Score (Word n)) :
    (agn A b m L B hc).run y = Quadratic.learn (fun _ => A.reconstruct b m) L y := by
  rw [← compiled A hc hp]
  apply Law.same; intro f
  simp only [Plan.run,Plan.sample_table,agn,pre,simulate,Law.avg_bind,Law.avg_map,Law.const]
  apply Law.congr; intro i
  apply Law.congr; intro a
  rw [uniform_comm]
  symm
  exact defer _ _ _ _ (fun v w h => by simp only [predictAt,depends A a v w h])

theorem agn_cert (hc : A.tape.Commutable) [hr : Fact (4 ≤ R)]
    (h : (tapes A.tape b m).Supports (GridCost A.tape b m R))
    (hp : Precise B A) (hb : B*m^2 ≤ 2^(4*R))
    (hq : A.queries b ≤ R) (hl : L^2 ≤ R) {J N} (hj : J ≤ R) (hn : N ≤ R) :
    (agn A b m L B hc).Certified R J N := by
  refine ⟨hr.out,hl,hj,hn,?_⟩
  intro f g eq
  simp only [agn,pre,Law.avg_bind,Law.avg_map]
  apply Law.congr; intro i
  apply Law.iid_support (together h (grid_precision hp)) i.val; intro a ha
  apply Law.congr; intro j
  apply Law.congr; intro u
  apply eq
  intro X S v z prec hv hz
  refine trained A hq hl hb (a := a) (fun j => (ha j).1) (fun j => (ha j).2)
    v prec ?_ hz (i.isLt.le.trans hl) j
  rintro ⟨p,q⟩
  simpa only [agn,pad,Fin.coe_castLE,dif_pos p.isLt] using hv (p.castLE i.isLt.le,q)

def single (b m : ℕ) [NeZero b] [NeZero m] (hc : A.tape.Commutable) : Plan n where
  Seed := Random A.tape b m
  Pos := Addresses b A.κ
  draw := tapes A.tape b m
  swap := tape_comm hc
  addr := site A.tape
  marginal := A.accesses
  K := 1
  fit t v := classify (Color.run A.tape t v)
  local_fit := by
    intro t v w h
    apply congrArg classify
    apply Subtype.ext
    have e : v.val ∘ site A.tape t = w.val ∘ site A.tape t := funext h
    funext x
    rw [← A.evaluates,← A.evaluates,e]

theorem single_eq (hc : A.tape.Commutable) (Y : Hyp (Word n)) :
    (single A b m hc).run (Threshold.label Y) =
      ((A.reconstruct b m).map (fun F => F (Threshold.label Y))).map classify := by
  apply Law.same; intro f
  simp only [Plan.run,Plan.sample_table,single,Plan.deterministic Y (Threshold.label Y) rfl,Algorithm.reconstruct,
    program,Law.avg_bind,Law.avg_map,Law.avg_point]

theorem single_cert (hc : A.tape.Commutable) [hr : Fact (4 ≤ R)]
    (h : (tapes A.tape b m).Supports (GridCost A.tape b m R))
    (hq : A.queries b ≤ R) {J N} (hj : J ≤ R) (hn : N ≤ R) :
    (single A b m hc).Certified R J N :=
  ⟨hr.out,show 1 ≤ R by have := hr.out; omega,hj,hn,fun f g eq =>
    h f g fun a ha => eq a fun v _ prec hv hz => margin_trained _ hq ha v prec hv hz⟩

end DNF.Arithmetic

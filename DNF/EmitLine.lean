import DNF.EmitSearch

/-! The residual loop as a sequence of simultaneous register updates.
The expression for the rest of the loop occurs once, irrespective of the
number of candidates, validation points, and future stored predictions. -/
namespace DNF.Emit
open Restriction Run Run.Finder Update.Search
variable {I S P : Type} {n N T R : ℕ}

def Stable (m : Memory) (R : ℕ) (z : Fin n → Code) (x : Word n) :=
  ∀ u : Memory, u .input = m .input → Bits u R 2 z x

def Input (x : Word n) := store (fun _ _ => 0) .input (bit ∘ x)

abbrev Line (n a : ℕ) := Word a → (Fin n → Code) → Code

def OnLine {κ : ℕ} (R : ℕ) (p : Procedure n κ) (l : Line n p.coins) :=
  ∀ (m : Memory) t v z x, Stable m R z x →
    Good (store m .data v) R 84 (l t z) (p.eval t v x) ∧
    Arithmetic.Fits (2*R) (p.eval t v x:ℝ)

theorem Good.load_other {m u : Memory} {b : Bank} {i : I} [Numbered I]
    {v : ℚ} {a : ℕ} (h : Good m R a (load b i) v) (e : u b = m b) :
    Good u R a (load b i) v := by
  refine ⟨?_,h.2,.read⟩
  rw [← h.1,load,Code.eval,Code.eval,e]

theorem Stable.move {m u : Memory} {z : Fin n → Code} {x : Word n}
    (h : Stable m R z x) (e : u .input = m .input) : Stable u R z x :=
  fun _ g => h _ (g.trans e)

section
variable [hr : Fact (4 ≤ R)]

theorem input_ok (hn : n ≤ R) (x : Word n) :
    Stable (Input x) R (load .input) x :=
  fun _ e i => (Good.loaded .input (bit ∘ x) (hn.trans (Nat.le_succ _)) i).load_other e

theorem Bits.const (x : Word n) : Bits m R 2 (flag ∘ x) x :=
  fun i => (Good.bool (x i)).up (by decide)
end

section
variable [Numbered P] [Numbered I] [Nonempty I]
  (a : Finder n S P I) (p : Search n S P I) (g : Code)

def loop (z : Fin n → Code) : ∀ {T}, Roll S n N T → (Slot P N T → Code) →
    (Option (Slot P N T) → Code) → Code
  | 0,_,_,w => w none
  | T+1,t,d,w =>
    let y := fun j => Code.gate .div (.gate .sub (d (0,j)) (w (some (0,j)))) (.num 2)
    let c := p (t 0).1 (y ∘ Sum.inl)
    let e := cache fun i => Code.gate .div (sum fun j => Code.gate .mul (y (.inr j))
      (c i (flag ∘ (t 0).2 j) (w (some (0,.inr j))))) (.num N)
    let win := choose (fun i => unary .neg (unary .abs (e i)))
    let score := pick win e
    let stop := Code.gate .lt (unary .abs score) (.gate .div (.gate .mul (.num 3) g) (.num 4))
    let next := fun j : Option (Slot P N T) =>
      let v := w (j.map rest)
      let point := j.elim z (fun i => flag ∘ a.site (Fin.tail t) i)
      let q := pick win (fun i => c i point v)
      unary .clip (.gate .add v (.gate .mul (.gate .mul g (unary .sign score)) q))
    .mux stop (w none) (.bind .state (row next)
      (loop z (Fin.tail t) (d ∘ rest) (load .state)))

variable [Fintype P] [Fintype I] [hr : Fact (4 ≤ R)] {γ : ℚ}

structure Checked (m : Memory) (R limit : ℕ) (e : Code) (v : ℚ) (P : ℚ → Prop) : Prop where
  value : e.eval m = v
  size : e.size ≤ limit
  shared : Shared R m e
  output : P v

set_option maxHeartbeats 1600000 in
theorem loop_ok {B : ℕ} [NeZero B] (ok : Correct R a p) (hg : ∀ m, Good m R 4 g γ)
    (integer : Integral a) (hb : B ≤ 2*R) (step : γ = 1/B)
    (hi : Fintype.card I ≤ R) (hn : 1 ≤ N) (m : Memory) (t : Roll S n N T)
    (d : Slot P N T → Code) (v : Slot P N T → ℚ) (w : Option (Slot P N T) → Code)
    (u : Option (Slot P N T) → ℚ) (z : Fin n → Code) (x : Word n)
    (hw : width P N T ≤ R) (hd : ∀ m' : Memory, m' .data = m .data → ∀ i, Good m' R 2 (d i) (v i))
    (hu : ∀ i, Good m R 2 (w i) (u i)) (hu' : ∀ i, Mesh B (u i)) (hx : Stable m R z x) :
    Checked m R (T*R^81 + R^2) (loop a p g z t d w) (a.loop γ x t v u) (Mesh B) := by
  classical
  induction T generalizing m with
  | zero =>
    rw [loop,Finder.loop,zero_mul,zero_add]
    exact ⟨(hu none).1,(hu none).2,(hu none).3,hu' none⟩
  | succ T ih =>
    have sub : width P N T + N ≤ R := by
      rw [Update.Search.width_eq,Nat.succ_mul] at hw
      rw [Update.Search.width_eq]; omega
    have hN : N ≤ R := by omega
    have count : Numbered.size (Option (Slot P N T)) ≤ R := by
      rw [Numbered.count,Fintype.card_option]
      change width P N T + 1 ≤ R; omega
    let y := fun j => Code.gate .div (.gate .sub (d (0,j)) (w (some (0,j)))) (.num 2)
    let r := fun j => (v (0,j)-u (some (0,j)))/2
    have hy (j) : Good m R 4 (y j) (r j) := by
      apply (((hd m rfl (0,j)).two .sub (hu _)).two .div
        (Good.num (by have := hr.out; omega : 2 ≤ R))).revalue
      simp [Arithmetic.Op.apply,r]
    let c := p (t 0).1 (y ∘ Sum.inl)
    let b := a.value (t 0).1 (r ∘ Sum.inl)
    let e := fun i => Code.gate .div (sum fun j => Code.gate .mul (y (.inr j))
      (c i (flag ∘ (t 0).2 j) (w (some (0,.inr j))))) (.num N)
    let f := fun i => (∑ j, r (.inr j) * b i ((t 0).2 j) (u (some (0,.inr j)))) / (N:ℚ)
    have he (i) : Good m R 64 (e i) (f i) :=
      (Good.sum (I := Fin N) (by simpa using hN) fun j =>
        (hy (.inr j)).two .mul (ok m (t 0).1 (y ∘ Sum.inl) (r ∘ Sum.inl) i
          _ _ _ _ (fun _ => hy _) (.const ((t 0).2 j)) (hu _))).two .div (Good.num hN)
    let win := choose (fun i => unary .neg (unary .abs (e i)))
    let idx := minimum (fun i => -|f i|)
    have win_ok (i) : Good m R 69 (win i) (bit (decide (idx = i))) :=
      Good.choose hi (s := fun i => -|f i|) (fun i => ((he i).uni .abs).uni .neg) i
    let score := pick win e
    have hs : Good m R 72 score (f idx) := Good.pick hi win_ok he
    let stop := Code.gate .lt (unary .abs score) (.gate .div (.gate .mul (.num 3) g) (.num 4))
    have ht : Good m R 74 stop (bit (decide (|f idx| < 3*γ/4))) := by
      apply ((hs.uni .abs).lt (((Good.num (by have := hr.out; omega : 3 ≤ R)).two .mul
        (hg m)).two .div (Good.num hr.out))).revalue
      simp [Arithmetic.Op.apply]
    let next := fun j : Option (Slot P N T) =>
      let v := w (j.map rest)
      let point := j.elim z (fun i => flag ∘ a.site (Fin.tail t) i)
      let q := pick win (fun i => c i point v)
      unary .clip (.gate .add v (.gate .mul (.gate .mul g (unary .sign score)) q))
    let new := fun j : Option (Slot P N T) =>
      let v := u (j.map rest)
      bound (v + γ * sign (f idx) * b idx (a.atSite (Fin.tail t) x j) v)
    have hnext (j) : Good m R 77 (next j) (new j) := by
      have point : Bits m R 2 (j.elim z (fun i => flag ∘ a.site (Fin.tail t) i))
          (a.atSite (Fin.tail t) x j) := by
        cases j
        · exact hx _ rfl
        · exact .const _
      have val := hu (j.map rest)
      have test := Good.pick hi win_ok (fun i => ok m (t 0).1 (y ∘ Sum.inl) (r ∘ Sum.inl)
        i _ _ _ _ (fun _ => hy _) point val)
      exact (val.two .add (((hg m).two .mul (hs.uni .sign)).two .mul test)).uni .clip
    let mem := store m .state new
    have mesh (j) : Mesh B (new j) :=
      (hu' _).move step (integer _ _ _ _ _ (hu' _).1) _
    have recOk := ih mem (Fin.tail t) (d ∘ rest) (v ∘ rest) (load .state) new (by omega)
      (fun _ h _ => hd _ (h.trans (store_other (by decide) _ _)) _)
      (Good.loaded _ _ (count.trans (Nat.le_succ _))) mesh (hx.move (store_other (by decide) _ _))
    let body := loop a p g z (Fin.tail t) (d ∘ rest) (load .state)
    rw [loop,Finder.loop]
    simp only [cache_eq]
    change Checked m R _ (Code.mux stop (w none) (.bind .state (row next) body))
      (if |f idx| < 3*γ/4 then u none else a.loop γ x (Fin.tail t) (v ∘ rest) new) (Mesh B)
    constructor
    · rw [Code.eval,ht.1,(hu none).1,Code.eval,row_eval (fun j => (hnext j).1)]
      exact if_congr (by simp) rfl recOk.1
    · have sizes (e f : Code) :
          (Code.mux e f (.bind .state (row next) body)).size =
          e.size + f.size + (((row next).map Code.size).sum + (row next).length + 1 + body.size) + 1 := by
        rw [Code.size,Code.size]
      rw [sizes,Nat.succ_mul]
      have arr := Good.array hnext count
      have l := (ht.up (by decide : 74 ≤ 79)).2
      have s := ((hu none).up (by decide : 2 ≤ 79)).2
      have t1 : body.size ≤ T*R^81+R^2 := recOk.2
      have t2 := Arithmetic.Small.cap R 79
      have t3 := Arithmetic.Small.cap R 80
      norm_num at arr t2 t3
      omega
    · exact .mux ht.3 (hu none).3 (bind_shared (fun j => (hnext j).1)
        (fun j => (hnext j).3) (fun j => ((mesh j).fits hb).up (by unfold bankBits; omega))
        recOk.3)
    · split
      · exact hu' none
      · exact recOk.4

end
end DNF.Emit

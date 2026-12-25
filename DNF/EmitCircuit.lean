import DNF.EmitValidation

/-! Boolean simulation of a generated predictor, pointwise in the
training transcript. A simultaneous binding makes all the resulting
wires available to the body. Both arms of a conditional are charged. -/
noncomputable section
namespace DNF.Emit
open Boolean Restriction
variable {X : Type} {m : X → Memory} {S T : Wires X}
  {cap R a b n : ℕ} {e f : Code} {r : List Code}

def Available (S : Wires X) (cap : ℕ) (m : X → Memory) :=
  ∀ b i, Holds S (cap+1) (fun x => m x b i)

theorem Available.more (h : Available S cap m) (s : Steps S T a) : Available T cap m :=
  fun b i => (h b i).more s

theorem Available.put (h : Available S cap m) (b : Bank)
    (hs : ∀ e ∈ r, Holds S (cap+1) (fun x => e.eval (m x))) :
    Available S cap (fun x => Emit.put (m x) b (r.map (Code.eval (m x)))) := by
  intro c i
  by_cases ec : c = b
  · simp only [Emit.put,if_pos ec,List.getElem?_map]
    cases eq : r[i]? with
    | none => exact Boolean.zero _ _
    | some e => exact hs e (List.mem_of_getElem? eq)
  · simpa only [Emit.put,if_neg ec] using h c i

def Realized (R cap : ℕ) (e : Code) (X : Type) :=
  ∀ {m : X → Memory} {S : Wires X}, Available S cap m → (∀ x, Ready R (m x)) →
    (∀ x, Shared R (m x) e) → Arithmetic.width (bankBits R) e.size ≤ cap →
    Makes S (e.size * Boolean.cost (cap+1)) (fun T => Holds T (cap+1) (fun x => e.eval (m x)))

theorem Realized.gate (o : Arithmetic.Op) (u : Realized R cap e X) (v : Realized R cap f X) :
    Realized R cap (.gate o e f) X := by
  intro m S h hr hs le
  have out (x) := (((hs x).checked (hr x) le).1.up le).sized
  rw [Code.size] at le ⊢
  obtain ⟨_,s,i⟩ := u h hr (fun x => by cases hs x; assumption)
    ((Arithmetic.width_mono (by omega)).trans le)
  obtain ⟨_,t,j⟩ := v (h.more s) hr (fun x => by cases hs x; assumption)
    ((Arithmetic.width_mono (by omega)).trans le)
  simp only [Code.eval] at out ⊢
  obtain ⟨_,w,k⟩ := operation o (i.more t) j out
  exact ⟨_,((s.seq t).seq w).pad (by rw [add_mul,add_mul,one_mul]),k⟩

private theorem reduction (h : ∀ e ∈ r, Realized R cap e X) :
    Realized R cap (.sum r) X ∧ Realized R cap (.prod r) X := by
  induction r with
  | nil =>
    constructor
    · intro m S _ _ _ _
      simp only [Code.eval,List.map_nil,List.sum_nil]
      exact ⟨_,Steps.nil.pad (Nat.zero_le _),Boolean.zero _ _⟩
    · intro m S _ _ _ _
      simp only [Code.eval,List.map_nil,List.prod_nil]
      exact ⟨_,Steps.nil.pad (Nat.zero_le _),Boolean.one _ _⟩
  | cons e r ih =>
    have a : Realized R cap e X := @h e List.mem_cons_self
    obtain ⟨u,v⟩ := ih fun f hf => h _ (List.mem_cons_of_mem _ hf)
    have l : (List.map Code.size (e::r)).sum + (e::r).length + 1 =
        e.size + ((List.map Code.size r).sum + r.length + 1) + 1 := by
      simp only [List.map_cons,List.sum_cons,List.length_cons]; omega
    constructor
    · intro m S w hr hs le
      have t (x) : Shared R (m x) (.gate .add e (.sum r)) := by
        cases hs x with
        | sum z =>
          exact .gate (z _ List.mem_cons_self) (.sum fun _ hf => z _ (List.mem_cons_of_mem _ hf))
      rw [Code.size,l] at le ⊢
      have z := a.gate .add u w hr t (by simpa only [Code.size] using le)
      simp only [Code.size,Code.eval,List.map_cons,List.sum_cons,Arithmetic.Op.apply] at z ⊢
      exact z
    · intro m S w hr hs le
      have t (x) : Shared R (m x) (.gate .mul e (.prod r)) := by
        cases hs x with
        | prod z =>
          exact .gate (z _ List.mem_cons_self) (.prod fun _ hf => z _ (List.mem_cons_of_mem _ hf))
      rw [Code.size,l] at le ⊢
      have z := a.gate .mul v w hr t (by simpa only [Code.size] using le)
      simp only [Code.size,Code.eval,List.map_cons,List.prod_cons,Arithmetic.Op.apply] at z ⊢
      exact z

private theorem array (h : ∀ e ∈ r, Realized R cap e X) (w : Available S cap m)
    (hr : ∀ x, Ready R (m x)) (hs : ∀ x, ∀ e ∈ r, Shared R (m x) e)
    (le : Arithmetic.width (bankBits R) (r.map Code.size).sum ≤ cap) :
    Makes S ((r.map Code.size).sum * Boolean.cost (cap+1))
      (fun T => ∀ e ∈ r, Holds T (cap+1) (fun x => e.eval (m x))) := by
  induction r generalizing S with
  | nil => exact ⟨_,Steps.nil.pad (Nat.zero_le _),by simp⟩
  | cons e r ih =>
    rw [List.map_cons,List.sum_cons] at le ⊢
    obtain ⟨_,s,a⟩ := h _ List.mem_cons_self w hr (fun x => hs x _ List.mem_cons_self)
      ((Arithmetic.width_mono (Nat.le_add_right _ _)).trans le)
    obtain ⟨_,t,b⟩ := ih (fun _ hf => h _ (List.mem_cons_of_mem _ hf)) (w.more s)
      (fun x _ hf => hs x _ (List.mem_cons_of_mem _ hf))
      ((Arithmetic.width_mono (Nat.le_add_left _ _)).trans le)
    rw [add_mul]
    refine ⟨_,s.seq t,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hf
    · exact a.more t
    · exact b _ hf

theorem circuit (R cap : ℕ) (e : Code) (X : Type) : Realized R cap e X := by
  induction e using Code.rec (motive_2 := fun r => ∀ f ∈ r, Realized R cap f X) with
  | num i =>
    intro m S _ _ _ le
    have b : i ≤ cap := by rw [Code.size,Arithmetic.width] at le; omega
    have k : Arithmetic.Fits cap ((i:ℚ):ℝ) := by
      rw [Rat.cast_natCast]
      exact Arithmetic.Fits.nat (Arithmetic.power_limit b)
    simp only [Code.eval]
    exact ⟨_,Steps.nil.pad (Nat.zero_le _),Holds.const _ k.sized⟩
  | read b i =>
    intro m S h _ _ _
    simp only [Code.eval]
    exact ⟨_,Steps.nil.pad (Nat.zero_le _),h b i⟩
  | gate o _ _ h k => exact h.gate o k
  | mux p u v hp hu hv =>
    intro m S h hr hs le
    rw [Code.size] at le ⊢
    obtain ⟨_,s,i⟩ := hp h hr (fun x => by cases hs x; assumption)
      ((Arithmetic.width_mono (by omega)).trans le)
    obtain ⟨_,t,j⟩ := hu (h.more s) hr (fun x => by cases hs x; assumption)
      ((Arithmetic.width_mono (by omega)).trans le)
    obtain ⟨_,a,k⟩ := hv (h.more (s.seq t)) hr (fun x => by cases hs x; assumption)
      ((Arithmetic.width_mono (by omega)).trans le)
    obtain ⟨_,d,l,r⟩ := (i.more (t.seq a)).compare (Boolean.one _ cap)
    obtain ⟨_,b,w⟩ := Boolean.gate (f := fun x => p.eval (m x) = 1) l r l
      (by intro x y u v _; exact le_antisymm_iff.trans ((and_congr u v).trans le_antisymm_iff.symm))
    obtain ⟨_,c,z⟩ := Boolean.choose w (j.more ((a.seq d).seq b)) (k.more (d.seq b))
    refine ⟨_,(((((s.seq t).seq a).seq d).seq b).seq c).pad ?_,?_⟩
    · simp only [add_mul,one_mul]; unfold Boolean.cost; omega
    · simpa only [Code.eval] using z
  | sum _ h => exact (reduction h).1
  | prod _ h => exact (reduction h).2
  | bind b r f h k =>
    intro m S w hr hs le
    rw [Code.size] at le ⊢
    obtain ⟨_,s,u⟩ := array h w hr (fun x => by cases hs x; assumption)
      ((Arithmetic.width_mono (by omega)).trans le)
    obtain ⟨_,t,v⟩ := k ((w.more s).put b u) (fun x => (hr x).put _ (by cases hs x; assumption))
      (fun x => by cases hs x; assumption) ((Arithmetic.width_mono (by omega)).trans le)
    exact ⟨_,(s.seq t).pad (by simp only [add_mul]; omega),by simpa only [Code.eval] using v⟩
  | nil => rename_i f hf; simp at hf
  | cons _ _ a b =>
    rename_i f hf
    rcases List.mem_cons.mp hf with rfl|h
    · exact a
    · exact b _ h

theorem input_available (n cap : ℕ) :
    Available (inputWires (id : Word n → _)) cap Input := by
  intro b i
  by_cases hb : b = .input
  · by_cases hi : i < Numbered.size (Fin n)
    · let j := Numbered.code (I := Fin n) |>.symm ⟨i,hi⟩
      have eq (x : Word n) : Input x b i = bit (x j) := by
        simp [Input,store,put,hb,List.getElem?_eq_getElem,hi,j]
      simp only [eq]
      have a (x : Word n) : minus (bit (x j)) = 0 := by cases x j <;> norm_num [minus]
      have d (x : Word n) : (bit (x j)).den = 1 := by cases x j <;> norm_num
      constructor
      · apply join
        · left
          refine ⟨j,?_⟩
          funext x
          change (x j = true) = (plus (bit (x j)) % 2 = 1)
          cases x j <;> norm_num [plus]
        · have e : Boolean.half (fun x : Word n => plus (bit (x j))) = fun _ => 0 := by
            funext x
            change plus (bit (x j)) / 2 = 0
            cases x j <;> norm_num [plus]
          rw [e]; exact Has.zero _ _
      · change Has _ _ (fun x : Word n => minus (bit (x j)))
        rw [funext a]; exact Has.zero _ _
      · change Has _ _ (fun x : Word n => (bit (x j)).den)
        rw [funext d]; exact Has.const _ (lt_of_le_of_lt (Nat.succ_pos cap) Nat.lt_two_pow_self)
    · have eq (x : Word n) : Input x b i = 0 := by
        simp [Input,store,put,hb,List.getElem?_eq_none,hi]
      simp only [eq]; exact Boolean.zero _ _
  · simp only [Input,store,put,if_neg hb]; exact Boolean.zero _ _

/-- One finite Boolean circuit on the prediction bits for the exact code
returned on this transcript. No assumption on the probability of the
transcript is required. -/
theorem Code.netlist (h : ∀ x : Word n, ∃ y, Good (Input x) R a e (bit y))
    (le : Arithmetic.width (bankBits R) e.size ≤ cap)
    (bound : e.size * Boolean.cost (cap+1) ≤ b) :
    ∃ p : Netlist (Fin n) b, ∀ x, p.eval x = (e.predict x).1 := by
  have sh (x : Word n) : Shared R (Input x) e := by obtain ⟨_,k⟩ := h x; exact k.3
  obtain ⟨_,s,u⟩ := circuit R cap e (Word n) (input_available n cap) input_ready sh le
  obtain ⟨p,hp⟩ := Boolean.netlist (id : Word n → _) ⟨_,s.pad bound,u.p.first⟩
  refine ⟨p,fun x => Bool.eq_iff_iff.mpr ?_⟩
  obtain ⟨y,k⟩ := h x
  rw [(predict_ok k.1).1]
  have z := hp x
  simp only [id,low,k.1] at z
  rw [z]; cases y <;> norm_num [plus]

end DNF.Emit

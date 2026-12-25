import DNF.GridScale
import DNF.Learning

/-! The grouped input used by the two appendices is a permutation of
the usual Boolean coordinates. Transport both the DNF and its spectrum
to the domain of the learner. -/
noncomputable section
open Finset Real
namespace DNF.Tribes
open Obstruction Restriction Circuit Description
variable {n t m w r : ℕ}

def coordinates (h : t*m*w+r = n) : Coord t m w r ≃ Fin n :=
  Fintype.equivOfCardEq (by simp [Coord,h])

variable (e : Coord t m w r ≃ Fin n)

def flat : Input t m w r ≃ Word n where
  toFun x := value x ∘ e.symm
  invFun y := (fun i j k => y (e (.inl ((i,j),k))),fun k => y (e (.inr k)))
  left_inv x := by simp [value]
  right_inv y := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i <;> simp [value]

theorem flat_character (s x : Input t m w r) :
    (Walsh.cube n).χ (flat e s) (flat e x) = (basis t m w r).χ s x := by
  let g (i) := Walsh.bit.χ (value s i) (value x i)
  change (∏ i, g (e.symm i)) = _
  rw [e.symm.prod_comp g,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  rfl

theorem flat_hat (f : Word n → ℝ) (s : Input t m w r) :
    (basis t m w r).hat (f ∘ flat e) s = (Walsh.cube n).hat f (flat e s) := by
  simp only [Walsh.hat,corr,← uniform_equiv (flat e),Function.comp_apply,flat_character]

theorem flat_spectrum (f : Word n → ℝ) :
    (basis t m w r).mass (f ∘ flat e) = (Walsh.cube n).mass f ∧
    ((basis t m w r).supp (f ∘ flat e)).card = ((Walsh.cube n).supp f).card := by
  constructor
  · simp only [Walsh.mass,flat_hat]
    exact (flat e).sum_comp (fun s => |(Walsh.cube n).hat f s|)
  · have h : ((basis t m w r).supp (f ∘ flat e)).image (flat e) = (Walsh.cube n).supp f := by
      ext s
      simp only [mem_image,Walsh.supp,mem_filter,mem_univ,true_and,flat_hat]
      exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ hi,fun hs => ⟨(flat e).symm s,by simpa,(flat e).apply_symm_apply s⟩⟩
    rw [← h,card_image_of_injective _ (flat e).injective]

def block (u : Fin t × Fin m) : Finset (Fin n) :=
  univ.image fun k => e (.inl (u,k))

theorem read_once (u v : Fin t × Fin m) (h : u ≠ v) : Disjoint (block e u) (block e v) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,eq⟩ := mem_image.mp hj
  exact h (congrArg Prod.fst (Sum.inl.inj (e.injective eq.symm)))

def formula (p : Word n) : Pred n :=
  fun y => ∃ u, ∀ i ∈ block e u, y i = p i

theorem size (p : Word n) (h : t*m ≤ n) : Agnostic.Size n (formula e p) := by
  let pat (u) : Pattern n := ⟨block e u,p⟩
  refine ⟨false,(univ : Finset (Fin t × Fin m)).toList.map pat,by simpa using h,?_⟩
  intro x
  simp only [satisfies,List.mem_map,mem_toList,mem_univ,true_and,Bool.false_eq_true,iff_false]
  constructor
  · rintro ⟨u,hu⟩ hn
    exact hn (pat u) ⟨u,rfl⟩ hu
  · intro hn
    by_contra no
    apply hn
    rintro _ ⟨u,rfl⟩ h
    exact no ⟨u,h⟩

theorem monotone : Monotone (formula e (fun _ => true)) := by
  rintro x y le ⟨i,hi⟩
  refine ⟨i,fun j hj => ?_⟩
  have := le j
  rw [hi j hj] at this
  exact top_unique this

theorem translates (z x : Input t m w r) :
    formula e (fun i => !(flat e z i)) (flat e x) ↔
    comparator ((shift t m w r).add x z) = 1 := by
  rw [accepts]
  have test (u : Fin t × Fin m) (k : Fin w) :
      flat e x (e (.inl (u,k))) = !(flat e z (e (.inl (u,k))) ) ↔
        ((shift t m w r).add x z).1 u.1 u.2 k = true := by
    simp only [flat,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply,value,Sum.elim_inl]
    change x.1 u.1 u.2 k = !(z.1 u.1 u.2 k) ↔ xor (x.1 u.1 u.2 k) (z.1 u.1 u.2 k) = true
    cases x.1 u.1 u.2 k <;> cases z.1 u.1 u.2 k <;> decide
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u.1,u.2,fun k => (test u k).mp (h _ (mem_image_of_mem _ (mem_univ k)))⟩
  · rintro ⟨i,j,h⟩
    refine ⟨(i,j),?_⟩
    intro a ha
    obtain ⟨k,_,rfl⟩ := mem_image.mp ha
    exact (test (i,j) k).mpr (h k)

theorem sign_flat :
    signed (formula e (fun _ => true)) ∘ flat e = comparator := by
  funext x
  have h : formula e (fun _ => true) (flat e x) ↔ comparator x = 1 := by
    simp [formula,block,flat,value,accepts]
  rcases comparator_sign x with v|v <;> norm_num [signed,bit,h,v]

def Hard (n : ℕ) (ε : ℝ) (f : Pred n) :=
  ∀ g : Word n → ℝ, l1 (signed f-g) ≤ 2*ε →
    2*(n:ℝ)^(logb 2 (1/ε)/64) ≤ (Walsh.cube n).mass g ∧
    (n:ℝ)^(logb 2 (1/ε)/64) ≤ ((Walsh.cube n).supp g).card

def ReadOnce (f : Pred n) := ∃ (I : Type) (_ : Fintype I) (B : I → Finset (Fin n)),
  Fintype.card I ≤ n ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  ∀ x, f x ↔ ∃ i, ∀ a ∈ B i, x a = true

theorem hard_dnf (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ ε : ℝ, (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 →
    ∃ f : Pred n, Agnostic.Size n f ∧ Monotone f ∧ ReadOnce f ∧ Hard n ε f := by
  obtain ⟨N,h⟩ := global_fourier a
  refine ⟨N,fun n hn ε he hu => ?_⟩
  obtain ⟨t,m,w,r,dim,sz,_,b⟩ := h n hn ε he hu
  let e := coordinates dim
  let f := formula e (fun _ => true)
  refine ⟨f,size e _ sz,monotone e,
    ⟨_,inferInstance,block e,by simpa using sz,read_once e,fun _ => Iff.rfl⟩,fun g hg => ?_⟩
  have hv : l1 (comparator - g ∘ flat e) ≤ 2*ε := by
    rw [← sign_flat e]
    exact (uniform_equiv (flat e) (fun x => |(signed f-g) x|)).le.trans hg
  rw [← (flat_spectrum e g).1,← (flat_spectrum e g).2]
  exact b _ (.inl hv)

/-- The learner's compact predictions can themselves have large spectra. -/
theorem learned_support (a : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ ε δ : ℝ,
    (n:ℝ)^(-a) ≤ ε → ε ≤ 1/8 → 0 < δ →
    ∃ f : Pred n, Agnostic.Size n f ∧ Monotone f ∧
    (Agnostic.algorithm 0 (Agnostic.U n ε+2) (Threshold.label (Agnostic.sign f)) ε δ).prob
      (fun h => (((Walsh.cube n).supp h.val).card:ℝ) < (n:ℝ)^(logb 2 (1/ε)/64)) ≤ δ := by
  obtain ⟨N,h⟩ := hard_dnf a
  refine ⟨N+1,fun n hn ε δ he hu hd => ?_⟩
  obtain ⟨f,hf,m,_,k⟩ := h n (by omega) ε he hu
  have hp := (rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ) < n) (-a)).trans_le he
  refine ⟨f,hf,m,le_trans ?_ (Agnostic.dnf hf (Threshold.label (Agnostic.sign f)) hp
    (by linarith) hd)⟩
  apply Law.prob_mono
  intro g small
  by_contra! le
  have zero : risk (signed f) (signed f) = 0 := by
    have eq := abs_loss _ _ (is_sign f) (is_sign f)
    simp [l1,Law.const] at eq
    unfold risk; linarith
  change risk (signed f) g.val ≤ risk (signed f) (signed f) + ε at le
  rw [zero,risk] at le
  exact (not_le_of_gt small) (k _ (by rw [abs_loss _ _ (is_sign f) g.property]; linarith)).2

end DNF.Tribes

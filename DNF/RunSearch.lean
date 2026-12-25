import DNF.Matching

/-! Executable rational search. The only cube enumerated by a bucket
read has dimension `P.l`. Neither the tables of values nor the search
use an enumeration of the ambient cube. -/
namespace DNF.Run
open Restriction Bucket Finset
variable {I A : Type} {n l d q r : ℕ}

/-- Materialize intermediate values once. Inlining before the compiler's
arity expansion keeps the vector allocation outside the lookup lambda. -/
@[macro_inline] def cache [Numbered I] (f : I → A) : I → A :=
  let v := Vector.ofFn (f ∘ Numbered.code.symm)
  fun i => v[Numbered.code i]

@[simp] theorem cache_eq [Numbered I] (f : I → A) : cache f = f := by
  funext i; simp [cache]

noncomputable def rational (f : I → ℚ) : I → ℝ := fun i => f i

def sign (x : ℚ) : ℚ := if 0 ≤ x then 1 else -1
def bound (x : ℚ) := max (-1) (min x 1)
def label (b : Bool) : ℚ := if b then 1 else -1

@[simp] theorem sign_eq (x : ℚ) : (sign x : ℝ) = sgn x := by
  by_cases h : 0 ≤ x <;> simp [sign,sgn,h]

@[simp] theorem bound_eq (x : ℚ) : (bound x : ℝ) = clip x := by simp [bound,clip]
@[simp] theorem label_eq (b : Bool) : (label b : ℝ) = signOf b := by cases b <;> simp [label,signOf]

section Minimum
variable [Numbered I]

def earlier (v : I → ℚ) (i j : I) :=
  v i ≤ v j ∧ (v i = v j → Numbered.code i ≤ Numbered.code j)

instance (v : I → ℚ) (i j : I) : Decidable (earlier v i j) := by
  unfold earlier; infer_instance

theorem earlier.trans {v : I → ℚ} {i j k : I} (h : earlier v i j) (g : earlier v j k) :
    earlier v i k := by
  refine ⟨h.1.trans g.1,fun e => ?_⟩
  have t := le_antisymm h.1 (g.1.trans_eq e.symm)
  exact (h.2 t).trans (g.2 (t.symm.trans e))

def scan (v : I → ℚ) (l : List I) (i : I) : I :=
  l.foldl (fun a b => if earlier v a b then a else b) i

theorem least (v : I → ℚ) (l : List I) (i j : I) (h : j = i ∨ j ∈ l) :
    earlier v (scan v l i) j := by
  induction l generalizing i j with
  | nil =>
    obtain rfl : j = i := by simpa using h
    exact ⟨le_rfl,fun _ => le_rfl⟩
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rw [scan,List.foldl_cons,← scan]
    split
    · rename_i e
      rcases h with rfl|rfl|h
      · exact ih _ _ (.inl rfl)
      · exact earlier.trans (ih i i (.inl rfl)) e
      · exact ih _ _ (.inr h)
    · rename_i e
      have g : earlier v a i := by
        rcases lt_trichotomy (v i) (v a) with t|t|t
        · exact (e ⟨t.le,fun eq => (t.ne eq).elim⟩).elim
        · exact ⟨t.ge,fun _ => le_of_not_ge fun u => e ⟨t.le,fun _ => u⟩⟩
        · exact ⟨t.le,fun eq => (t.ne eq).elim⟩
      rcases h with rfl|rfl|h
      · exact earlier.trans (ih a a (.inl rfl)) g
      · exact ih _ _ (.inl rfl)
      · exact ih _ _ (.inr h)

variable [Nonempty I]

def firstIndex (I : Type) [Numbered I] [Nonempty I] : I :=
  Numbered.code.symm ⟨0,by obtain ⟨i⟩ := ‹Nonempty I›; exact Nat.zero_lt_of_lt (Numbered.code i).isLt⟩

def minimum (v : I → ℚ) := scan (cache v) (Numbered.enumerate I) (firstIndex I)

theorem minimum_eq [Fintype I] (v : I → ℚ) : minimum v = best (rational v) := by
  symm
  apply (best_iff _ _).mpr
  intro j
  simpa [minimum,earlier,rational] using least v (Numbered.enumerate I) (firstIndex I) j (.inr (Numbered.mem j))

end Minimum

def character (s x : Word n) : ℚ := ∏ i, if s i && x i then (-1:ℚ) else 1

@[simp] theorem character_eq (s x : Word n) : (character s x : ℝ) = χ s x := by
  change _ = ∏ i, Walsh.bit.χ (s i) (x i)
  rw [character,Rat.cast_prod]
  exact prod_congr rfl fun i _ => by cases s i <;> cases x i <;> simp [Walsh.bit]

def location (P : Plan n) (v : Tape P) (i : Position P) : Word n :=
  fun j => xor (v.2.2 j) (xor (shift P.addr v.1 i.1 j)
    (decide (character i.2 (fun k => v.2.1 k j) = -1)))

theorem location_eq (P : Plan n) (v : Tape P) (i : Position P) :
    location P v i = query P v i := by
  funext j
  have h (a b : Word P.l) : (character a b = -1) = (χ a b = -1) := by
    rw [← character_eq]; norm_cast
  simp only [location,h,query,site,mat,Bucket.code]
  rfl

def coefficient (y : Word l → ℚ) (a : Word l) :=
  (∑ z, y z * character a z) / (2:ℚ)^l

theorem coefficient_eq (y : Word l → ℚ) (a : Word l) :
    (coefficient y a : ℝ) = read (rational y) a := by
  simp [coefficient,Bucket.read,Walsh.hat,corr,uniform,Word,Fintype.card_fun,rational]

@[macro_inline] def recover (addr : Fin n ↪ Word d) (b : Bins n q)
    (y : Index q d → Word l → ℚ) (a : Word l) :=
  let c := cache (fun i => coefficient (y i) a)
  decode addr b (fun i => decide (c i * c none < 0))

theorem recover_eq (addr : Fin n ↪ Word d) (b : Bins n q) (y : Index q d → Word l → ℚ)
    (a : Word l) : recover addr b y a = attempt addr b (fun i => rational (y i)) a := by
  have h (x y : ℚ) : ((x:ℝ)*y < 0) = (x*y < 0) := by norm_cast
  simp only [recover,cache_eq,attempt,← coefficient_eq]
  apply congrArg (decode addr b)
  funext i
  simp only [Bucket.signs,h]

def list (P : Plan n) (L : ℕ) (t : Fin r → Tape P) (v : Fin r × Position P → ℚ) :=
  univ.biUnion fun j => (univ.image (recover P.addr (t j).1 (fun i z => v (j,i,z)))).filter
    (fun s => (support s).card ≤ L)

theorem list_eq (P : Plan n) (L : ℕ) (t : Fin r → Tape P) (v : Fin r × Position P → ℚ) :
    list P L t v = search P L t (rational v) := by
  have eq (j : Fin r) : recover P.addr (t j).1 (fun i z => v (j,i,z)) =
      attempt P.addr (t j).1 (fun i z => rational v (j,i,z)) :=
    funext (fun a => recover_eq P.addr (t j).1 (fun i z => v (j,i,z)) a)
  simp only [list,search,output,eq]

end DNF.Run

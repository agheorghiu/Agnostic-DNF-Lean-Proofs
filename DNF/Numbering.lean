import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! Explicit array indices. The same mixed-radix encoding is used for
storage, decoding query positions, and resolving ties. Its size is
calculated by arithmetic, without constructing an array of all indices. -/
namespace DNF

class Numbered (I : Type) where
  size : ℕ
  code : I ≃ Fin size

namespace Numbered
variable {I J : Type} [Numbered I] [Numbered J]

instance (n : ℕ) : Numbered (Fin n) := ⟨n,Equiv.refl _⟩
instance : Numbered Bool := ⟨2,finTwoEquiv.symm⟩
instance : Numbered (Option I) :=
  ⟨size I + 1, (Equiv.optionCongr code).trans (finSuccEquiv _).symm⟩
instance : Numbered (I × J) :=
  ⟨size I * size J, (Equiv.prodCongr code code).trans finProdFinEquiv⟩
instance : Numbered (I ⊕ J) :=
  ⟨size I + size J, (Equiv.sumCongr code code).trans finSumFinEquiv⟩
instance (n : ℕ) : Numbered (Fin n → I) :=
  ⟨size I ^ n, (Equiv.arrowCongr (Equiv.refl _) code).trans finFunctionFinEquiv⟩

theorem count (I : Type) [Numbered I] [Fintype I] : size I = Fintype.card I :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr code.symm)

def fin (I : Type) [Numbered I] [Fintype I] : I ≃ Fin (Fintype.card I) :=
  code.trans (finCongr (count I))

def enumerate (I : Type) [Numbered I] : List I := List.ofFn code.symm

theorem mem (i : I) : i ∈ enumerate I :=
  List.mem_ofFn.mpr ⟨code i,code.symm_apply_apply _⟩

theorem length (I : Type) [Numbered I] [Fintype I] :
    (enumerate I).length = Fintype.card I := by
  rw [enumerate,List.length_ofFn,count]

end Numbered
end DNF

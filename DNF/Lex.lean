import DNF.Locality
import Mathlib.Data.List.OfFn

/-! The sorted menu can be built in the original names. This removes the
arbitrary extension of the increasing bijection used by `byName`. -/
noncomputable section
open Finset Classical
namespace DNF.Naming
open Restriction Description
variable {n D : ℕ} {F : Region n} {J K : Names n} {p : Perm n}

theorem unmoved (p : Perm n) (T : Pattern n) : move p.symm (move p T) = T := by
  cases T
  simp [move, image_image, Function.comp_def]

private theorem renameLiteral (hk : K = J.image p) (hp : StrictMonoOn p ↑J)
    (he : K.card = J.card) (r : Mask J.card) :
    literalSet K (r ∘ Fin.cast he) = move p (literalSet J r) := by
  have emb : (fun j => p (J.orderEmbOfFin rfl j)) = K.orderEmbOfFin he :=
    orderEmbOfFin_unique he (fun _ => hk.symm ▸ mem_image_of_mem _ (J.orderEmbOfFin_mem _ _))
      (fun _ _ lt => hp (J.orderEmbOfFin_mem _ _) (J.orderEmbOfFin_mem _ _)
        ((J.orderEmbOfFin rfl).strictMono lt))
  have eq (i) : name K (r ∘ Fin.cast he) (p i) = name J r i := by
    by_cases h : i ∈ J
    · have h' : p i ∈ K := hk.symm ▸ mem_image_of_mem _ h
      simp only [name,dif_pos h',dif_pos h,Function.comp_apply]
      apply congrArg r
      apply (K.orderEmbOfFin he).injective
      have aux (A : Names n) (ha : A.card = J.card) (x : A) :
          Fin.cast ha ((A.orderIsoOfFin rfl).symm x) = (A.orderIsoOfFin ha).symm x := by
        apply Fin.ext
        simp [orderIsoOfFin_symm_apply]
      rw [aux]
      conv_rhs => rw [← emb]
      exact (congrArg Subtype.val ((K.orderIsoOfFin he).apply_symm_apply ⟨p i,h'⟩)).trans
        (congrArg p (congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i,h⟩))).symm
    · have h' : p i ∉ K := by simp [hk,h]
      simp [name,h,h']
  unfold literalSet move
  congr 1
  · ext i
    obtain ⟨i,rfl⟩ := p.surjective i
    simp [hk,eq]
  · funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    simp [eq]

private theorem mapPatterns (hk : K = J.image p) (hp : StrictMonoOn p ↑J) :
    (patterns K.card).map (literalSet K) =
      ((patterns J.card).map (literalSet J)).map (move p) := by
  have e : K.card = J.card := hk ▸ card_image_of_injective J p.injective
  have h (a b : ℕ) (e : a = b) : patterns a =
      (patterns b).map (fun r => r ∘ Fin.cast e) := by subst a; simp
  rw [h _ _ e,List.map_map,List.map_map]
  exact List.map_congr_left fun r _ => renameLiteral hk hp e r

theorem ordered (hp : StrictMonoOn p ↑J) :
    menuList D (push p F) (J.image p) = (menuList D F J).map (move p) := by
  unfold menuList
  rw [mapPatterns rfl hp]
  generalize (patterns J.card).map (literalSet J) = l
  induction l with
  | nil => rfl
  | cons T l ih =>
    have e : rare D (push p F) (J.image p) (move p T) ↔ rare D F J T :=
      ⟨fun h => by simpa only [unmoved] using pull_rare p h, move_rare p⟩
    simp only [List.map_cons,List.filter_cons,e,ih]
    split <;> rfl

theorem canonical_eq (D : ℕ) (F : Region n) (J : Names n) :
    canonical n D F J = lexicon n D F J := by
  have ext (M N : Menu D F J) (h : List.ofFn M.item = List.ofFn N.item) : M = N := by
    cases M with | mk m f a b =>
      cases N with | mk l g c d =>
        have e : m = l := by simpa using congrArg List.length h
        subst l
        have z : f = g := List.ofFn_injective h
        subst g
        rfl
  apply ext
  change List.ofFn (move (sort J).symm ∘ (menuList D (push (sort J) F) _).get) =
    List.ofFn (menuList D F J).get
  rw [← List.map_ofFn,List.ofFn_get,List.ofFn_get,ordered (mono J),List.map_map]
  simp [Function.comp_def,unmoved]

end DNF.Naming

module

public import E11Paper1.E11ToricBoundaryTransition
public import E11Paper1.E11ToricLocalFamily

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-!
# A common parameter on the sixteen exceptional charts

The last sixteen occurrences of the ambient atlas subdivide the original
E11 cone. Their common character is `(1,1,1,0)` in the ambient lattice.
This does not extend to a height-one character for all ninety-six charts.
-/

def e11ExceptionalChartIndex (i : Fin 16) : E11AffineChartIndex :=
  ⟨80 + i.val, by omega⟩

def e11ExceptionalHeightCharacter : Fin 4 → ℤ := ![1, 1, 1, 0]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 800000 in
theorem e11ExceptionalChart_height_pairing :
    ∀ i : Fin 16, ∀ k : Fin 4,
      Matrix.mulVec (e11AffineChartMatrix (e11ExceptionalChartIndex i)).transpose
        e11ExceptionalHeightCharacter k = 1 := by
  decide

theorem e11ExceptionalChart_boundaryCharacter (i : Fin 16) :
    e11AffineChartBoundaryCharacter (e11ExceptionalChartIndex i) =
      e11ExceptionalHeightCharacter := by
  apply (e11AffineChartPairingEquiv (e11ExceptionalChartIndex i)).injective
  rw [e11AffineChartPairingEquiv_boundaryCharacter, e11AffineChartPairingEquiv_apply]
  funext k
  exact (e11ExceptionalChart_height_pairing i k).symm

theorem e11AffineChartOverlapRingEquiv_boundary_eq_of_character_eq
    (R : Type) [CommRing R] (i j : E11AffineChartIndex)
    (h : e11AffineChartBoundaryCharacter i = e11AffineChartBoundaryCharacter j) :
    e11AffineChartOverlapRingEquiv R i j
        (e11AffineChartFaceBoundaryElement R i (e11AffineChartOverlapFace i j)) =
      e11AffineChartFaceBoundaryElement R j (e11AffineChartOverlapFace j i) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
    (e11AffineChartOverlapFace j i)).injective
  rw [e11AffineChartOverlapRingEquiv_boundary_normalForm]
  rw [show e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
      (e11AffineChartOverlapFace j i)
      (e11AffineChartFaceBoundaryElement R j (e11AffineChartOverlapFace j i)) =
    AddMonoidAlgebra.single
      (e11AffineChartBoundaryCharacterInFace j (e11AffineChartOverlapFace j i)) 1 by
    exact e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_boundary R j
      (e11AffineChartOverlapFace j i)]
  congr 1
  apply Subtype.ext
  exact h

set_option maxHeartbeats 800000 in
theorem e11AffineChartOverlapSchemeIso_overParameter_of_character_eq
    (R : Type) [CommRing R] (i j : E11AffineChartIndex)
    (h : e11AffineChartBoundaryCharacter i = e11AffineChartBoundaryCharacter j) :
    (e11AffineChartOverlapSchemeIso R i j).hom ≫
        e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j i) ≫
        e11AffineChartParameterMap R j =
      e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j) ≫
        e11AffineChartParameterMap R i := by
  unfold e11AffineChartOverlapSchemeIso specIsoOfRingEquiv
    e11AffineChartFaceOpenι localizationAwaySpecι e11AffineChartParameterMap
  change Spec.map (CommRingCat.ofHom (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) _)) =
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) _))
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact e11AffineChartOverlapRingEquiv_symm_algebraMap R i j r
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change (e11AffineChartOverlapRingEquiv R i j).symm
      (e11AffineChartFaceBoundaryElement R j (e11AffineChartOverlapFace j i)) =
        e11AffineChartFaceBoundaryElement R i (e11AffineChartOverlapFace i j)
    apply (e11AffineChartOverlapRingEquiv R i j).injective
    rw [RingEquiv.apply_symm_apply]
    exact (e11AffineChartOverlapRingEquiv_boundary_eq_of_character_eq R i j h).symm

theorem e11ToricFaceTransition_overParameter_of_character_eq
    (R : Type) [CommRing R] (i j : E11AffineChartIndex)
    (h : e11AffineChartBoundaryCharacter i = e11AffineChartBoundaryCharacter j) :
    (e11ToricFaceTransition R i j).hom ≫
        e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j i) ≫
        e11AffineChartParameterMap R j =
      e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j) ≫
        e11AffineChartParameterMap R i := by
  classical
  by_cases hij : i = j
  · subst j
    simp [e11ToricFaceTransition]
  · simpa [e11ToricFaceTransition, hij] using
      e11AffineChartOverlapSchemeIso_overParameter_of_character_eq R i j h

theorem e11ExceptionalFaceTransition_overParameter
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11ToricFaceTransition R (e11ExceptionalChartIndex i)
        (e11ExceptionalChartIndex j)).hom ≫
        e11AffineChartFaceOpenι R (e11ExceptionalChartIndex j)
          (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex i)) ≫
        e11AffineChartParameterMap R (e11ExceptionalChartIndex j) =
      e11AffineChartFaceOpenι R (e11ExceptionalChartIndex i)
          (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)) ≫
        e11AffineChartParameterMap R (e11ExceptionalChartIndex i) := by
  apply e11ToricFaceTransition_overParameter_of_character_eq
  rw [e11ExceptionalChart_boundaryCharacter, e11ExceptionalChart_boundaryCharacter]

end

end E11Paper1

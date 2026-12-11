module

public import E11Paper1.E11ExceptionalCharacterBridge

@[expose] public section

namespace E11Paper1

noncomputable section

/-- Every polynomial monomial has its literal character normal form after
localizing a chart face. This is not restricted to the boundary monomial. -/
theorem e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial
    (R : Type) [CommRing R] (i : E11AffineChartIndex) (face : Finset (Fin 4))
    (d : Fin 4 →₀ ℕ) (r : R) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
      (algebraMap _ (E11AffineChartFaceLocalizationRing R i face)
        ((unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)).symm (MvPolynomial.monomial d r))) =
      AddMonoidAlgebra.single
        ((e11AffineChartFaceDualSemigroupEquiv i face).symm
          (finsuppNatToFaceIntegralOrthant face d)) r := by
  simp only [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv,
    RingEquiv.trans_apply]
  rw [e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap,
    AlgEquiv.apply_symm_apply]
  change AddMonoidAlgebra.mapDomain (e11AffineChartFaceDualSemigroupEquiv i face).symm
    (faceLocalizationToPartialOrthantAlgebra R face
      (algebraMap _ (Localization.Away (faceComplementPolynomial R face))
        (MvPolynomial.monomial d r))) = _
  unfold faceLocalizationToPartialOrthantAlgebra
  rw [IsLocalization.Away.lift_eq, polynomialToFaceIntegralOrthantAlgebra_monomial,
    AddMonoidAlgebra.mapDomain_single]

/-- Pullback into the actual ambient-lattice chart used by the glued family. -/
def e11ExceptionalSubdivisionCoordinateHom (R : Type) [CommRing R] (i : Fin 16) :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup →+*
      UnimodularAffineToricCoordinateRing R
        (e11AffineChartMatrix (e11ExceptionalChartIndex i))
        (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i)) :=
  (unimodularAffineToricCoordinateRingEquiv R
    (e11AffineChartMatrix (e11ExceptionalChartIndex i))
    (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i))).symm.toRingEquiv.toRingHom.comp
      (AddMonoidAlgebra.mapDomainRingHom R (e11ExceptionalCharacterExponentHom i))

theorem e11ExceptionalSubdivisionCoordinateHom_single
    (R : Type) [CommRing R] (i : Fin 16) (m : E11OriginalLocalDualSemigroup) (r : R) :
    e11ExceptionalSubdivisionCoordinateHom R i (AddMonoidAlgebra.single m r) =
      (unimodularAffineToricCoordinateRingEquiv R
        (e11AffineChartMatrix (e11ExceptionalChartIndex i))
        (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i))).symm
          (MvPolynomial.monomial (e11ExceptionalCharacterExponentHom i m) r) := by
  change (unimodularAffineToricCoordinateRingEquiv R _ _).symm
    (AddMonoidAlgebra.mapDomain (e11ExceptionalCharacterExponentHom i)
      (AddMonoidAlgebra.single m r)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem e11ExceptionalSubdivisionCoordinateHom_face_normalForm
    (R : Type) [CommRing R] (i : Fin 16) (face : Finset (Fin 4))
    (m : E11OriginalLocalDualSemigroup) (r : R) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R (e11ExceptionalChartIndex i) face
      (algebraMap _ (E11AffineChartFaceLocalizationRing R (e11ExceptionalChartIndex i) face)
        (e11ExceptionalSubdivisionCoordinateHom R i (AddMonoidAlgebra.single m r))) =
      AddMonoidAlgebra.single (e11ExceptionalCharacterInFace i face m) r := by
  rw [e11ExceptionalSubdivisionCoordinateHom_single,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    e11ExceptionalCharacterExponentHom_face]

theorem e11ExceptionalSubdivisionCoordinateHom_baseMonomial
    (R : Type) [CommRing R] (i : Fin 16) :
    e11ExceptionalSubdivisionCoordinateHom R i (e11OriginalLocalBaseMonomial R) =
      unimodularAffineToricBoundaryElement R
        (e11AffineChartMatrix (e11ExceptionalChartIndex i))
        (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i)) := by
  apply (unimodularAffineToricCoordinateRingEquiv R _ _).injective
  rw [e11AffineChartBoundaryElement_equiv]
  unfold e11OriginalLocalBaseMonomial
  rw [e11ExceptionalSubdivisionCoordinateHom_single, AlgEquiv.apply_symm_apply,
    e11ExceptionalCharacterExponentHom_height]
  change AddMonoidAlgebra.single _ 1 = _
  symm
  unfold coordinateBoundaryEquation
  change (∏ k : Fin 4, AddMonoidAlgebra.single (Finsupp.single k 1) (1 : R)) = _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  ext k
  simp
  simp

end
end E11Paper1

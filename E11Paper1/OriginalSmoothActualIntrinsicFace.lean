module

public import E11Paper1.OriginalSmoothIntrinsicFaceCoordinates
public import E11Paper1.OriginalSmoothIntrinsicUnitQuotient

@[expose] public section

/-! Identification of the ACTUAL specialized smooth chart with the intrinsic
normalized face quotient. Every arrow in the chain has an explicit inverse. -/
namespace E11Paper1
noncomputable section
open CategoryTheory
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothActualIntrinsicFace
open OriginalSmoothFaceNormalization OriginalExceptionalFaceLattice

abbrev Poly (k : Fin 4) := MvPolynomial (Fin 4) (D k)
abbrev Small (k f : Fin 4) := OriginalSmoothFourVariable.Ring k f
abbrev Intrinsic (k f : Fin 4) := OriginalSmoothIntrinsicUnitQuotient.Ambient k f

def outside : Fin 4 → Fin 4 := ![3,3,3,1]

theorem face_complement (f : Fin 4) : (OriginalSmoothIntrinsicFaceCoordinates.face f)ᶜ = {outside f} := by
  fin_cases f <;> decide +kernel

theorem complement_polynomial (k f : Fin 4) : faceComplementPolynomial (D k)
    (OriginalSmoothIntrinsicFaceCoordinates.face f) = MvPolynomial.X (outside f) := by
  simp [faceComplementPolynomial, face_complement]

theorem denominator_image (k f : Fin 4) : OriginalSmoothFourVariable.actualIso k f
    (OriginalSmoothActualFaceLocalization.denominator k f) =
      Ideal.Quotient.mk _ (faceComplementPolynomial (D k) (OriginalSmoothIntrinsicFaceCoordinates.face f)) := by
  rw [complement_polynomial]
  change OriginalSmoothFourVariable.actualIso k f (Ideal.Quotient.mk _
    (MvPolynomial.X (OriginalSmoothActualFaceLocalization.outside f))) = _
  rw [OriginalSmoothFourVariable.actualIso_mk]
  fin_cases f <;> simp [PinnedVariableElimination.eliminate, OriginalSmoothActualFaceLocalization.outside, outside]
  all_goals rfl

theorem complement_isUnit (k f : Fin 4) : IsUnit (Ideal.Quotient.mk (OriginalSmoothFourVariable.Ideal k f)
    (faceComplementPolynomial (D k) (OriginalSmoothIntrinsicFaceCoordinates.face f))) := by
  rw [← denominator_image]
  exact (OriginalSmoothActualFaceLocalization.denominator_isUnit k f).map (OriginalSmoothFourVariable.actualIso k f).toRingHom

theorem relation_map (k f : Fin 4) (j : Fin 4) :
    OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f (OriginalSmoothFourVariable.relations k f j) =
      OriginalSmoothIntrinsicUnitQuotient.actualRelation k f j := by
  fin_cases j <;>
    simp [OriginalSmoothFourVariable.relations, OriginalSmoothIntrinsicUnitQuotient.actualRelation,
      OriginalSmoothIntrinsicFaceCoordinates.polynomialHom_mon]

theorem ideal_map (k f : Fin 4) : (OriginalSmoothFourVariable.Ideal k f).map
    (OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f).toRingHom =
      OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f := by
  rw [OriginalSmoothFourVariable.Ideal, PinnedVariableElimination.targetIdeal, Ideal.map_span]
  change Ideal.span ((OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f) ''
    Set.range (OriginalSmoothFourVariable.relations k f)) = _
  rw [← Set.range_comp]
  change Ideal.span (Set.range (fun j => OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f
    (OriginalSmoothFourVariable.relations k f j))) = _
  have h : (fun j => OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f
      (OriginalSmoothFourVariable.relations k f j)) = OriginalSmoothIntrinsicUnitQuotient.actualRelation k f := by
    funext j; exact relation_map k f j
  rw [h]
  rfl

abbrev Complement (k f : Fin 4) := faceComplementPolynomial (D k) (OriginalSmoothIntrinsicFaceCoordinates.face f)

def ambientQuotientIso (k f : Fin 4) :
    (Localization.Away (Complement k f) ⧸ (OriginalSmoothFourVariable.Ideal k f).map
      (algebraMap (Poly k) (Localization.Away (Complement k f)))) ≃+*
    (Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f) :=
  Ideal.quotientEquiv _ _ (OriginalSmoothIntrinsicFaceCoordinates.localizationIso (D k) f) (by
    rw [Ideal.map_map]
    change OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f = (OriginalSmoothFourVariable.Ideal k f).map
      ((OriginalSmoothIntrinsicFaceCoordinates.localizationIso (D k) f).toRingHom.comp
        (algebraMap (Poly k) (Localization.Away (Complement k f))))
    rw [OriginalSmoothIntrinsicFaceCoordinates.localizationIso_polynomial, ideal_map])

def fromSmallIso (k f : Fin 4) : Small k f ≃+*
    (Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f) :=
  (IsLocalization.atUnit (Small k f) (Localization.Away (Ideal.Quotient.mk (OriginalSmoothFourVariable.Ideal k f)
    (Complement k f))) _ (complement_isUnit k f)).toRingEquiv.trans
    ((localizationQuotientRingEquiv (Poly k) (OriginalSmoothFourVariable.Ideal k f) (Complement k f)).trans
      (ambientQuotientIso k f))

theorem fromSmallIso_mk (k f : Fin 4) (q : Poly k) :
    fromSmallIso k f (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (OriginalSmoothIntrinsicFaceCoordinates.polynomialHom (D k) f q) := by
  have he (a : Small k f) : (IsLocalization.atUnit (Small k f)
      (Localization.Away (Ideal.Quotient.mk (OriginalSmoothFourVariable.Ideal k f) (Complement k f)))
      _ (complement_isUnit k f)) a = algebraMap (Small k f) _ a := by
    exact (IsLocalization.atUnit (Small k f) (Localization.Away
      (Ideal.Quotient.mk (OriginalSmoothFourVariable.Ideal k f) (Complement k f)))
      _ (complement_isUnit k f)).commutes a
  change ambientQuotientIso k f (localizationQuotientRingEquiv (Poly k)
    (OriginalSmoothFourVariable.Ideal k f) (Complement k f)
      ((IsLocalization.atUnit (Small k f) (Localization.Away
        (Ideal.Quotient.mk (OriginalSmoothFourVariable.Ideal k f) (Complement k f)))
          _ (complement_isUnit k f)) (Ideal.Quotient.mk _ q))) = _
  rw [he, localizationQuotientRingEquiv_mk, ambientQuotientIso, Ideal.quotientEquiv_mk]
  congr 1
  exact RingHom.congr_fun (OriginalSmoothIntrinsicFaceCoordinates.localizationIso_polynomial (D k) f) q

def toActualFaceIso (k f : Fin 4) : OriginalSmoothActualFacePresentation.Presentation k f ≃+*
    (Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.actualIdeal k f) :=
  (OriginalSmoothFourVariable.actualIso k f).toRingEquiv.trans (fromSmallIso k f)

theorem toActualFaceIso_s (k f : Fin 4) :
    toActualFaceIso k f (OriginalSmoothActualFacePresentation.s k f) =
      Ideal.Quotient.mk _ (monomial k f 4) := by
  change fromSmallIso k f (OriginalSmoothFourVariable.actualIso k f (OriginalSmoothActualFacePresentation.s k f)) = _
  rw [OriginalSmoothFourVariable.literal_s, fromSmallIso_mk,
    OriginalSmoothIntrinsicFaceCoordinates.polynomialHom_mon]

/-- Final comparison to the normalized intrinsic face, with the original
smooth source retained and the coefficient pins still imposed literally. -/
def actualIntrinsicIso (k f : Fin 4) : OriginalSmoothActualFacePresentation.Presentation k f ≃+*
    (Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) :=
  (toActualFaceIso k f).trans (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm.toRingEquiv

theorem original_s (k f : Fin 4) : actualIntrinsicIso k f (OriginalSmoothActualFacePresentation.s k f) =
    Ideal.Quotient.mk _ (algebraMap (D k) _ (delta k : D k) * monomial k f 4) := by
  rw [actualIntrinsicIso, RingEquiv.trans_apply, toActualFaceIso_s]
  change (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm
    (Ideal.Quotient.mk _ (monomial k f 4)) = _
  apply (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).injective
  rw [AlgEquiv.apply_symm_apply, OriginalSmoothIntrinsicUnitQuotient.literal_s]

def normalizedOriginalRoot (k f : Fin 4) :
    Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f :=
  Ideal.Quotient.mk _ (algebraMap (D k) _ (delta k : D k) * monomial k f 4)

/-- The literal zero quotient of the actual original chart, without taking
its radical, reduction or a dense-open restriction. -/
def literalZeroRingIso (k f : Fin 4) :
    (OriginalSmoothActualFacePresentation.Presentation k f ⧸
      Ideal.span {OriginalSmoothActualFacePresentation.s k f}) ≃+*
    ((Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) ⧸
      Ideal.span {normalizedOriginalRoot k f}) :=
  Ideal.quotientEquiv _ _ (actualIntrinsicIso k f) (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {normalizedOriginalRoot k f} = Ideal.span {actualIntrinsicIso k f (OriginalSmoothActualFacePresentation.s k f)}
    rw [original_s]
    rfl)

theorem literalZeroRingIso_mk (k f : Fin 4) (q : OriginalSmoothActualFacePresentation.Presentation k f) :
    literalZeroRingIso k f (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (actualIntrinsicIso k f q) := rfl

/-- The normalized intrinsic quotient is identified with the actual coefficient
pullback of the fixed ORIGINAL smooth chart. -/
def actualCoveredChartIso (k f : Fin 4) :
    AlgebraicGeometry.Spec (CommRingCat.of (Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f)) ≅
    CategoryTheory.Limits.pullback
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom)) :=
  AlgebraicGeometry.Scheme.Spec.mapIso (actualIntrinsicIso k f).toCommRingCatIso.op ≪≫
    OriginalSmoothActualFacePresentation.actualIso k f

end OriginalSmoothActualIntrinsicFace
end
end E11Paper1

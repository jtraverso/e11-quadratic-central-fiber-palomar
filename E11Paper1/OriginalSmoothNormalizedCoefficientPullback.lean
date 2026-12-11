module

public import E11Paper1.MonoidPolynomialCoefficientBaseChange
public import E11Paper1.OriginalSmoothActualIntrinsicFace

@[expose] public section

/-! The normalized intrinsic smooth presentation is the literal coefficient
pullback of the sparse toric face, with an isomorphism to the EXISTING actual
covered original chart. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothNormalizedCoefficientPullback
open OriginalExceptionalFaceLattice OriginalSmoothFaceNormalization
abbrev generators (f : Fin 4) (j : Fin 4) := faceCharacter f j.castSucc
abbrev Intrinsic (k f : Fin 4) := OriginalSmoothIntrinsicUnitQuotient.Ambient k f
abbrev Ring (k f : Fin 4) := Intrinsic k f ⧸ OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f

def rawCoefficient (f : Fin 4) : MvPolynomial (Fin 4) ℂ →+* AddMonoidAlgebra ℂ (sparseDual f) :=
  MonoidPolynomialCoefficientBaseChange.sourceBase (generators f)
def fromRaw (k f : Fin 4) : AddMonoidAlgebra ℂ (sparseDual f) →+* Ring k f :=
  MonoidPolynomialCoefficientBaseChange.fromSource (generators f) (OriginalSmoothActualCoefficientBase.polynomialHom k)
def coefficient (k f : Fin 4) : D k →+* Ring k f :=
  MonoidPolynomialCoefficientBaseChange.scalar (generators f) (OriginalSmoothActualCoefficientBase.polynomialHom k)

theorem actual_isPullback (k f : Fin 4) : IsPullback (Spec.map (CommRingCat.ofHom (fromRaw k f)))
    (Spec.map (CommRingCat.ofHom (coefficient k f))) (Spec.map (CommRingCat.ofHom (rawCoefficient f)))
    (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom)) :=
  MonoidPolynomialCoefficientBaseChange.isPullback (generators f) (OriginalSmoothActualCoefficientBase.polynomialHom k)

abbrev CoefficientPullback (k f : Fin 4) := pullback (Spec.map (CommRingCat.ofHom (rawCoefficient f)))
  (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom))
def intrinsicIso (k f : Fin 4) : Spec (CommRingCat.of (Ring k f)) ≅ CoefficientPullback k f :=
  (actual_isPullback k f).isoPullback
@[reassoc] theorem intrinsicIso_raw (k f : Fin 4) : (intrinsicIso k f).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (fromRaw k f)) := (actual_isPullback k f).isoPullback_hom_fst
@[reassoc] theorem intrinsicIso_coefficient (k f : Fin 4) : (intrinsicIso k f).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (coefficient k f)) := (actual_isPullback k f).isoPullback_hom_snd

/-- Both directions identify the coefficient-only toric pullback with the
fixed original smooth chart after its already accepted common cover change. -/
def actualCoveredChartIso (k f : Fin 4) : CoefficientPullback k f ≅
    pullback (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
      (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom)) :=
  (intrinsicIso k f).symm ≪≫ OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f

end OriginalSmoothNormalizedCoefficientPullback
end
end E11Paper1

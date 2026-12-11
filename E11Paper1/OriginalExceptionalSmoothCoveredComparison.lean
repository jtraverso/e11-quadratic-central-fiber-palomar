module

public import E11Paper1.OriginalCommonFaceCoefficientSquares

@[expose] public section

/-! CROSS-MODEL comparisons of the actual covered exceptional faces and the
actual original smooth charts. All comparisons have genuine inverse maps.
Semilinear equivariance and descent of THESE comparisons remain separate. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalSmoothCoveredComparison
open OriginalExceptionalFaceLattice OriginalCommonFaceCoefficientCharacters
  OriginalCommonFaceCoefficientSquares

@[reassoc] theorem raw_hom_base (k f : Fin 4) : (faceSchemeIso k f).hom ≫
    Spec.map (CommRingCat.ofHom (exceptionalHom k f)) = Spec.map (CommRingCat.ofHom (smoothHom k f)) := by
  change Spec.map (CommRingCat.ofHom (faceRingIso k f).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, cross_coefficient]

@[reassoc] theorem raw_inv_base (k f : Fin 4) : (faceSchemeIso k f).inv ≫
    Spec.map (CommRingCat.ofHom (smoothHom k f)) = Spec.map (CommRingCat.ofHom (exceptionalHom k f)) := by
  apply (cancel_epi (faceSchemeIso k f).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact (raw_hom_base k f).symm

abbrev ExceptionalPullback (k f : Fin 4) :=
  pullback (Spec.map (CommRingCat.ofHom (exceptionalHom k f))) (Spec.map (CommRingCat.ofHom (scalar k)))
abbrev SmoothPullback (k f : Fin 4) :=
  pullback (Spec.map (CommRingCat.ofHom (smoothHom k f))) (Spec.map (CommRingCat.ofHom (scalar k)))

def crossMap (k f : Fin 4) : ExceptionalPullback k f ⟶ SmoothPullback k f :=
  pullback.map _ _ _ _ (faceSchemeIso k f).inv (𝟙 _) (𝟙 _)
    (by simpa using (raw_inv_base k f).symm) (by simp)
instance (k f : Fin 4) : IsIso (crossMap k f) := by unfold crossMap; infer_instance

@[reassoc] theorem crossMap_raw (k f : Fin 4) : crossMap k f ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (faceSchemeIso k f).inv := by
  simp [crossMap, pullback.map]
@[reassoc] theorem crossMap_coefficient (k f : Fin 4) : crossMap k f ≫ pullback.snd _ _ =
    pullback.snd _ _ := by
  simp [crossMap, pullback.map]

/-- The first genuine CROSS-MODEL isomorphism of the fixed specialized
exceptional face with the already identified smooth normalized quotient. -/
def intrinsicComparison (k f : Fin 4) : OriginalExceptionalActualFace.NormalizedCoveredFace k f ≅
    Spec (CommRingCat.of (OriginalSmoothNormalizedCoefficientPullback.Ring k f)) :=
  (exceptional_isPullback k f).isoPullback ≪≫ asIso (crossMap k f) ≪≫ (smooth_isPullback k f).isoPullback.symm

@[reassoc] theorem intrinsicComparison_coefficient (k f : Fin 4) : (intrinsicComparison k f).hom ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)) =
      OriginalExceptionalActualCommonBase.commonCoverProjection k f := by
  simp only [intrinsicComparison, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, crossMap_coefficient, IsPullback.isoPullback_hom_snd]

@[reassoc] theorem intrinsicComparison_inverse_coefficient (k f : Fin 4) : (intrinsicComparison k f).inv ≫
    OriginalExceptionalActualCommonBase.commonCoverProjection k f =
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)) := by
  rw [Iso.inv_comp_eq]
  exact (intrinsicComparison_coefficient k f).symm

@[reassoc] theorem intrinsicComparison_raw (k f : Fin 4) : (intrinsicComparison k f).hom ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)) =
      OriginalExceptionalCoefficientPullback.rawProjection k f ≫ (faceSchemeIso k f).inv := by
  simp only [intrinsicComparison, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
    IsPullback.isoPullback_inv_fst, crossMap_raw, IsPullback.isoPullback_hom_fst_assoc]

local instance polynomialSelfAction (k : Fin 4) :
    DistribMulAction (MvPolynomial (Fin 4) (OriginalSmoothFaceNormalization.D k))
      (MvPolynomial (Fin 4) (OriginalSmoothFaceNormalization.D k)) :=
  (Semiring.toModule : Module (MvPolynomial (Fin 4) (OriginalSmoothFaceNormalization.D k))
    (MvPolynomial (Fin 4) (OriginalSmoothFaceNormalization.D k))).toDistribMulAction

/-- The accepted chain of smooth quotient isomorphisms fixes every actual
common coefficient; its ring-equivalence packaging does not forget this. -/
theorem smoothIntrinsic_coefficient (k f : Fin 4) (d : OriginalSmoothFaceNormalization.D k) :
    OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f (OriginalSmoothActualFacePresentation.coefficient k f d) =
      OriginalSmoothNormalizedCoefficientPullback.coefficient k f d := by
  change (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm
    (OriginalSmoothActualIntrinsicFace.fromSmallIso k f (OriginalSmoothFourVariable.actualIso k f
      (algebraMap (OriginalSmoothFaceNormalization.D k) (OriginalSmoothActualFacePresentation.Presentation k f) d))) = _
  rw [AlgEquiv.commutes]
  change (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm
    (OriginalSmoothActualIntrinsicFace.fromSmallIso k f (Ideal.Quotient.mk _ (MvPolynomial.C d))) = _
  rw [OriginalSmoothActualIntrinsicFace.fromSmallIso_mk,
    OriginalSmoothIntrinsicFaceCoordinates.polynomialHom, MvPolynomial.aeval_C]
  exact (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm.commutes d

theorem smoothIntrinsic_coefficientHom (k f : Fin 4) :
    (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f).toRingHom.comp
      (OriginalSmoothActualFacePresentation.coefficient k f) =
        OriginalSmoothNormalizedCoefficientPullback.coefficient k f := by
  apply RingHom.ext
  intro d
  exact smoothIntrinsic_coefficient k f d

@[reassoc] theorem smoothCovered_coefficient (k f : Fin 4) :
    (OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)) := by
  rw [OriginalSmoothActualIntrinsicFace.actualCoveredChartIso, Iso.trans_hom, Category.assoc,
    OriginalSmoothActualFacePresentation.actualIso_coefficient]
  change Spec.map (CommRingCat.ofHom (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.coefficient k f)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, smoothIntrinsic_coefficientHom]

/-- Both ends are the EXISTING actual source charts, on their actual common
coefficient cover; neither final source is replaced by a newly named model. -/
def actualCoveredComparison (k f : Fin 4) : OriginalExceptionalActualFace.NormalizedCoveredFace k f ≅
    pullback (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
      (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom)) :=
  intrinsicComparison k f ≪≫ OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f

@[reassoc] theorem actualCoveredComparison_coefficient (k f : Fin 4) : (actualCoveredComparison k f).hom ≫
    pullback.snd _ _ = OriginalExceptionalActualCommonBase.commonCoverProjection k f := by
  rw [actualCoveredComparison, Iso.trans_hom, Category.assoc, smoothCovered_coefficient,
    intrinsicComparison_coefficient]

@[reassoc] theorem actualCoveredComparison_inverse_coefficient (k f : Fin 4) : (actualCoveredComparison k f).inv ≫
    OriginalExceptionalActualCommonBase.commonCoverProjection k f = pullback.snd _ _ := by
  rw [Iso.inv_comp_eq]
  exact (actualCoveredComparison_coefficient k f).symm

theorem actualCoveredComparison_hom_inv (k f : Fin 4) : (actualCoveredComparison k f).hom ≫
    (actualCoveredComparison k f).inv = 𝟙 _ := (actualCoveredComparison k f).hom_inv_id

theorem actualCoveredComparison_inv_hom (k f : Fin 4) : (actualCoveredComparison k f).inv ≫
    (actualCoveredComparison k f).hom = 𝟙 _ := (actualCoveredComparison k f).inv_hom_id

end OriginalExceptionalSmoothCoveredComparison
end
end E11Paper1

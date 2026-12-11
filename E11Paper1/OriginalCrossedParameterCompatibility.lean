module

public import E11Paper1.OriginalCrossedParameterCoordinates

@[expose] public section

/-! The actual cross-model isomorphisms preserve the literal ORIGINAL s,
not merely its square or the ideal of its central fiber. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedParameterCompatibility
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace
  OriginalExceptionalActualCommonBase OriginalExceptionalSmoothCoveredComparison
  OriginalCrossedParameterCoordinates OriginalSmoothFaceNormalization
abbrev R (k f : Fin 4) := N k f
abbrev fromRaw := OriginalSmoothNormalizedCoefficientPullback.fromRaw
abbrev coefficient := OriginalSmoothNormalizedCoefficientPullback.coefficient

def rawHom (k f : Fin 4) : OriginalExceptionalActualCartierUnit.FaceRing k f →+* R k f :=
  (fromRaw k f).comp (faceRingIso k f).toRingHom

theorem rawHom_spec (k f : Fin 4) : Spec.map (CommRingCat.ofHom (rawHom k f)) =
    (intrinsicComparison k f).inv ≫ OriginalExceptionalCoefficientPullback.rawProjection k f := by
  symm
  rw [Iso.inv_comp_eq, rawHom, CommRingCat.ofHom_comp, Spec.map_comp]
  change _ = (intrinsicComparison k f).hom ≫ Spec.map (CommRingCat.ofHom (fromRaw k f)) ≫ (faceSchemeIso k f).hom
  rw [← Category.assoc, intrinsicComparison_raw, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def equationMap (k f : Fin 4) := (intrinsicComparison k f).inv ≫
  pullback.snd (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap

def equationRingHom (k f : Fin 4) : EquationCover →+* R k f := (Spec.preimage (equationMap k f)).hom

theorem equationRingHom_spec (k f : Fin 4) : Spec.map (CommRingCat.ofHom (equationRingHom k f)) = equationMap k f := by
  rw [equationRingHom, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem equation_coefficient (k f : Fin 4) : (equationRingHom k f).comp (algebraMap U0 EquationCover) =
    (coefficient k f).comp (OriginalExceptionalCommonRootOpen.coverHom k) := by
  have h : Spec.map (CommRingCat.ofHom (equationRingHom k f)) ≫ equationCoverCoefficients =
      Spec.map (CommRingCat.ofHom (coefficient k f)) ≫ OriginalExceptionalCommonRootOpen.coverMap k := by
    rw [equationRingHom_spec, equationMap, Category.assoc, ← coverProjection_eq,
      ← commonCoverProjection_fac, ← Category.assoc, intrinsicComparison_inverse_coefficient]
  change Spec.map (CommRingCat.ofHom (equationRingHom k f)) ≫ Spec.map (CommRingCat.ofHom (algebraMap U0 EquationCover)) =
    Spec.map (CommRingCat.ofHom (coefficient k f)) ≫ Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRootOpen.coverHom k)) at h
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem equation_coefficient_apply (k f : Fin 4) (a : U0) :
    equationRingHom k f (algebraMap U0 EquationCover a) =
      coefficient k f (OriginalExceptionalCommonRootOpen.coverHom k a) :=
  RingHom.congr_fun (equation_coefficient k f) a

theorem equation_square (k f : Fin 4) : (equationRingHom k f).comp
    (quadraticEquationBaseChangeHom OriginalExceptionalCoefficientPullback.coefficientHom (e11BaseQuarticMonomial ℂ)) =
      (rawHom k f).comp (OriginalCrossedParameterCoordinates.equationHom k f) := by
  have h : Spec.map (CommRingCat.ofHom (equationRingHom k f)) ≫ OriginalExceptionalActualFace.coverMap =
      Spec.map (CommRingCat.ofHom (rawHom k f)) ≫ normalizedToEquation k f := by
    rw [equationRingHom_spec, rawHom_spec, equationMap, Category.assoc, Category.assoc]
    exact congrArg (fun t => (intrinsicComparison k f).inv ≫ t)
      (pullback.condition (f := normalizedToEquation k f) (g := OriginalExceptionalActualFace.coverMap)).symm
  rw [← OriginalCrossedParameterCoordinates.equationHom_spec] at h
  change Spec.map (CommRingCat.ofHom (equationRingHom k f)) ≫
      Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom OriginalExceptionalCoefficientPullback.coefficientHom _)) = _ at h
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem equation_root (k f : Fin 4) : equationRingHom k f (AdjoinRoot.root _) =
    Ideal.Quotient.mk _ (monomial k f 4) * coefficient k f
      (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k) (OriginalExceptionalCommonRoot.eta k : _)) := by
  have h := RingHom.congr_fun (equation_square k f) (AdjoinRoot.root _)
  simp only [RingHom.comp_apply] at h
  have hr := congrArg (equationRingHom k f)
    (quadraticEquationBaseChangeHom_root OriginalExceptionalCoefficientPullback.coefficientHom (e11BaseQuarticMonomial ℂ))
  exact hr.symm.trans (h.trans (original_height k f))

theorem original_parameter_ring (k f : Fin 4) : (equationRingHom k f).comp OriginalExceptionalActualParameter.scaledGroundHom =
    principalParameterHom (R := ℂ) (OriginalSmoothActualIntrinsicFace.normalizedOriginalRoot k f) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, quadraticUnitScaledGroundParameterHom_C,
      principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change equationRingHom k f (algebraMap U0 EquationCover (algebraMap C0 U0
      (OriginalExceptionalFinal.coefficientHom (algebraMap ℂ (E11EvenBaseAlgebra ℂ) c)))) = _
    rw [equation_coefficient_apply k f]
    change coefficient k f (OriginalExceptionalCommonRootOpen.coverHom k (algebraMap C0 U0
      (algebraMap (OriginalPencilConeAlgebra 0) C0 (originalE11ConeAlgebraEquiv.symm (algebraMap ℂ (E11EvenBaseAlgebra ℂ) c))))) = _
    rw [AlgEquiv.commutes, OriginalExceptionalCommonRootOpen.coverHom,
      QuadraticUnitCoefficientChange.coefficient, OriginalExceptionalCommonRoot.leftHom_coefficient]
    rw [originalPencilCommonFaceLeft]
    erw [originalPencilRayFaceRestriction_coeff 0
      (originalPencilCommonRays 0 (OriginalExceptionalCartier.neighbor k)) Finset.inter_subset_left c]
    change algebraMap (D k) (R k f) (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k)
      (algebraMap (OriginalExceptionalCommonRoot.Face k) (OriginalExceptionalCommonRoot.Coefficients k)
        (algebraMap ℂ (OriginalExceptionalCommonRoot.Face k) c))) = algebraMap ℂ (R k f) c
    simp only [← IsScalarTower.algebraMap_apply]
  · simp only [RingHom.comp_apply]
    rw [OriginalExceptionalActualParameter.scaledGroundHom_root, map_mul,
      equation_coefficient_apply k f, OriginalExceptionalCommonRootOpen.coverHom_root, equation_root]
    simp only [principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [OriginalSmoothActualIntrinsicFace.normalizedOriginalRoot]
    change coefficient k f (AdjoinRoot.root _) *
      (Ideal.Quotient.mk _ (monomial k f 4) * coefficient k f
        (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k) (OriginalExceptionalCommonRoot.eta k : _))) =
      Ideal.Quotient.mk _ (algebraMap (D k) _ (delta k : D k) * monomial k f 4)
    rw [map_mul]
    change _ = coefficient k f (delta k : D k) * Ideal.Quotient.mk _ (monomial k f 4)
    rw [delta_root, map_mul]
    ring

@[reassoc] theorem inverse_intrinsic_parameter (k f : Fin 4) : (intrinsicComparison k f).inv ≫
    OriginalExceptionalActualParameter.normalizedParameter k f =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (OriginalSmoothActualIntrinsicFace.normalizedOriginalRoot k f))) := by
  rw [OriginalExceptionalActualParameter.normalizedParameter, ← Category.assoc]
  change equationMap k f ≫ Spec.map (CommRingCat.ofHom OriginalExceptionalActualParameter.scaledGroundHom) = _
  rw [← equationRingHom_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, original_parameter_ring]

def smoothGroundHom (k f : Fin 4) : OriginalSmoothActualFacePresentation.Presentation k f →ₐ[ℂ] R k f where
  toRingHom := (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f).toRingHom
  commutes' c := by
    change OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [IsScalarTower.algebraMap_apply ℂ (D k) (OriginalSmoothActualFacePresentation.Presentation k f),
      IsScalarTower.algebraMap_apply ℂ (D k) (R k f)]
    exact smoothIntrinsic_coefficient k f (algebraMap ℂ (D k) c)

def smoothParameter (k f : Fin 4) := pullback.fst
    (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
    (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom)) ≫
  OriginalSectorCharts.parameter (OriginalSmoothActualFacePresentation.originalIndex k) (OriginalSmoothActualFacePresentation.selectedChart f)

@[reassoc] theorem smooth_intrinsic_parameter (k f : Fin 4) :
    (OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f).hom ≫ smoothParameter k f =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (OriginalSmoothActualIntrinsicFace.normalizedOriginalRoot k f))) := by
  rw [OriginalSmoothActualIntrinsicFace.actualCoveredChartIso, Iso.trans_hom, smoothParameter, Category.assoc,
    OriginalSmoothActualFacePresentation.actualIso_original_assoc, OriginalSmoothActualFacePresentation.literal_s]
  change Spec.map (CommRingCat.ofHom (smoothGroundHom k f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (OriginalSmoothActualFacePresentation.s k f))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, principalParameterHom_comp_algHom]
  change Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
    (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f (OriginalSmoothActualFacePresentation.s k f)))) = _
  rw [OriginalSmoothActualIntrinsicFace.original_s]
  rfl

/-- Exact preservation of the ORIGINAL s on all 16 actual cross comparisons. -/
@[reassoc] theorem actual_parameter (k f : Fin 4) : (actualCoveredComparison k f).hom ≫ smoothParameter k f =
    OriginalExceptionalActualParameter.normalizedParameter k f := by
  apply (cancel_epi (intrinsicComparison k f).inv).mp
  rw [actualCoveredComparison, Iso.trans_hom, ← Category.assoc, Iso.inv_hom_id_assoc,
    smooth_intrinsic_parameter, inverse_intrinsic_parameter]

@[reassoc] theorem actual_inverse_parameter (k f : Fin 4) : (actualCoveredComparison k f).inv ≫
    OriginalExceptionalActualParameter.normalizedParameter k f = smoothParameter k f := by
  rw [Iso.inv_comp_eq]
  exact (actual_parameter k f).symm

/-- Pullback of the SAME comparison along the literal zero subscheme. -/
def actualLiteralZeroMap (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.normalizedParameter k f) (polynomialZeroLocusι ℂ) ⟶
      pullback (smoothParameter k f) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (actualCoveredComparison k f).hom (𝟙 _) (𝟙 _)
    (by simpa using (actual_parameter k f).symm) (by simp)
instance (k f : Fin 4) : IsIso (actualLiteralZeroMap k f) := by unfold actualLiteralZeroMap; infer_instance

def actualLiteralZeroIso (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.normalizedParameter k f) (polynomialZeroLocusι ℂ) ≅
      pullback (smoothParameter k f) (polynomialZeroLocusι ℂ) := asIso (actualLiteralZeroMap k f)

@[reassoc] theorem actualLiteralZeroIso_original (k f : Fin 4) : (actualLiteralZeroIso k f).hom ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (actualCoveredComparison k f).hom := by
  exact pullback.lift_fst _ _ _
@[reassoc] theorem actualLiteralZeroIso_zero (k f : Fin 4) : (actualLiteralZeroIso k f).hom ≫ pullback.snd _ _ =
    pullback.snd _ _ := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end OriginalCrossedParameterCompatibility
end
end E11Paper1

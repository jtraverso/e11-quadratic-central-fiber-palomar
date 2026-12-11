module

public import E11Paper1.OriginalCrossedCoveredIntersectionComparison

@[expose] public section

/-! Full common-face restrictions are actual open base changes of the
existing covered faces, not maps defined only on their dense tori. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedCoveredIntersectionOpens
open OriginalCrossedFaceIntersections OriginalCrossedIntersectionLocalizations
  OriginalCrossedCoveredIntersectionComparison OriginalCommonFaceCoefficientSquares
  OriginalCommonFaceCoefficientCharacters

instance exceptionalRestriction_open (R : Type) [CommRing R] (k f g : Fin 4) : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (exceptionalRingRestriction R k f g))) := by
  rw [← exceptional_localization_square, CommRingCat.ofHom_comp, Spec.map_comp]
  letI := localizationAwaySpecι_isOpenImmersion (AddMonoidAlgebra R (OriginalExceptionalFaceLattice.exceptionalDual k f))
    (addSemigroupDenominator R (exceptionalData k f g))
  change IsOpenImmersion ((Scheme.Spec.mapIso (exceptionalLocalization R k f g).toCommRingCatIso.op).hom ≫
    localizationAwaySpecι _ _)
  infer_instance

instance sparseRestriction_open (R : Type) [CommRing R] (f g : Fin 4) : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (sparseRingRestriction R f g))) := by
  rw [← sparse_localization_square, CommRingCat.ofHom_comp, Spec.map_comp]
  letI := localizationAwaySpecι_isOpenImmersion (AddMonoidAlgebra R (OriginalExceptionalFaceLattice.sparseDual f))
    (addSemigroupDenominator R (sparseData f g))
  change IsOpenImmersion ((Scheme.Spec.mapIso (sparseLocalization R f g).toCommRingCatIso.op).hom ≫
    localizationAwaySpecι _ _)
  infer_instance

/-- The full exceptional common face, on the actual coefficient cover. -/
theorem exceptional_isPullback (k f g : Fin 4) : IsPullback (toExceptionalFace k f g) (pullback.fst _ _)
    (OriginalExceptionalCoefficientPullback.rawProjection k f)
    (Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g))) := by
  have hw : IsPullback (pullback.fst _ _) (toExceptionalFace k f g ≫ OriginalExceptionalActualCommonBase.commonCoverProjection k f)
      (Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) ≫ Spec.map (CommRingCat.ofHom (exceptionalHom k f)))
      (Spec.map (CommRingCat.ofHom (scalar k))) := by
    rw [toExceptionalFace_coefficient, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact IsPullback.of_hasPullback _ _
  exact (hw.of_bot (toExceptionalFace_raw k f g).symm (OriginalCommonFaceCoefficientSquares.exceptional_isPullback k f)).flip

/-- The full normalized smooth common face, on the same coefficient cover. -/
theorem smooth_isPullback (k f g : Fin 4) : IsPullback (toSmoothFace k f g) (pullback.fst _ _)
    (Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)))
    (Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g))) := by
  have hw : IsPullback (pullback.fst _ _) (toSmoothFace k f g ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)))
      (Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g)) ≫ Spec.map (CommRingCat.ofHom (smoothHom k f)))
      (Spec.map (CommRingCat.ofHom (scalar k))) := by
    rw [toSmoothFace_coefficient, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact IsPullback.of_hasPullback _ _
  exact (hw.of_bot (toSmoothFace_raw k f g).symm (OriginalCommonFaceCoefficientSquares.smooth_isPullback k f)).flip

instance toExceptionalFace_open (k f g : Fin 4) : IsOpenImmersion (toExceptionalFace k f g) :=
  MorphismProperty.of_isPullback (exceptional_isPullback k f g).flip (exceptionalRestriction_open ℂ k f g)
instance toSmoothFace_open (k f g : Fin 4) : IsOpenImmersion (toSmoothFace k f g) :=
  MorphismProperty.of_isPullback (smooth_isPullback k f g).flip (sparseRestriction_open ℂ f g)
instance toActualSmoothFace_open (k f g : Fin 4) : IsOpenImmersion (toActualSmoothFace k f g) := by
  unfold toActualSmoothFace
  infer_instance

end OriginalCrossedCoveredIntersectionOpens
end
end E11Paper1

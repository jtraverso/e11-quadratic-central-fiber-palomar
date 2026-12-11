module

public import E11Paper1.OriginalCrossedRawIntersectionPullback

@[expose] public section

/-! The R156 coefficient-covered common face is the ACTUAL pair intersection
of the existing covered faces, with both projections identified. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedCoveredSpanIdentification
open OriginalExceptionalActualFace OriginalExceptionalActualDescent
  OriginalExceptionalCoveredWholeFaceCover OriginalCrossedCoveredIntersectionComparison
  OriginalCrossedAtlasFaceMaps OriginalCrossedRawSpanAgreement OriginalCrossedRawIntersectionPullback

abbrev actualRawProjection (k f : Fin 4) := OriginalExceptionalCoefficientPullback.rawProjection k f ≫
  (OriginalExceptionalActualFace.actualSchemeIso k f).hom

theorem specializedIso_raw (k f : Fin 4) : (specializedIso k f).hom ≫
    pullback.fst (faceToEquation k f) OriginalExceptionalActualFace.coverMap = actualRawProjection k f := by
  change specializedMap k f ≫ pullback.fst _ _ = _
  simp only [specializedMap, pullback.map, pullback.lift_fst]
  rfl

/-- Existing covered faces are the actual pullbacks of the raw face opens. -/
theorem normalizedFace_isPullback (k f : Fin 4) : IsPullback (normalizedToWhole k f)
    (actualRawProjection k f) OriginalExceptionalCoveredWholeFaceCover.rawProjection
    (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) := by
  apply (coveredFaceMap_isPullback k f).of_iso (specializedIso k f).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, normalizedToWhole, Iso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [← specializedIso_raw, Iso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · let g := OriginalExceptionalRawWholeFaceCover.faceToGlued k f
    exact (Category.comp_id g).trans (Category.id_comp g).symm

/-- The first projection of A is already the fixed projection from R156. -/
theorem intrinsicFirst_isPullback (k f g : Fin 4) : IsPullback (toExceptionalFace k f g) (pullback.fst _ _)
    (actualRawProjection k f) (rawFirst k f g) := by
  apply (OriginalCrossedCoveredIntersectionOpens.exceptional_isPullback k f g).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (OriginalExceptionalActualFace.actualSchemeIso k f)
  · simp
  · simp
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp]
    exact (rawFirst_formula k f g).symm

def toSecondFace (k f g : Fin 4) : ExceptionalCoveredPair k f g ⟶ NormalizedCoveredFace k g :=
  (normalizedFace_isPullback k g).lift
    (toExceptionalFace k f g ≫ normalizedToWhole k f)
    (pullback.fst _ _ ≫ rawSecond k f g) (by
      let a := toExceptionalFace k f g
      let i := OriginalExceptionalRawWholeFaceCover.faceToGlued k f
      let j := OriginalExceptionalRawWholeFaceCover.faceToGlued k g
      let p : ExceptionalCoveredPair k f g ⟶ PairSpec k f g := pullback.fst _ _
      have h₁ := (congrArg (fun m => a ≫ m) (normalizedFace_isPullback k f).w).trans
        (Category.assoc a (actualRawProjection k f) i).symm
      have h₂ := (congrArg (fun m => m ≫ i) (intrinsicFirst_isPullback k f g).w).trans
        (Category.assoc p (rawFirst k f g) i)
      exact (Category.assoc a (normalizedToWhole k f) _).trans
        (h₁.trans (h₂.trans
          ((congrArg (fun m => p ≫ m) (raw_glued_agreement k f g)).trans
            (Category.assoc p (rawSecond k f g) j).symm))))

theorem toSecondFace_whole (k f g : Fin 4) : toSecondFace k f g ≫ normalizedToWhole k g =
    toExceptionalFace k f g ≫ normalizedToWhole k f := (normalizedFace_isPullback k g).lift_fst _ _ _
theorem toSecondFace_raw (k f g : Fin 4) : toSecondFace k f g ≫ actualRawProjection k g =
    pullback.fst _ _ ≫ rawSecond k f g := (normalizedFace_isPullback k g).lift_snd _ _ _

/-- The exact two-faced Cartesian square; A is not replaced by a new model. -/
theorem coveredSpan_isPullback (k f g : Fin 4) : IsPullback (toExceptionalFace k f g) (toSecondFace k f g)
    (normalizedToWhole k f) (normalizedToWhole k g) := by
  have hw := (intrinsicFirst_isPullback k f g).paste_vert (rawPair_isPullback k f g)
  rw [← (normalizedFace_isPullback k f).w, ← toSecondFace_raw] at hw
  exact hw.of_bot (toSecondFace_whole k f g).symm (normalizedFace_isPullback k g)

/-- Identification A ≅ B on the unchanged actual source, over BOTH faces. -/
def coveredSpanIso (k f g : Fin 4) : ExceptionalCoveredPair k f g ≅
    OriginalCrossedActualFinalIntersections.CoveredPair k f g := (coveredSpan_isPullback k f g).isoPullback

theorem coveredSpanIso_first (k f g : Fin 4) : (coveredSpanIso k f g).hom ≫ pullback.fst _ _ =
    toExceptionalFace k f g := (coveredSpan_isPullback k f g).isoPullback_hom_fst
theorem coveredSpanIso_second (k f g : Fin 4) : (coveredSpanIso k f g).hom ≫ pullback.snd _ _ =
    toSecondFace k f g := (coveredSpan_isPullback k f g).isoPullback_hom_snd

/-- The second projection has the SAME common root coefficient as the first. -/
theorem toSecondFace_coefficient (k f g : Fin 4) : toSecondFace k f g ≫
    OriginalExceptionalActualCommonBase.commonCoverProjection k g = pullback.snd _ _ := by
  apply (cancel_mono (OriginalExceptionalCommonRootOpen.coverMap k)).mp
  simp only [Category.assoc, OriginalExceptionalActualCommonBase.commonCoverProjection_fac]
  rw [← normalized_coefficient, ← Category.assoc, toSecondFace_whole, Category.assoc,
    normalized_coefficient, ← OriginalExceptionalActualCommonBase.commonCoverProjection_fac,
    ← Category.assoc, toExceptionalFace_coefficient]

end OriginalCrossedCoveredSpanIdentification
end
end E11Paper1

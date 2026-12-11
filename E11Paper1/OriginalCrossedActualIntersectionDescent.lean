module

public import E11Paper1.OriginalCrossedRawCommonFaceCharts

@[expose] public section

/-! Descent and the exact agreement criterion on the ACTUAL pair
intersections of the two fixed sources. Literal zero fibres retain fpqc coverage. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedActualIntersectionDescent
open OriginalCrossedActualFinalIntersections OriginalExceptionalActualDescent
  OriginalExceptionalCoveredWholeFaceCover OriginalExceptionalDescendedWholeFaceCover
  OriginalCrossedOriginalOpenDescent OriginalCrossedFinalOpenInterfaces

def coveredSmoothMap (k f : Fin 4) := (OriginalExceptionalSmoothCoveredComparison.actualCoveredComparison k f).hom ≫
  forgetCover k f ≫ downToFinal k f

@[reassoc] theorem face_comparison_factor (k f : Fin 4) : faceDescent k f ≫ exceptionalToSmoothFinal k f =
    coveredSmoothMap k f := by
  rw [exceptionalToSmoothFinal, ← Category.assoc, actualDescendedComparison_factor, Category.assoc]
  rfl

/-- Coefficients on the actual pair intersection coincide on the SAME root cover. -/
theorem covered_coefficient_agreement (k f g : Fin 4) :
    pullback.fst (normalizedToWhole k f) (normalizedToWhole k g) ≫ OriginalExceptionalActualCommonBase.commonCoverProjection k f =
      pullback.snd (normalizedToWhole k f) (normalizedToWhole k g) ≫ OriginalExceptionalActualCommonBase.commonCoverProjection k g := by
  apply (cancel_mono (OriginalExceptionalCommonRootOpen.coverMap k)).mp
  simp only [Category.assoc, OriginalExceptionalActualCommonBase.commonCoverProjection_fac]
  have h := congrArg (fun m => m ≫ coefficientProjection)
    (pullback.condition (f := normalizedToWhole k f) (g := normalizedToWhole k g))
  simpa only [Category.assoc, normalized_coefficient] using h

/-- Equality downstairs is equivalent to equality on the full actual fpqc
intersection upstairs. This criterion does not assert that equality. -/
theorem final_agreement_iff (k f g : Fin 4) :
    (pullback.fst (descendedToFinal k f) (descendedToFinal k g) ≫ exceptionalToSmoothFinal k f =
      pullback.snd (descendedToFinal k f) (descendedToFinal k g) ≫ exceptionalToSmoothFinal k g) ↔
    (pullback.fst (normalizedToWhole k f) (normalizedToWhole k g) ≫ coveredSmoothMap k f =
      pullback.snd (normalizedToWhole k f) (normalizedToWhole k g) ≫ coveredSmoothMap k g) := by
  have hf : pairProjection k f g ≫ (pullback.fst _ _ ≫ exceptionalToSmoothFinal k f) =
      pullback.fst _ _ ≫ coveredSmoothMap k f := by
    rw [← Category.assoc, pairProjection_fst, Category.assoc, face_comparison_factor]
  have hg : pairProjection k f g ≫ (pullback.snd _ _ ≫ exceptionalToSmoothFinal k g) =
      pullback.snd _ _ ≫ coveredSmoothMap k g := by
    rw [← Category.assoc, pairProjection_snd, Category.assoc, face_comparison_factor]
  constructor
  · intro h
    exact hf.symm.trans ((congrArg (fun m => pairProjection k f g ≫ m) h).trans hg)
  · intro h
    apply (cancel_epi (pairProjection k f g)).mp
    exact hf.trans (h.trans hg.symm)

def finalParameter (k f g : Fin 4) := pullback.fst (descendedToFinal k f) (descendedToFinal k g) ≫
  OriginalExceptionalActualParameter.descendedParameter k f
def coveredParameter (k f g : Fin 4) := pullback.fst (normalizedToWhole k f) (normalizedToWhole k g) ≫
  OriginalExceptionalActualParameter.normalizedParameter k f

@[reassoc] theorem pairProjection_parameter (k f g : Fin 4) : pairProjection k f g ≫ finalParameter k f g =
    coveredParameter k f g := by
  rw [finalParameter, ← Category.assoc, pairProjection_fst, Category.assoc,
    OriginalExceptionalActualParameter.original_s_factor]
  rfl

theorem final_parameter_agreement (k f g : Fin 4) : finalParameter k f g =
    pullback.snd (descendedToFinal k f) (descendedToFinal k g) ≫ OriginalExceptionalActualParameter.descendedParameter k g := by
  change (pullback.fst _ _ ≫ descendedToFinal k f ≫ OriginalExceptionalFinal.parameter) =
    pullback.snd _ _ ≫ descendedToFinal k g ≫ OriginalExceptionalFinal.parameter
  exact pullback.condition_assoc _

theorem covered_parameter_agreement (k f g : Fin 4) : coveredParameter k f g =
    pullback.snd (normalizedToWhole k f) (normalizedToWhole k g) ≫ OriginalExceptionalActualParameter.normalizedParameter k g := by
  rw [← pairProjection_parameter, final_parameter_agreement, ← Category.assoc,
    pairProjection_snd, Category.assoc, OriginalExceptionalActualParameter.original_s_factor]

abbrev CoveredZeroPair (k f g : Fin 4) := pullback (coveredParameter k f g) (polynomialZeroLocusι ℂ)
abbrev FinalZeroPair (k f g : Fin 4) := pullback (finalParameter k f g) (polynomialZeroLocusι ℂ)
def zeroPairProjection (k f g : Fin 4) : CoveredZeroPair k f g ⟶ FinalZeroPair k f g :=
  pullback.map _ _ _ _ (pairProjection k f g) (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (pairProjection_parameter k f g).symm) (by simp)

@[reassoc] theorem zeroPairProjection_fst (k f g : Fin 4) : zeroPairProjection k f g ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ pairProjection k f g := by simp [zeroPairProjection, pullback.map]
@[reassoc] theorem zeroPairProjection_snd (k f g : Fin 4) : zeroPairProjection k f g ≫ pullback.snd _ _ =
    pullback.snd _ _ := by simp [zeroPairProjection, pullback.map]

/-- The full literal s=0 pair intersection is still covered by the same
quadratic descent, without reduction or restriction to a dense open. -/
theorem zeroPair_isPullback (k f g : Fin 4) : IsPullback (zeroPairProjection k f g) (pullback.fst _ _)
    (pullback.fst _ _) (pairProjection k f g) := by
  have hw : IsPullback (zeroPairProjection k f g ≫ pullback.snd _ _) (pullback.fst _ _)
      (polynomialZeroLocusι ℂ) (pairProjection k f g ≫ finalParameter k f g) := by
    rw [zeroPairProjection_snd, pairProjection_parameter]
    exact (IsPullback.of_hasPullback (coveredParameter k f g) (polynomialZeroLocusι ℂ)).flip
  exact hw.of_right (zeroPairProjection_fst k f g)
    (IsPullback.of_hasPullback (finalParameter k f g) (polynomialZeroLocusι ℂ)).flip

theorem zeroPairProjection_fpqc (k f g : Fin 4) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (zeroPairProjection k f g) :=
  by
    have h := (zeroPair_isPullback k f g).flip
    have hf := pairProjection_fpqc k f g
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hf.1.1,
      MorphismProperty.of_isPullback (P := @Flat) h hf.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h hf.2⟩

end OriginalCrossedActualIntersectionDescent
end
end E11Paper1

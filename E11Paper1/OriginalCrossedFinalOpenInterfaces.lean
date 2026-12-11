module

public import E11Paper1.OriginalCrossedOriginalOpenDescent
public import E11Paper1.OriginalSectorFinalModels
public import E11Paper1.OriginalSmoothCommonFourCover

@[expose] public section

/-! Actual final-source open embeddings and literal parameter/fibre triangles
of the sixteen descended cross-model comparisons. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedFinalOpenInterfaces
open OriginalCrossedOriginalOpenDescent OriginalCrossedActualInvolutions
  OriginalCrossedEffectiveDescent OriginalExceptionalActualDescent

def downParameter (k f : Fin 4) : SmoothDown k f ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pullback.fst _ _ ≫ OriginalSectorCharts.parameter
    (OriginalSmoothActualFacePresentation.originalIndex k) (OriginalSmoothActualFacePresentation.selectedChart f)

@[reassoc] theorem forgetCover_parameter (k f : Fin 4) : forgetCover k f ≫ downParameter k f =
    OriginalCrossedParameterCompatibility.smoothParameter k f := by
  rw [downParameter, ← Category.assoc, forgetCover_original]
  rfl

instance faceDescent_flat (k f : Fin 4) : Flat (quadraticAffineSchemeDescentMap (normalizedDeck k f)) :=
  MorphismProperty.of_isPullback (OriginalExceptionalActualParameter.effective_descent k f).flip
    (quadraticUnitCoverMap_fpqc OriginalExceptionalFinal.unit).1.2
instance faceDescent_epi (k f : Fin 4) : Epi (quadraticAffineSchemeDescentMap (normalizedDeck k f)) := by
  letI : Surjective (quadraticAffineSchemeDescentMap (normalizedDeck k f)) :=
    OriginalExceptionalDescendedWholeFaceCover.faceDescent_surjective k f
  exact Flat.epi_of_flat_of_surjective _

@[reassoc] theorem comparison_parameter (k f : Fin 4) :
    (actualDescendedComparison k f).hom ≫ downParameter k f = OriginalExceptionalActualParameter.descendedParameter k f := by
  apply (cancel_epi (quadraticAffineSchemeDescentMap (normalizedDeck k f))).mp
  rw [← Category.assoc, actualDescendedComparison_factor, Category.assoc, forgetCover_parameter,
    OriginalCrossedParameterCompatibility.actual_parameter, OriginalExceptionalActualParameter.original_s_factor]

@[reassoc] theorem inverse_parameter (k f : Fin 4) :
    (actualDescendedComparison k f).inv ≫ OriginalExceptionalActualParameter.descendedParameter k f = downParameter k f := by
  rw [Iso.inv_comp_eq]
  exact (comparison_parameter k f).symm

/-- The selected chart indices are the actual fixed fifteen-chart indices. -/
theorem selected_index (f : Fin 4) :
    OriginalSectorGraph.oldIndex (OriginalSmoothCommonFourCover.selected f) =
      OriginalSmoothActualFacePresentation.selectedChart f := by fin_cases f <;> rfl

def identifiedChart (i : Fin 10) (c : Fin 15) (a : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = a) :
    Spec (CommRingCat.of (OriginalSectorCharts.Ring i a)) ⟶ OriginalSectorFinal.Model i := by
  subst a
  exact OriginalSectorFinal.chart i c

instance identifiedChart_open (i : Fin 10) (c : Fin 15) (a : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = a) : IsOpenImmersion (identifiedChart i c a h) := by
  subst a
  exact inferInstanceAs (IsOpenImmersion (OriginalSectorFinal.chart i c))

@[reassoc] theorem identifiedChart_parameter (i : Fin 10) (c : Fin 15) (a : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = a) : identifiedChart i c a h ≫ OriginalSectorFinal.parameter i =
      OriginalSectorCharts.parameter i a := by
  subst a
  exact OriginalSectorFinal.chart_parameter i c

@[reassoc] theorem identifiedChart_original (i : Fin 10) (c : Fin 15) (a : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = a) : identifiedChart i c a h ≫ OriginalSectorFinal.toOriginal i =
      OriginalSectorCharts.toOriginal i a := by
  subst a
  exact OriginalSectorFinal.chart_toOriginal i c

instance baseMap_open (k : Fin 4) : IsOpenImmersion (baseMap k) := by
  letI : IsOpenImmersion (localizationAwaySpecι (OriginalExceptionalCommonRoot.Face k)
    (OriginalExceptionalCommonRoot.rightB k)) := localizationAwaySpecι_isOpenImmersion _ _
  letI := OriginalCommonFaceCoefficientSquares.right_open k
  rw [baseMap, baseHom, CommRingCat.ofHom_comp, Spec.map_comp]
  change IsOpenImmersion (localizationAwaySpecι (OriginalExceptionalCommonRoot.Face k)
    (OriginalExceptionalCommonRoot.rightB k) ≫
    Spec.map (CommRingCat.ofHom (OriginalCommonFaceCoefficientSquares.polynomialToCommon k)))
  infer_instance

def downToFinal (k f : Fin 4) : SmoothDown k f ⟶ OriginalSectorFinal.Model (originalExceptionalNeighbor k) :=
  pullback.fst _ _ ≫ identifiedChart (originalExceptionalNeighbor k)
    (OriginalSmoothCommonFourCover.selected f) (OriginalSmoothActualFacePresentation.selectedChart f) (selected_index f)
instance downToFinal_open (k f : Fin 4) : IsOpenImmersion (downToFinal k f) := by
  unfold downToFinal
  infer_instance

@[reassoc] theorem downToFinal_parameter (k f : Fin 4) : downToFinal k f ≫
    OriginalSectorFinal.parameter (originalExceptionalNeighbor k) = downParameter k f := by
  rw [downToFinal, Category.assoc, identifiedChart_parameter]
  rfl
@[reassoc] theorem downToFinal_original (k f : Fin 4) : downToFinal k f ≫
    OriginalSectorFinal.toOriginal (originalExceptionalNeighbor k) = pullback.fst _ _ ≫
      OriginalSectorCharts.toOriginal (originalExceptionalNeighbor k) (OriginalSmoothActualFacePresentation.selectedChart f) := by
  rw [downToFinal, Category.assoc, identifiedChart_original]

def exceptionalToSmoothFinal (k f : Fin 4) : DescendedFace k f ⟶
    OriginalSectorFinal.Model (originalExceptionalNeighbor k) :=
  (actualDescendedComparison k f).hom ≫ downToFinal k f
instance exceptionalToSmoothFinal_open (k f : Fin 4) : IsOpenImmersion (exceptionalToSmoothFinal k f) := by
  unfold exceptionalToSmoothFinal
  infer_instance

@[reassoc] theorem final_parameter (k f : Fin 4) : exceptionalToSmoothFinal k f ≫
    OriginalSectorFinal.parameter (originalExceptionalNeighbor k) =
      descendedToFinal k f ≫ OriginalExceptionalFinal.parameter := by
  rw [exceptionalToSmoothFinal, Category.assoc, downToFinal_parameter, comparison_parameter]
  rfl

/-- Literal base change at s=0, without reduction or radicalization. -/
def literalZeroMap (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.descendedParameter k f) (polynomialZeroLocusι ℂ) ⟶
      pullback (downParameter k f) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (actualDescendedComparison k f).hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (comparison_parameter k f).symm) (by simp)
instance literalZeroMap_isIso (k f : Fin 4) : IsIso (literalZeroMap k f) := by
  unfold literalZeroMap
  infer_instance

def literalZeroIso (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.descendedParameter k f) (polynomialZeroLocusι ℂ) ≅
      pullback (downParameter k f) (polynomialZeroLocusι ℂ) := asIso (literalZeroMap k f)

@[reassoc] theorem literalZero_original (k f : Fin 4) : (literalZeroIso k f).hom ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (actualDescendedComparison k f).hom := by
  simp [literalZeroIso, literalZeroMap, pullback.map]
@[reassoc] theorem literalZero_zero (k f : Fin 4) : (literalZeroIso k f).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [literalZeroIso, literalZeroMap, pullback.map]

end OriginalCrossedFinalOpenInterfaces
end
end E11Paper1

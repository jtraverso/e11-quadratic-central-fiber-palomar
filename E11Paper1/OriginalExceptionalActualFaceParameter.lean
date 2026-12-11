module

public import E11Paper1.OriginalExceptionalActualFaceDescent

@[expose] public section

/-! Literal ORIGINAL s and literal central fibers on the normalized faces
identified with open subschemes of the actual exceptional final source. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalActualParameter
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalActualDescent

abbrev scaledGroundHom := quadraticUnitScaledGroundParameterHom
  (OriginalExceptionalFinal.coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ)))
  OriginalExceptionalFinal.unit
  (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ))

def normalizedParameter (k f : Fin 4) : NormalizedCoveredFace k f ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pullback.snd (normalizedToEquation k f) coverMap ≫ Spec.map (CommRingCat.ofHom scaledGroundHom)
def descendedParameter (k f : Fin 4) : DescendedFace k f ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  descendedToFinal k f ≫ OriginalExceptionalFinal.parameter

/-- The upstairs expression is delta times the normalized root, as required. -/
theorem scaledGroundHom_root : scaledGroundHom X =
    algebraMap (QuadraticUnitCover OriginalExceptionalFinal.unit) _
      (AdjoinRoot.root (quadraticUnitPolynomial OriginalExceptionalFinal.unit)) * AdjoinRoot.root _ :=
  quadraticUnitScaledGroundParameterHom_X _ _ _

theorem chartParameter_scaled (i : Fin 16) :
    e11UnitCoveredExceptionalChartParameterMap ℂ OriginalExceptionalFinal.unit
      OriginalExceptionalFinal.coefficientHom i =
      pullback.snd (e11ExceptionalChartEquationMap ℂ i) coverMap ≫
        Spec.map (CommRingCat.ofHom scaledGroundHom) := by
  unfold e11UnitCoveredExceptionalChartParameterMap
  rw [e11UnitCoveredExceptionalParameterMap_scaled]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t ≫ Spec.map (CommRingCat.ofHom scaledGroundHom))
      (e11UnitTwistedExceptionalChartInclusion_snd OriginalExceptionalFinal.unit ℂ
        OriginalExceptionalFinal.coefficientHom i))

@[reassoc]
theorem original_s_factor (k f : Fin 4) :
    quadraticAffineSchemeDescentMap (normalizedDeck k f) ≫ descendedParameter k f = normalizedParameter k f := by
  have h := congrArg (fun t => t ≫ e11UnitDescendedExceptionalChartParameterMap ℂ
    OriginalExceptionalFinal.unit OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f))
    (descent_factor k f)
  simp only [Category.assoc, e11UnitExceptionalChartDescentMap_over_parameter] at h
  calc
    quadraticAffineSchemeDescentMap (normalizedDeck k f) ≫ descendedParameter k f =
        quadraticAffineSchemeDescentMap (normalizedDeck k f) ≫ descendedToChart k f ≫
          e11UnitDescendedExceptionalChartParameterMap ℂ OriginalExceptionalFinal.unit
            OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) := by
      simp only [descendedParameter, descendedToFinal, Category.assoc, OriginalExceptionalFinal.chart_parameter]
    _ = normalizedToChart k f ≫ e11UnitCoveredExceptionalChartParameterMap ℂ
          OriginalExceptionalFinal.unit OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) := h
    _ = normalizedParameter k f := by
      rw [chartParameter_scaled]
      change (chartFaceIso k f).hom ≫ faceToChart k f ≫
        pullback.snd (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) coverMap ≫
          Spec.map (CommRingCat.ofHom scaledGroundHom) = _
      exact (congrArg (fun t => (chartFaceIso k f).hom ≫ t)
        (Category.assoc (faceToChart k f)
          (pullback.snd (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) coverMap)
          (Spec.map (CommRingCat.ofHom scaledGroundHom))).symm).trans
        (chartFaceIso_cover_assoc k f (Spec.map (CommRingCat.ofHom scaledGroundHom)))

/-- The normalized source is exactly the actual root-cover base change of the descended open. -/
theorem effective_descent (k f : Fin 4) : IsPullback
    (quadraticAffineSchemeDescentMap (normalizedDeck k f)) (coverProjection k f)
    (Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom OriginalExceptionalFinal.unit
      (coverProjection k f) (normalizedDeck k f) (normalizedDeck_cover k f))))
    (quadraticUnitCoverMap OriginalExceptionalFinal.unit) :=
  quadraticAffineSchemeEffectiveDescent_isPullback OriginalExceptionalFinal.unit
    (coverProjection k f) (normalizedDeck k f) (normalizedDeck_sq k f) (normalizedDeck_cover k f)

def literalZeroIso (k f : Fin 4) :
    pullback (descendedParameter k f) (polynomialZeroLocusι ℂ) ≅
      pullback (descendedToFinal k f) OriginalExceptionalFinal.fiberInclusion :=
  (pullbackRightPullbackFstIso OriginalExceptionalFinal.parameter (polynomialZeroLocusι ℂ)
    (descendedToFinal k f)).symm

def zeroToFinal (k f : Fin 4) : pullback (descendedParameter k f) (polynomialZeroLocusι ℂ) ⟶
    OriginalExceptionalFinal.ZeroFiber :=
  (literalZeroIso k f).hom ≫ pullback.snd (descendedToFinal k f) OriginalExceptionalFinal.fiberInclusion
instance (k f : Fin 4) : IsOpenImmersion (zeroToFinal k f) := by
  unfold zeroToFinal
  infer_instance

@[reassoc]
theorem zeroToFinal_triangle (k f : Fin 4) :
    zeroToFinal k f ≫ OriginalExceptionalFinal.fiberInclusion =
      pullback.fst (descendedParameter k f) (polynomialZeroLocusι ℂ) ≫ descendedToFinal k f := by
  exact (Category.assoc _ _ _).trans
    (pullbackRightPullbackFstIso_inv_snd_fst OriginalExceptionalFinal.parameter
      (polynomialZeroLocusι ℂ) (descendedToFinal k f))

def zeroDescent (k f : Fin 4) : pullback (normalizedParameter k f) (polynomialZeroLocusι ℂ) ⟶
    pullback (descendedParameter k f) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (quadraticAffineSchemeDescentMap (normalizedDeck k f)) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (original_s_factor k f).symm) (by simp)

@[reassoc]
theorem zeroDescent_fst (k f : Fin 4) :
    zeroDescent k f ≫ pullback.fst (descendedParameter k f) (polynomialZeroLocusι ℂ) =
      pullback.fst (normalizedParameter k f) (polynomialZeroLocusι ℂ) ≫
        quadraticAffineSchemeDescentMap (normalizedDeck k f) := by
  simp only [zeroDescent, pullback.map, pullback.lift_fst]

end OriginalExceptionalActualParameter
end
end E11Paper1

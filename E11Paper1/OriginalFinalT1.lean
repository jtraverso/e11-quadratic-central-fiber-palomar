module

public import E11Paper1.OriginalFinalFiberDescent
public import E11Paper1.OriginalFinalGlobalSmoothness
public import E11Paper1.OriginalFinalAtlasCoverage

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace OriginalFinalT1
open OriginalFinalGlobalGlue (Model ι parameter toOriginal toGlobalQuadratic)
open OriginalFinalAtlas (ZeroFiber)
open OriginalFinalCentralFiber (fiberι)
open OriginalFinalFiberCharts (smoothFiberChart smoothChart)
open OriginalFinalFiberComponents (exceptionalFiberChart smoothTrace exceptionalTrace)
open OriginalFinalFiberDescent (componentIdeal exceptionalChart)
open OriginalSectorCentralFiber (F active)
open OriginalExceptionalFinal (unit coefficientHom)
open OriginalFinalRelativeNormalization (refinement toQuadratic)

/-- Strict normal crossings on the actual parameter-zero fibre of the glued
model, with reduced component ideals descended from the fibre itself. -/
structure LiteralCentralFiber : Prop where
  reduced : AlgebraicGeometry.IsReduced ZeroFiber
  cover : ∀ z : ZeroFiber, (∃ i c y, smoothFiberChart i c y = z) ∨
    (∃ c y, exceptionalFiberChart c y = z)

  smoothCartesian : ∀ i c, IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span {OriginalFinalFiberCharts.fiberProduct i c}))))
    (smoothFiberChart i c) (smoothChart i c) fiberι
  exceptionalCartesian : ∀ c, IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span {e11UnitDescendedChartCentralFiberGenerator ℂ unit coefficientHom c}))))
    (exceptionalFiberChart c) (exceptionalChart c) fiberι

  smoothSNC : ∀ i c (p : Ideal (HypChartRing (F i c))) [p.IsPrime],
    IsStrictNormalCrossingsAt (active c) (fun r => hypX r) p
  exceptionalSNC : E11UnitDescendedExceptionalStrictSNC ℂ unit coefficientHom
  componentIntersection : fiberι.ker = ⨅ C : irreducibleComponents ZeroFiber, componentIdeal C
  smoothComponentRestriction : ∀ i c C,
    (componentIdeal C).comap (smoothChart i c) = specIdealSheafOfIdeal (smoothTrace i c C)
  exceptionalComponentRestriction : ∀ c C,
    (componentIdeal C).comap (exceptionalChart c) = specIdealSheafOfIdeal (exceptionalTrace c C)
  smoothBranch : ∀ i c y (C : irreducibleComponents ZeroFiber),
    smoothFiberChart i c y ∈ (C : Set ZeroFiber) →
      ∃! r, r ∈ active c ∧ smoothTrace i c C ∈
        (Ideal.span {(hypX r : HypChartRing (F i c))}).minimalPrimes
  exceptionalBranch : ∀ c y (C : irreducibleComponents ZeroFiber),
    exceptionalFiberChart c y ∈ (C : Set ZeroFiber) →
      ∃! r, r ∈ e11ExceptionalRayLabels ∧ exceptionalTrace c C ∈
        (Ideal.span {e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c r}).minimalPrimes

  smoothFactor : ∀ i c
    (y : PrimeSpectrum (HypChartRing (F i c) ⧸ Ideal.span {OriginalFinalFiberCharts.fiberProduct i c}))
    (r : Fin 5), r ∈ active c →
    (hypX r : HypChartRing (F i c)) ∈ y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span
      {OriginalFinalFiberCharts.fiberProduct i c})) →
    ∃! C : irreducibleComponents ZeroFiber, smoothFiberChart i c y ∈ (C : Set ZeroFiber) ∧
      smoothTrace i c C ∈ (Ideal.span {hypX r}).minimalPrimes
  exceptionalFactor : ∀ c
    (y : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c))
    (r : RefinedRay), r ∈ e11ExceptionalRayLabels →
    e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c r ∈
      y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span
        {e11UnitDescendedChartCentralFiberGenerator ℂ unit coefficientHom c})) →
    ∃! C : irreducibleComponents ZeroFiber, exceptionalFiberChart c y ∈ (C : Set ZeroFiber) ∧
      exceptionalTrace c C ∈ (Ideal.span
        {e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c r}).minimalPrimes

  smoothLocalEquation : ∀ i c
    (y : PrimeSpectrum (HypChartRing (F i c) ⧸ Ideal.span {OriginalFinalFiberCharts.fiberProduct i c}))
    (C : irreducibleComponents ZeroFiber), smoothFiberChart i c y ∈ (C : Set ZeroFiber) →
    ∀ r ∈ active c, smoothTrace i c C ∈ (Ideal.span {hypX r}).minimalPrimes →
    let p := y.asIdeal.comap (Ideal.Quotient.mk _)
    (smoothTrace i c C).map (algebraMap _ (Localization.AtPrime p)) =
      (Ideal.span {(hypX r : HypChartRing (F i c))}).map (algebraMap _ (Localization.AtPrime p))
  exceptionalLocalEquation : ∀ c
    (y : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c))
    (C : irreducibleComponents ZeroFiber), exceptionalFiberChart c y ∈ (C : Set ZeroFiber) →
    ∀ r ∈ e11ExceptionalRayLabels,
    exceptionalTrace c C ∈ (Ideal.span
      {e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c r}).minimalPrimes →
    let p := y.asIdeal.comap (Ideal.Quotient.mk _)
    (exceptionalTrace c C).map (algebraMap _ (Localization.AtPrime p)) =
      (Ideal.span {e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c r}).map
        (algebraMap _ (Localization.AtPrime p))


theorem centralFiber : LiteralCentralFiber where
  reduced := OriginalFinalCentralFiber.reduced
  cover z := by
    obtain ⟨i, y, hy⟩ := OriginalFinalCentralFiber.sector_cover z
    cases i with
    | none =>
      right
      let e := OriginalFinalSectors.exceptionalZeroIso
      obtain ⟨c, w, hw⟩ := OriginalFinalFiberComponents.exceptionalFiberChart_cover (e.hom y)
      refine ⟨c, w, hw.trans ?_⟩
      change (e.hom ≫ e.inv ≫ OriginalFinalCentralFiber.sectorι none) y = z
      rw [Iso.hom_inv_id_assoc]
      exact hy
    | some i =>
      left
      have hx : ι (some i) (pullback.fst _ (polynomialZeroLocusι ℂ) y) = fiberι z := by
        change (pullback.fst _ _ ≫ ι (some i)) y = fiberι z
        rw [← OriginalFinalCentralFiber.sectorι_fiberι, Scheme.Hom.comp_apply, hy]
      obtain ⟨c, w, hw⟩ := OriginalFinalFiberCharts.smoothFiberChart_cover_sector i z
        (pullback.fst (OriginalFinalSectors.parameter (some i)) (polynomialZeroLocusι ℂ) y) hx
      exact ⟨i, c, w, hw⟩

  smoothCartesian := OriginalFinalFiberDescent.smoothFiberChart_square
  exceptionalCartesian := OriginalFinalFiberDescent.exceptionalFiberChart_square
  smoothSNC := OriginalFinalFiberCharts.smoothChart_strict_snc
  exceptionalSNC := OriginalFinalFiberCharts.exceptional_sector_strict_snc
  componentIntersection := OriginalFinalFiberDescent.fiber_kernel_eq_component_intersection
  smoothComponentRestriction := OriginalFinalFiberDescent.smooth_component_ideal
  exceptionalComponentRestriction := OriginalFinalFiberDescent.exceptional_component_ideal
  smoothBranch := OriginalFinalFiberComponents.smooth_component_factor
  exceptionalBranch := OriginalFinalFiberComponents.exceptional_component_factor
  smoothFactor := OriginalFinalFiberComponents.smooth_factor_component
  exceptionalFactor := OriginalFinalFiberComponents.exceptional_factor_component
  smoothLocalEquation := OriginalFinalFiberComponents.smooth_trace_local_eq
  exceptionalLocalEquation := OriginalFinalFiberComponents.exceptional_trace_local_eq

/-- The concrete T1 statement for the original pencil and the constructed
quadratic modification. All maps and the central fibre are fixed by the
construction. -/
structure Statement : Prop where
  square : toOriginal ≫ originalPencilGlobalFamilyParameter =
    parameter ≫ bZeroIncidenceSquareParameter
  normalizationFactor : refinement ≫ toQuadratic = toGlobalQuadratic
  normalizationIntegral : IsIntegralHom toQuadratic
  normalizationParameter : refinement ≫ OriginalFinalRelativeNormalization.parameter = parameter
  normalizationCharts : ∀ x : OriginalFinalRelativeNormalization.Normalization,
    ∃ i y, OriginalFinalAbsoluteNormalization.chartι i y = x
  sectorComparison : ∀ i, OriginalFinalAbsoluteNormalization.sectorRefinement i ≫
    OriginalFinalAbsoluteNormalization.chartι i = ι i ≫ refinement
  sectorOverlap : ∀ i j : OriginalReducedCoverIndex,
    IsPullback (OriginalFinalGluePairs.leg i j)
      ((OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i) (ι i) (ι j)
  tripleCocycle : ∀ i j k : OriginalReducedCoverIndex,
    OriginalFinalGlobalGlue.tripleTransition i j k ≫
      OriginalFinalGlobalGlue.tripleTransition j k i ≫
      OriginalFinalGlobalGlue.tripleTransition k i j = 𝟙 _
  sourceOpen : ∀ a : OriginalFinalAtlas.Index, IsOpenImmersion (OriginalFinalAtlas.inclusion a)
  sourceCovered : ∀ x : Model, ∃ a y, OriginalFinalAtlas.inclusion a y = x
  targetCovered : ∀ z : OriginalPencilGlobalQuadraticFamily, ∃ a y,
    (OriginalFinalAtlas.inclusion a ≫ toGlobalQuadratic) y = z
  bZeroCovered : ∀ (z : OriginalPencilGlobalQuadraticFamily)
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0)),
    originalPencilGlobalFamilyChart 0 p = originalPencilGlobalQuadraticProjection z →
    originalExceptionalSparseValue ∈ p.asIdeal →
    ∃ j : Fin 10, ∃ y, originalReducedQuadraticChartι (some j) y = z
  totalSmooth : Smooth OriginalFinalGlobalSmoothness.structureMap
  literalCentralFiber : LiteralCentralFiber

theorem complete : Statement where
  square := OriginalFinalGlobalGlue.literal_square
  normalizationFactor := OriginalFinalRelativeNormalization.refinement_factor
  normalizationIntegral := OriginalFinalRelativeNormalization.integral
  normalizationParameter := OriginalFinalRelativeNormalization.refinement_parameter
  normalizationCharts := OriginalFinalAbsoluteNormalization.chart_cover
  sectorComparison := OriginalFinalAbsoluteNormalization.sectorRefinement_global
  sectorOverlap := OriginalFinalGlobalGlue.overlap_isPullback
  tripleCocycle := OriginalFinalGlobalGlue.glueData.cocycle
  sourceOpen _ := inferInstance
  sourceCovered := OriginalFinalAtlas.source_covered
  targetCovered := OriginalFinalAtlasCoverage.target_covered
  bZeroCovered := OriginalFinalAtlas.exceptional_BZero_in_smooth
  totalSmooth := OriginalFinalGlobalSmoothness.smooth
  literalCentralFiber := centralFiber

end OriginalFinalT1
end
end E11Paper1


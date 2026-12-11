module

public import PalomarPencil
public import E11Paper1.OriginalFinalT1

@[expose] public section

/-! The literal central fiber in the standalone Palomar statement is the
central fiber of the model constructed in E11. -/
namespace E11Palomar

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open E11Paper1
open E11Paper1.OriginalSectorCentralFiber (F active)
open E11Paper1.OriginalExceptionalFinal (unit coefficientHom)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem strictSNC_of_port {A L : Type} [CommRing A]
    (labels : Finset L) (equations : L → A) (p : Ideal A) [p.IsPrime]
    (h : IsStrictNormalCrossingsAt labels equations p) :
    StrictNormalCrossingsAt labels equations p :=
  ⟨h.regular, h.unit_of_notMem, h.parameters⟩

def smoothFiberData (i : Fin 10) (c : Fin 15) :
    FiberChart OriginalFinalGlobalGlue.parameter where
  ring := HypChartRing (F i c)
  commRing := inferInstance
  labels := Fin 5
  active := active c
  equation r := hypX r
  ambient := OriginalFinalFiberCharts.smoothChart i c
  ambientOpen := inferInstanceAs (IsOpenImmersion (OriginalFinalFiberCharts.smoothChart i c))
  fiber := OriginalFinalFiberCharts.smoothFiberChart i c
  cartesian := OriginalFinalT1.centralFiber.smoothCartesian i c
  snc p _ := strictSNC_of_port _ _ p (OriginalFinalT1.centralFiber.smoothSNC i c p)
  branch := OriginalFinalT1.centralFiber.smoothBranch i c
  factor := OriginalFinalT1.centralFiber.smoothFactor i c
  localEquation := OriginalFinalT1.centralFiber.smoothLocalEquation i c

abbrev ExceptionalFiberRing (c : Fin 16) := quadraticFixedSubring
  (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom c))

def exceptionalFiberData (c : Fin 16) :
    FiberChart OriginalFinalGlobalGlue.parameter where
  ring := ExceptionalFiberRing c
  commRing := inferInstance
  labels := RefinedRay
  active := e11ExceptionalRayLabels
  equation := e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c
  ambient := OriginalFinalFiberDescent.exceptionalChart c
  ambientOpen := inferInstanceAs (IsOpenImmersion (OriginalFinalFiberDescent.exceptionalChart c))
  fiber := OriginalFinalFiberComponents.exceptionalFiberChart c
  cartesian := OriginalFinalT1.centralFiber.exceptionalCartesian c
  snc p _ := strictSNC_of_port _ _ p (OriginalFinalT1.centralFiber.exceptionalSNC.2.2.2.2.1 c p)
  branch := OriginalFinalT1.centralFiber.exceptionalBranch c
  factor := OriginalFinalT1.centralFiber.exceptionalFactor c
  localEquation := OriginalFinalT1.centralFiber.exceptionalLocalEquation c

def literalCentralFiber : LiteralSNC OriginalFinalGlobalGlue.parameter where
  closed := inferInstanceAs (IsClosedImmersion OriginalFinalCentralFiber.fiberι)
  reduced := OriginalFinalT1.centralFiber.reduced
  chart := Sum.elim (fun a => smoothFiberData a.1 a.2) exceptionalFiberData
  cover z := by
    rcases OriginalFinalT1.centralFiber.cover z with ⟨i, c, y, hy⟩ | ⟨c, y, hy⟩
    · exact ⟨Sum.inl (i, c), y, hy⟩
    · exact ⟨Sum.inr c, y, hy⟩
  componentIntersection := OriginalFinalT1.centralFiber.componentIntersection
  componentRestriction a C := by
    cases a with
    | inl a => exact OriginalFinalT1.centralFiber.smoothComponentRestriction a.1 a.2 C
    | inr c => exact OriginalFinalT1.centralFiber.exceptionalComponentRestriction c C


open OriginalFinalGlobalGlue (Model toGlobalQuadratic)
open OriginalFinalRelativeNormalization (Normalization)

def quadraticModel : QuadraticModel originalPencil where
  scheme := Model
  comparison := toGlobalQuadratic
  quasiCompact := inferInstanceAs (QuasiCompact toGlobalQuadratic)
  quasiSeparated := inferInstanceAs (QuasiSeparated toGlobalQuadratic)
  smooth := by
    change Smooth (toGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter ≫ ground)
    rw [← Category.assoc]
    exact OriginalFinalT1.complete.totalSmooth
  sector := OriginalFinalSectors.Model
  sectorInclusion := OriginalFinalGlobalGlue.ι
  overlapScheme := OriginalFinalGluePairs.Overlap
  overlapLeg := OriginalFinalGluePairs.leg
  transition := OriginalFinalGluePairs.pair
  overlapCartesian := OriginalFinalT1.complete.sectorOverlap
  tripleTransition := OriginalFinalGlobalGlue.tripleTransition
  tripleCocycle := OriginalFinalT1.complete.tripleCocycle
  normalizationChart i := Spec (OriginalFinalAbsoluteNormalization.AbsoluteRing i)
  normalizationInclusion := OriginalFinalAbsoluteNormalization.chartι
  normalizationCovered := OriginalFinalT1.complete.normalizationCharts
  sectorRefinement := OriginalFinalAbsoluteNormalization.sectorRefinement
  sectorComparison := OriginalFinalT1.complete.sectorComparison
  normalizationIntegral := OriginalFinalT1.complete.normalizationIntegral
  normalizationFactor := OriginalFinalT1.complete.normalizationFactor
  atlasIndex := OriginalFinalAtlas.Index
  atlas := OriginalFinalAtlas.chart
  atlasInclusion := OriginalFinalAtlas.inclusion
  atlasAffine := fun a => inferInstanceAs (IsAffine (OriginalFinalAtlas.chart a))
  atlasOpen := OriginalFinalT1.complete.sourceOpen
  sourceCovered := OriginalFinalT1.complete.sourceCovered
  targetCovered := OriginalFinalT1.complete.targetCovered
  bZeroCovered := exceptional_bZero_coverage
  literalCentralFiber := literalCentralFiber

end
end E11Palomar

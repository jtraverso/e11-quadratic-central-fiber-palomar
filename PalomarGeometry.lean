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

def reducedToOriginal (i : OriginalReducedCoverIndex) :
    OriginalReducedCoverChart i ⟶ Chart (sectorChartIndex i) := by
  cases i with
  | none => exact originalPencilOpenGraphSpec 0
  | some j => exact 𝟙 _

theorem reducedToOriginal_over (i : OriginalReducedCoverIndex) :
    reducedToOriginal i ≫ originalPencil.chart (sectorChartIndex i) = originalReducedCoverι i := by
  cases i with
  | none => rfl
  | some j => exact Category.id_comp _

def sectorProjection (i : OriginalReducedCoverIndex) :
    OriginalFinalSectors.Model i ⟶ Chart (sectorChartIndex i) :=
  (OriginalFinalSectors.member i).toTarget ≫
    pullback.fst (originalReducedCoverι i) originalPencilGlobalQuadraticProjection ≫
    reducedToOriginal i

theorem sectorOverOriginal (i : OriginalReducedCoverIndex) :
    sectorProjection i ≫ originalPencil.chart (sectorChartIndex i) =
      OriginalFinalGlobalGlue.ι i ≫ toGlobalQuadratic ≫ quadraticProjection originalPencil := by
  let f := (OriginalFinalSectors.member i).toTarget
  let p := originalPencilGlobalQuadraticProjection
  let g := originalReducedCoverι i
  let u := pullback.fst g p
  let v := pullback.snd g p
  let j := OriginalFinalGlobalGlue.ι i
  let k := originalPencil.chart (sectorChartIndex i)
  let r := reducedToOriginal i
  change (f ≫ u ≫ r) ≫ k = j ≫ toGlobalQuadratic ≫ p
  have h₁ : (f ≫ u ≫ r) ≫ k = f ≫ u ≫ r ≫ k :=
    (Category.assoc f (u ≫ r) k).trans
      (congrArg (fun m => f ≫ m) (Category.assoc u r k))
  have h₂ : u ≫ r ≫ k = u ≫ g :=
    congrArg (fun m => u ≫ m) (reducedToOriginal_over i)
  have h₃ : u ≫ g = v ≫ p := pullback.condition
  have h₄ : f ≫ v = j ≫ toGlobalQuadratic :=
    (OriginalFinalGlobalGlue.ι_toGlobalQuadratic i).symm
  exact h₁.trans ((congrArg (fun m => f ≫ m) (h₂.trans h₃)).trans
    ((Category.assoc f v p).symm.trans
      ((congrArg (fun m => m ≫ p) h₄).trans (Category.assoc j toGlobalQuadratic p))))

theorem overlapFaceSquare (i j : OriginalReducedCoverIndex) :
    (OriginalFinalGluePairs.leg i j ≫ sectorProjection i) ≫ originalPencil.chart (sectorChartIndex i) =
      (((OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i) ≫ sectorProjection j) ≫
        originalPencil.chart (sectorChartIndex j) := by
  let a := OriginalFinalGluePairs.leg i j
  let b := (OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i
  let c := toGlobalQuadratic ≫ quadraticProjection originalPencil
  have h (k : OriginalReducedCoverIndex) :
      sectorProjection k ≫ originalPencil.chart (sectorChartIndex k) =
        OriginalFinalGlobalGlue.ι k ≫ c := sectorOverOriginal k
  calc
    _ = (a ≫ OriginalFinalGlobalGlue.ι i) ≫ c :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => a ≫ m) (h i)).trans (Category.assoc _ _ _).symm)
    _ = (b ≫ OriginalFinalGlobalGlue.ι j) ≫ c :=
      congrArg (fun m => m ≫ c) (OriginalFinalGlobalGlue.overlap_isPullback i j).w
    _ = _ := ((Category.assoc _ _ _).trans
      ((congrArg (fun m => b ≫ m) (h j).symm).trans (Category.assoc _ _ _).symm))

def overlapToFace (i j : OriginalReducedCoverIndex) :
    OriginalFinalGluePairs.Overlap i j ⟶ Overlap (sectorChartIndex i) (sectorChartIndex j) :=
  (originalPencil.overlap (sectorChartIndex i) (sectorChartIndex j)).lift
    (OriginalFinalGluePairs.leg i j ≫ sectorProjection i)
    (((OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i) ≫ sectorProjection j)
    (overlapFaceSquare i j)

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
  sectorOpen i := inferInstanceAs (IsOpenImmersion (OriginalFinalGlobalGlue.ι i))
  sectorCovered := OriginalFinalGlobalGlue.cover
  sectorProjection := sectorProjection
  sectorOverOriginal := sectorOverOriginal
  overlapScheme := OriginalFinalGluePairs.Overlap
  overlapLeg := OriginalFinalGluePairs.leg
  transition := OriginalFinalGluePairs.pair
  overlapCartesian := OriginalFinalT1.complete.sectorOverlap
  overlapOpen := OriginalFinalGluePairs.leg_open
  transitionReverse := OriginalFinalGluePairs.pair_reverse
  overlapToFace := overlapToFace
  overlapLeftOnFace i j := (originalPencil.overlap (sectorChartIndex i) (sectorChartIndex j)).lift_fst _ _ _
  overlapRightOnFace i j :=
    ((originalPencil.overlap (sectorChartIndex i) (sectorChartIndex j)).lift_snd _ _ _).trans
      (Category.assoc _ _ _)
  tripleTransition := OriginalFinalGlobalGlue.tripleTransition
  tripleProjection := OriginalFinalGlobalGlue.tripleTransition_fac
  tripleCocycle := OriginalFinalT1.complete.tripleCocycle
  normalizationTarget := OriginalFinalNormalizationCharts.targetOpen
  normalizationTargetAffine := OriginalFinalNormalizationCharts.targetOpen_affine
  normalizationTargetCovered z := by
    obtain ⟨i, y, hy⟩ := OriginalFinalNormalizationCharts.chart_cover z
    exact ⟨i, y, trivial, hy⟩
  absoluteSections := OriginalFinalAbsoluteNormalization.absoluteSections
  absoluteSectionsOverBase := OriginalFinalAbsoluteNormalization.absoluteSections_over_base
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
  atlasSector a := a.1
  atlasInSector a := (OriginalFinalSectors.atlas a.1).f a.2
  atlasFactor _ := rfl
  sectorAtlasCovered i x := by
    obtain ⟨c, y, hy⟩ := OriginalFinalSectors.chart_cover i x
    exact ⟨⟨i, c⟩, y, rfl, congrArg (OriginalFinalGlobalGlue.ι i) hy⟩
  atlasAffine := fun a => inferInstanceAs (IsAffine (OriginalFinalAtlas.chart a))
  atlasOpen := OriginalFinalT1.complete.sourceOpen
  sourceCovered := OriginalFinalT1.complete.sourceCovered
  targetCovered := OriginalFinalT1.complete.targetCovered
  bZeroCovered := exceptional_bZero_coverage
  literalCentralFiber := literalCentralFiber

end
end E11Palomar

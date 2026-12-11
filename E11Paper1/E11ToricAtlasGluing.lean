module

public import E11Paper1.ToricSchemeGluing
public import E11Paper1.UnimodularAffineToricChart
public import E11Paper1.E11ToricGlobalCoordinates

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

/-!
# Gluing interface for the 96 global E11 toric charts

The index type below contains the sixteen exceptional cells and all eighty
occurrences of cells in the ten smooth charts.  Some of the fifty-six local
smooth shapes recur in different global cones; retaining those occurrences is
essential for the global atlas.  This module turns their matrix certificates
into a canonical family of smooth affine schemes.  A geometric realization
only has to identify its charts with this family and verify the usual
compatibility on overlaps; the global structure morphism and its smoothness
then follow internally.
-/

/-- The 96 relative cell matrices in the exact order of
`globalMaximalCellList`: eighty smooth occurrences followed by sixteen
exceptional occurrences. -/
def e11GlobalRelativeCellMatrices :
    List (Matrix (Fin 4) (Fin 4) ℤ) :=
  globalRefinedCellLatticeMatrices

/-- The matrix list has the same certified length as the global maximal-cell
list. -/
theorem e11GlobalRelativeCellMatrices_length :
    e11GlobalRelativeCellMatrices.length = 96 := by
  exact globalRefinedCellLatticeMatrices_length

/-- Indices for the complete global affine atlas, aligned literally with the
ordered 96-cell list. -/
abbrev E11AffineChartIndex := Fin 96

set_option maxRecDepth 50000 in
/-- The global atlas has exactly the 96 maximal-cell occurrences certified by
`globalMaximalCellList`. -/
theorem e11AffineChartIndex_card : Fintype.card E11AffineChartIndex = 96 := by
  rfl

set_option maxRecDepth 50000 in
/-- All eighty smooth-chart cell occurrences are relatively unimodular. -/
theorem smoothGlobalChartCells_relative_unimodularity_certificate :
    smoothChartCellLists.flatten.Forall IsSmoothRelativelyUnimodular := by
  decide

/-- The certified relative ray matrix attached to an atlas index. -/
def e11AffineChartMatrix (i : E11AffineChartIndex) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  e11GlobalRelativeCellMatrices.get
    (Fin.cast e11GlobalRelativeCellMatrices_length.symm i)

set_option maxRecDepth 50000 in
/-- Every matrix in the ordered global matrix list is unimodular. -/
theorem e11GlobalRelativeCellMatrices_det_isUnit :
    e11GlobalRelativeCellMatrices.Forall fun A => IsUnit A.det := by
  exact globalRefinedCellLatticeMatrices_det_isUnit

/-- Every matrix in the complete atlas index is unimodular. -/
theorem e11AffineChartMatrix_det_isUnit
    (i : E11AffineChartIndex) :
    IsUnit (e11AffineChartMatrix i).det := by
  exact List.forall_iff_forall_mem.mp
    e11GlobalRelativeCellMatrices_det_isUnit _ (List.get_mem _ _)

/-- The global maximal cell selected by the same occurrence index as its
relative matrix. -/
def e11AffineChartGlobalCell (i : E11AffineChartIndex) : GlobalRefinedCell :=
  globalMaximalCellList.get
    (Fin.cast globalMaximalCellList_length.symm i)

/-- The matrix and cell selected by an atlas index are now definitionally
aligned in the same global lattice, not merely in parallel local bases. -/
theorem e11AffineChartMatrix_eq_globalCellMatrix
    (i : E11AffineChartIndex) :
    e11AffineChartMatrix i =
      globalRefinedCellLatticeMatrix (e11AffineChartGlobalCell i) := by
  simp [e11AffineChartMatrix, e11GlobalRelativeCellMatrices,
    globalRefinedCellLatticeMatrices, e11AffineChartGlobalCell] <;> rfl

/-- Every indexed global cell belongs to the certified maximal-cell list. -/
theorem e11AffineChartGlobalCell_mem (i : E11AffineChartIndex) :
    e11AffineChartGlobalCell i ∈ globalMaximalCellList :=
  List.get_mem _ _

/-- Canonical affine toric scheme represented by one certified atlas index. -/
abbrev e11AffineChart
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) : Scheme :=
  UnimodularAffineToricChart R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)

/-- Canonical structure morphism of a certified chart. -/
def e11AffineChartStructureMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    e11AffineChart R i ⟶ Spec (CommRingCat.of R) :=
  unimodularAffineToricChartStructureMap R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)

/-- Every canonical chart in the 96-occurrence family is smooth over the base. -/
theorem e11AffineChart_structureMap_smooth
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    Smooth (e11AffineChartStructureMap R i) :=
  unimodularAffineToricChart_structureMap_smooth R
    (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)

/-- Scheme glue data whose open charts have been identified with every one of
the 96 occurrences in the canonical E11 atlas.  The equivalence prevents
charts from being lost or spuriously duplicated at the gluing interface. -/
structure E11ToricAtlasGlueData (R : Type u) [CommRing R] where
  data : Scheme.GlueData.{u}
  indexEquiv : data.J ≃ E11AffineChartIndex
  chartIso : ∀ j, data.U j ≅ e11AffineChart R (indexEquiv j)

namespace E11ToricAtlasGlueData

/-- The structure morphism on a realized chart, transported through its
chosen identification with the canonical E11 affine chart. -/
def chartStructureMap
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    (j : G.data.J) :
    G.data.U j ⟶ Spec (CommRingCat.of R) :=
  (G.chartIso j).hom ≫ e11AffineChartStructureMap R (G.indexEquiv j)

/-- Each transported chart structure morphism is smooth. -/
theorem chartStructureMap_smooth
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    (j : G.data.J) :
    Smooth (G.chartStructureMap j) := by
  unfold chartStructureMap
  letI : Smooth (G.chartIso j).hom := by infer_instance
  letI : Smooth (e11AffineChartStructureMap R (G.indexEquiv j)) :=
    e11AffineChart_structureMap_smooth R (G.indexEquiv j)
  infer_instance

/-- The sole extra equation needed to glue the canonical chart structure
morphisms to the base: equality after restriction to every overlap. -/
def StructureMapsCompatible
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R) : Prop :=
  ∀ i j,
    G.data.f i j ≫ G.chartStructureMap i =
      (G.data.t i j ≫ G.data.f j i) ≫ G.chartStructureMap j

/-- Global structure morphism obtained by gluing the compatible chart maps. -/
def globalStructureMap
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    (compatible : G.StructureMapsCompatible) :
    G.data.glued ⟶ Spec (CommRingCat.of R) :=
  glueCompatibleMorphisms G.data G.chartStructureMap compatible

/-- Once the overlap equations are supplied, the scheme obtained by gluing
all 96 certified global charts is smooth over the coefficient ring. -/
theorem globalStructureMap_smooth
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    (compatible : G.StructureMapsCompatible) :
    Smooth (G.globalStructureMap compatible) := by
  exact smooth_glueCompatibleMorphisms G.data G.chartStructureMap compatible
    G.chartStructureMap_smooth

end E11ToricAtlasGlueData

end

end E11Paper1

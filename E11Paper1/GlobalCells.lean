module

public import E11Paper1.LocalIncidence
public import E11Paper1.SmoothCharts

@[expose] public section

namespace E11Paper1

/-!
# The 96 global maximal cells

The eighty smooth-chart cells and sixteen E11 cells are mapped into the single
global refined-ray type.  All incidence counts below are reconstructed from
that one list.
-/

abbrev GlobalRefinedCell := Fin 4 → RefinedRay

def mapSmoothCells (m : SmoothRayMap) (cells : List SmoothCell) :
    List GlobalRefinedCell :=
  cells.map fun c j => m (c j)

def e11RayMap : Ray → RefinedRay
  | .v0 => .original 0 | .v1 => .original 1
  | .v2 => .original 2 | .v3 => .original 3
  | .m01 => .midpoint .m01 | .m02 => .midpoint .m02
  | .m03 => .midpoint .m03 | .m12 => .midpoint .m12
  | .m13 => .midpoint .m13 | .m23 => .midpoint .m23
  | .b => .barycentre

def e11GlobalCells : List GlobalRefinedCell :=
  localCells.map fun c j => e11RayMap (c j)

def smoothGlobalCellLists : List (List GlobalRefinedCell) :=
  [mapSmoothCells smoothRayMap1 smoothPatternA,
   mapSmoothCells smoothRayMap2 smoothPatternB,
   mapSmoothCells smoothRayMap3 smoothPatternC,
   mapSmoothCells smoothRayMap4 smoothPatternA,
   mapSmoothCells smoothRayMap5 smoothPatternB,
   mapSmoothCells smoothRayMap6 smoothPatternA,
   mapSmoothCells smoothRayMap7 smoothPatternD,
   mapSmoothCells smoothRayMap8 smoothPatternE,
   mapSmoothCells smoothRayMap9 smoothPatternF,
   mapSmoothCells smoothRayMap10 smoothPatternG]

def globalMaximalCellList : List GlobalRefinedCell :=
  smoothGlobalCellLists.flatten ++ e11GlobalCells

def globalRefinedCellVertices (c : GlobalRefinedCell) : Finset RefinedRay :=
  Finset.univ.image c

def globalRefinedCellSets : Finset (Finset RefinedRay) :=
  (globalMaximalCellList.map globalRefinedCellVertices).toFinset

def globalRefinedVertices : Finset RefinedRay :=
  globalRefinedCellSets.biUnion id

def globalRefinedEdges : Finset (Finset RefinedRay) :=
  globalRefinedCellSets.biUnion fun c => c.powersetCard 2

def globalRefinedFaces : Finset (Finset RefinedRay) :=
  globalRefinedCellSets.biUnion fun c => c.powersetCard 3

set_option maxRecDepth 5000 in
theorem e11RayMap_weights :
    ∀ r ∈ heightOneRays,
      globalSubdivisionHeight (e11RayMap r) = rayHeight r := by
  decide

set_option maxRecDepth 5000 in
theorem e11RayMap_covers_chart :
    (heightOneRays.map e11RayMap).toFinset = chartRays sigmaE := by
  decide

theorem smoothGlobalCellLists_length : smoothGlobalCellLists.length = 10 := by
  decide

theorem globalMaximalCellList_length : globalMaximalCellList.length = 96 := by
  decide

set_option maxRecDepth 5000 in
theorem globalRefinedCellSets_card : globalRefinedCellSets.card = 96 := by
  decide

set_option maxRecDepth 5000 in
theorem globalRefinedVertices_card : globalRefinedVertices.card = 26 := by
  decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem globalRefinedEdges_card : globalRefinedEdges.card = 122 := by
  decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem globalRefinedFaces_card : globalRefinedFaces.card = 192 := by
  decide

theorem global_dual_complex_f_vector :
    (globalRefinedVertices.card, globalRefinedEdges.card,
      globalRefinedFaces.card, globalRefinedCellSets.card) = (26, 122, 192, 96) := by
  rw [globalRefinedVertices_card, globalRefinedEdges_card,
    globalRefinedFaces_card, globalRefinedCellSets_card]

end E11Paper1

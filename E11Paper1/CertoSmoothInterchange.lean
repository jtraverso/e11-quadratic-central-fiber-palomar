module

public import E11Paper1.CertoToricInterchange
public import E11Paper1.SmoothCharts

@[expose] public section

namespace E11Paper1

/-!
# Lean/Certo interchange certificate for the smooth patterns

Certo independently reads the same seven pattern types as a compact 4-by-224
matrix and as a 224-by-224 block diagonal matrix.  Lean reconstructs both
aggregate invariants from `smoothPatternA` through `smoothPatternG`.
-/

/-- The seven distinct smooth cell lists, in the order used by Certo. -/
def smoothDistinctPatternCellLists : List (List SmoothCell) :=
  [smoothPatternA, smoothPatternB, smoothPatternC, smoothPatternD,
    smoothPatternE, smoothPatternF, smoothPatternG]

def smoothDistinctPatternCells : List SmoothCell :=
  smoothDistinctPatternCellLists.flatten

/-- Four consecutive ray columns for each of the 56 cells. -/
def smoothCertoPatternRayColumns : List SmoothRay :=
  smoothDistinctPatternCells.flatMap fun c => List.ofFn c

/-- Certo's compact 4-by-224 smooth-pattern matrix. -/
def smoothCertoPatternRayMatrix : List (List ℤ) :=
  List.ofFn fun i : Fin 4 =>
    smoothCertoPatternRayColumns.map fun r => smoothScaledCoord r i

def smoothCertoPatternRayMatrixFingerprint : Nat :=
  let initial := certoInterchangeStep (certoInterchangeStep 0 4)
    smoothCertoPatternRayColumns.length
  smoothCertoPatternRayMatrix.flatten.foldl
    (fun acc entry => certoInterchangeStep acc entry.toNat) initial

theorem smoothDistinctPatternCells_length :
    smoothDistinctPatternCells.length = 56 := by decide

set_option maxRecDepth 20000 in
theorem smoothCertoPatternRayMatrix_shape :
    smoothCertoPatternRayMatrix.length = 4 ∧
      smoothCertoPatternRayMatrix.Forall (fun row => row.length = 224) := by
  decide

set_option maxRecDepth 100000 in
/-- The fingerprint stored in
`certo/out/smooth_pattern_ray_matrix_rank.json`. -/
theorem smoothCertoPatternRayMatrixFingerprint_eq :
    smoothCertoPatternRayMatrixFingerprint = 1469205944144854144 := by
  decide

/-- Certo's block-diagonal determinant is the product of the 56 absolute
cell determinants.  Its exact value is `2^56`, the minimum allowed by the
index-two smooth lattice. -/
theorem smoothDistinctPatternCells_determinant_product :
    (smoothDistinctPatternCells.map fun c =>
      (smoothCellMatrix c).det.natAbs).prod = 2 ^ 56 := by
  decide

end E11Paper1

module

public import E11Paper1.GlobalCells

@[expose] public section

namespace E11Paper1

/-!
# One global lattice coordinate system for the refined E11 fan

The local determinant certificates were originally recorded in a separate
declared basis for each maximal original cone.  Scheme-theoretic transition
maps, however, must compare all refined cones inside one lattice.  The basis
below is the first smooth-chart basis
`(v₀, m₀₁, m₀₂, m₀₄)`.  Every one of the 26 refined rays has integral
coordinates in this basis.
-/

/-- Integral coordinates of every refined ray in the single global refined
lattice basis `(v₀, m₀₁, m₀₂, m₀₄)`. -/
def refinedRayGlobalLatticeCoord : RefinedRay → Fin 4 → ℤ
  | .original 0 => ![1, 0, 0, 0]
  | .original 1 => ![-1, 2, 0, 0]
  | .original 2 => ![-1, 0, 2, 0]
  | .original 3 => ![5, -2, -2, -4]
  | .original 4 => ![-1, 0, 0, 2]
  | .original 5 => ![-3, 0, 2, 2]
  | .original 6 => ![-3, 2, 0, 2]
  | .midpoint .m01 => ![0, 1, 0, 0]
  | .midpoint .m02 => ![0, 0, 1, 0]
  | .midpoint .m03 => ![3, -1, -1, -2]
  | .midpoint .m04 => ![0, 0, 0, 1]
  | .midpoint .m12 => ![-1, 1, 1, 0]
  | .midpoint .m13 => ![2, 0, -1, -2]
  | .midpoint .m14 => ![-1, 1, 0, 1]
  | .midpoint .m16 => ![-2, 2, 0, 1]
  | .midpoint .m23 => ![2, -1, 0, -2]
  | .midpoint .m24 => ![-1, 0, 1, 1]
  | .midpoint .m25 => ![-2, 0, 2, 1]
  | .midpoint .m26 => ![-2, 1, 1, 1]
  | .midpoint .m34 => ![2, -1, -1, -1]
  | .midpoint .m35 => ![1, -1, 0, -1]
  | .midpoint .m36 => ![1, 0, -1, -1]
  | .midpoint .m45 => ![-2, 0, 1, 2]
  | .midpoint .m46 => ![-2, 1, 0, 2]
  | .midpoint .m56 => ![-3, 1, 1, 2]
  | .barycentre => ![1, 0, 0, -1]

/-- The global ray coordinates, scaled by four in the original ambient
coordinates.  This is used only to verify the common integral coordinate
table without introducing rational arithmetic. -/
def refinedRayAmbientScaledCoord (r : RefinedRay) (i : Fin 4) : ℤ :=
  ((4 / (refinedRaySupport r).card : ℕ) : ℤ) *
    ∑ v ∈ refinedRaySupport r, globalRayCoord v i

/-- Ambient-scaled columns of the chosen global refined-lattice basis. -/
def refinedGlobalLatticeBasisMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => refinedRayAmbientScaledCoord
    (![RefinedRay.original 0, .midpoint .m01, .midpoint .m02,
      .midpoint .m04] j) i

/-- The integral global coordinates reconstruct the actual refined ray in
the common ambient realization. -/
theorem refinedRayGlobalLatticeCoord_reconstruct (r : RefinedRay) :
    refinedGlobalLatticeBasisMatrix.mulVec
        (refinedRayGlobalLatticeCoord r) =
      refinedRayAmbientScaledCoord r := by
  cases r with
  | original i => fin_cases i <;> decide
  | midpoint m => cases m <;> decide
  | barycentre => decide

/-- Ray matrix of a refined maximal cell in the single global lattice. -/
def globalRefinedCellLatticeMatrix (c : GlobalRefinedCell) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => refinedRayGlobalLatticeCoord (c j) i

/-- The 96 global cell matrices, now all expressed in one lattice basis. -/
def globalRefinedCellLatticeMatrices :
    List (Matrix (Fin 4) (Fin 4) ℤ) :=
  globalMaximalCellList.map globalRefinedCellLatticeMatrix

theorem globalRefinedCellLatticeMatrices_length :
    globalRefinedCellLatticeMatrices.length = 96 := by
  simp [globalRefinedCellLatticeMatrices, globalMaximalCellList_length]

set_option maxRecDepth 50000 in
/-- Every global refined cell is unimodular in the same global lattice. -/
theorem globalRefinedCellLatticeMatrices_det_isUnit :
    globalRefinedCellLatticeMatrices.Forall fun A => IsUnit A.det := by
  decide

end E11Paper1

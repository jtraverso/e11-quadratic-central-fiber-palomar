module

public import Mathlib.Tactic

@[expose] public section

namespace E11Paper1

/-!
# Exact certificate for the original seven-ray fan

This module encodes the rays and the eleven maximal cones stated in Sections
2 and 16 of the manuscript.  It recovers the eighteen edges and twenty-two
triangles from the maximal-cone list and checks all eleven determinants.
-/

abbrev GlobalVertex := Fin 7
abbrev GlobalCone := Fin 4 → GlobalVertex

def globalRayCoord : GlobalVertex → Fin 4 → ℤ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![1, 1, 0, 0]
  | 2 => ![1, 0, 1, 0]
  | 3 => ![1, 1, 1, 2]
  | 4 => ![-1, -1, -1, -1]
  | 5 => ![-1, -1, 0, -1]
  | 6 => ![-1, 0, -1, -1]

def globalFanHeight : GlobalVertex → ℤ
  | 0 => 4
  | 1 => -2
  | 2 => -5
  | 3 => -1
  | 4 => 7
  | 5 => 8
  | 6 => 3

def sigmaE : GlobalCone := ![0, 1, 2, 3]

/-- The eleven oriented maximal cones, in manuscript order. -/
def globalMaximalCones : List GlobalCone :=
  [sigmaE,
   ![0, 1, 2, 4], ![1, 2, 4, 6], ![2, 4, 5, 6],
   ![0, 1, 3, 4], ![1, 3, 4, 6],
   ![0, 2, 3, 4], ![2, 3, 4, 5],
   ![1, 2, 3, 6], ![2, 3, 5, 6],
   ![3, 4, 5, 6]]

def globalConeMatrix (c : GlobalCone) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => globalRayCoord (c j) i

def globalConeVertices (c : GlobalCone) : Finset GlobalVertex :=
  Finset.univ.image c

def globalConeSets : Finset (Finset GlobalVertex) :=
  (globalMaximalCones.map globalConeVertices).toFinset

def originalDoubleStrata : Finset (Finset GlobalVertex) :=
  globalConeSets.biUnion fun c => c.powersetCard 2

def originalTripleStrata : Finset (Finset GlobalVertex) :=
  globalConeSets.biUnion fun c => c.powersetCard 3

def globalConeDeterminants : List ℕ :=
  globalMaximalCones.map fun c => (globalConeMatrix c).det.natAbs

theorem globalMaximalCones_length : globalMaximalCones.length = 11 := by
  decide

theorem globalMaximalCones_nodup : globalMaximalCones.Nodup := by
  decide

set_option maxRecDepth 2000 in
theorem globalConeSets_card : globalConeSets.card = 11 := by
  decide

set_option maxRecDepth 4000 in
theorem originalDoubleStrata_card : originalDoubleStrata.card = 18 := by
  decide

set_option maxRecDepth 4000 in
theorem originalTripleStrata_card : originalTripleStrata.card = 22 := by
  decide

set_option maxRecDepth 4000 in
/-- One determinant of absolute value two followed by ten unimodular ones. -/
theorem globalConeDeterminants_exact :
    globalConeDeterminants = [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide

theorem sigmaE_determinant : (globalConeMatrix sigmaE).det = 2 := by
  decide

theorem unique_nonunimodular_cone_count :
    globalConeDeterminants.count 2 = 1 := by
  rw [globalConeDeterminants_exact]
  decide

theorem smooth_cone_count : globalConeDeterminants.count 1 = 10 := by
  rw [globalConeDeterminants_exact]
  decide

end E11Paper1

module

public import E11Paper1.ToricLocalModelCertificate
public import E11Paper1.CertoSmoothInterchange

@[expose] public section

namespace E11Paper1

/-!
# Relative lattice coordinates behind the Certo cone certificates

Certo computes multiplicity after expressing every ray in a declared lattice
basis.  This file reconstructs those intermediate coordinates in Lean.  Thus
the regularity check is not merely an ambient determinant comparison: every
cell matrix has determinant `±1` in its actual lattice.
-/

/-- The ordered scaled-coordinate basis used by Certo for the E11 lattice. -/
def e11DeclaredLatticeBasis : Fin 4 → Ray :=
  ![.v0, .m01, .m02, .b]

def e11DeclaredLatticeBasisMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => scaledCoord (e11DeclaredLatticeBasis j) i

/-- Coordinates of every E11 height-one ray in the declared lattice basis. -/
def e11RelativeRayCoord : Ray → Fin 4 → ℤ
  | .v0  => ![1, 0, 0, 0]
  | .v1  => ![-1, 2, 0, 0]
  | .v2  => ![-1, 0, 2, 0]
  | .v3  => ![1, -2, -2, 4]
  | .m01 => ![0, 1, 0, 0]
  | .m02 => ![0, 0, 1, 0]
  | .m03 => ![1, -1, -1, 2]
  | .m12 => ![-1, 1, 1, 0]
  | .m13 => ![0, 0, -1, 2]
  | .m23 => ![0, -1, 0, 2]
  | .b   => ![0, 0, 0, 1]

theorem e11RelativeRayCoord_reconstruct (r : Ray) :
    e11DeclaredLatticeBasisMatrix.mulVec (e11RelativeRayCoord r) =
      scaledCoord r := by
  cases r <;> decide

def e11RelativeCellMatrix (c : Cell) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => e11RelativeRayCoord (c j) i

def IsE11RelativelyUnimodular (c : Cell) : Prop :=
  (e11RelativeCellMatrix c).det.natAbs = 1

instance (c : Cell) : Decidable (IsE11RelativelyUnimodular c) := by
  unfold IsE11RelativelyUnimodular
  infer_instance

set_option maxRecDepth 10000 in
theorem localCells_relative_unimodularity_certificate :
    localCells.Forall IsE11RelativelyUnimodular := by
  decide

theorem e11RelativeCellMatrix_det_isUnit {c : Cell}
    (hc : IsE11RelativelyUnimodular c) :
    IsUnit (e11RelativeCellMatrix c).det :=
  Int.isUnit_iff_natAbs_eq.mpr hc

/-- The ordered scaled-coordinate basis used by Certo for every smooth
common-parity lattice. -/
def smoothDeclaredLatticeBasis : Fin 4 → SmoothRay :=
  ![0, 4, 5, 6]

def smoothDeclaredLatticeBasisMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => smoothScaledCoord (smoothDeclaredLatticeBasis j) i

/-- Coordinates of every smooth ray in the declared common-parity basis. -/
def smoothRelativeRayCoord : SmoothRay → Fin 4 → ℤ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![-1, 2, 0, 0]
  | 2 => ![-1, 0, 2, 0]
  | 3 => ![-1, 0, 0, 2]
  | 4 => ![0, 1, 0, 0]
  | 5 => ![0, 0, 1, 0]
  | 6 => ![0, 0, 0, 1]
  | 7 => ![-1, 1, 1, 0]
  | 8 => ![-1, 1, 0, 1]
  | 9 => ![-1, 0, 1, 1]

theorem smoothRelativeRayCoord_reconstruct (r : SmoothRay) :
    smoothDeclaredLatticeBasisMatrix.mulVec (smoothRelativeRayCoord r) =
      smoothScaledCoord r := by
  fin_cases r <;> decide

def smoothRelativeCellMatrix (c : SmoothCell) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => smoothRelativeRayCoord (c j) i

def IsSmoothRelativelyUnimodular (c : SmoothCell) : Prop :=
  (smoothRelativeCellMatrix c).det.natAbs = 1

instance (c : SmoothCell) : Decidable (IsSmoothRelativelyUnimodular c) := by
  unfold IsSmoothRelativelyUnimodular
  infer_instance

set_option maxRecDepth 20000 in
theorem smoothDistinctPatternCells_relative_unimodularity_certificate :
    smoothDistinctPatternCells.Forall IsSmoothRelativelyUnimodular := by
  decide

theorem smoothRelativeCellMatrix_det_isUnit {c : SmoothCell}
    (hc : IsSmoothRelativelyUnimodular c) :
    IsUnit (smoothRelativeCellMatrix c).det :=
  Int.isUnit_iff_natAbs_eq.mpr hc

/-! ## Certo/Lean interchange for all relative matrices -/

/-- The same canonical order used by
`certo/cone_coordinate_witnesses.py`: sixteen E11 cells followed by the 56
cells in smooth patterns A through G. -/
def allCertifiedRelativeCellMatrices :
    List (Matrix (Fin 4) (Fin 4) ℤ) :=
  localCells.map e11RelativeCellMatrix ++
    smoothDistinctPatternCells.map smoothRelativeCellMatrix

/-- Horizontal concatenation of the 72 relative `4 × 4` matrices. -/
def certoRelativeCompactMatrix : List (List ℤ) :=
  List.ofFn fun i : Fin 4 =>
    allCertifiedRelativeCellMatrices.flatMap fun A => List.ofFn fun j : Fin 4 => A i j

/-- Canonical nonnegative residue used for signed entries in the interchange
fingerprint. -/
def certoSignedEntryResidue (entry : ℤ) : Nat :=
  (entry % (certoInterchangePrime : ℤ)).toNat

def certoRelativeCompactMatrixFingerprint : Nat :=
  let initial := certoInterchangeStep (certoInterchangeStep 0 4) 288
  certoRelativeCompactMatrix.flatten.foldl
    (fun acc entry => certoInterchangeStep acc (certoSignedEntryResidue entry)) initial

set_option maxRecDepth 30000 in
theorem certoRelativeCompactMatrix_shape :
    allCertifiedRelativeCellMatrices.length = 72 ∧
      certoRelativeCompactMatrix.length = 4 ∧
      certoRelativeCompactMatrix.Forall (fun row => row.length = 288) := by
  decide

set_option maxRecDepth 100000 in
/-- Fingerprint independently recorded in
`certo/out/cone_coordinate_witnesses.json`. -/
theorem certoRelativeCompactMatrixFingerprint_eq :
    certoRelativeCompactMatrixFingerprint = 1851297523389745596 := by
  decide

end E11Paper1

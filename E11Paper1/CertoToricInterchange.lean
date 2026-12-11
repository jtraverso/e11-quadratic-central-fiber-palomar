module

public import E11Paper1.LocalTriangulation

@[expose] public section

namespace E11Paper1

/-!
# Lean/Certo interchange certificate for the E11 ray matrix

The fingerprint algorithm is the dependency-free Horner scheme used by Certo
0.9.2 and later.  Certo computes it from its canonical JSON matrix; Lean
computes it independently from `heightOneRays` and `scaledCoord`.
-/

def certoInterchangePrime : Nat := 2305843009213693951

def certoInterchangeBase : Nat := 1000003

def certoInterchangeStep (acc entry : Nat) : Nat :=
  (acc * certoInterchangeBase + entry % certoInterchangePrime) %
    certoInterchangePrime

/-- The literal `4 × 11` ray matrix, with coordinates as rows and the canonical
`heightOneRays` order as columns. -/
def e11CertoRayMatrix : List (List ℤ) :=
  List.ofFn fun i : Fin 4 => heightOneRays.map fun r => scaledCoord r i

/-- Certo's interchange fingerprint, computed from Lean's own ray data.
All entries of this particular matrix are nonnegative, so `Int.toNat` is the
canonical integer residue used by the interchange recipe. -/
def e11CertoRayMatrixFingerprint : Nat :=
  let initial := certoInterchangeStep (certoInterchangeStep 0 4) heightOneRays.length
  e11CertoRayMatrix.flatten.foldl
    (fun acc entry => certoInterchangeStep acc entry.toNat) initial

theorem e11CertoRayMatrix_shape :
    e11CertoRayMatrix.length = 4 ∧
      e11CertoRayMatrix.Forall (fun row => row.length = 11) := by
  decide

set_option maxRecDepth 10000 in
/-- The value recorded in `certo/out/e11_toric_ray_matrix.json`.  Agreement
closes the manual transcription point between the Lean and Certo copies of the
eleven E11 height-one rays. -/
theorem e11CertoRayMatrixFingerprint_eq :
    e11CertoRayMatrixFingerprint = 2029051356389081035 := by
  decide

end E11Paper1

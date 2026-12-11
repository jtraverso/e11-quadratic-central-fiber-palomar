module

public import E11Paper1.LocalIncidence

@[expose] public section

namespace E11Paper1

/-!
# Cone structure of the local E11 complex

Every tetrahedron contains the barycentric ray `b`.  Removing that ray gives
one of the sixteen boundary triangles.  The boundary complex has f-vector
`(10, 24, 16)`, every boundary edge has multiplicity two, and each coordinate
facet contains four triangles.  These are the finite combinatorial data behind
the statement that the sixteen-cell E11 complex is a cone over the subdivided
boundary of the original tetrahedron.
-/

def boundaryVertices : Finset Ray :=
  heightOneRays.toFinset.erase .b

def boundaryEdges : Finset (Finset Ray) :=
  boundaryFaces.biUnion fun f => f.powersetCard 2

/-- The face of a local cell opposite the barycentric ray. -/
def oppositeBFace (c : Cell) : Finset Ray :=
  (cellVertices c).erase .b

def boundaryFaceList : List (Finset Ray) :=
  localCells.map oppositeBFace

def boundaryEdgeMultiplicity (e : Finset Ray) : ℕ :=
  boundaryFaceList.countP fun f => e ⊆ f

def oppositeBFaces : Finset (Finset Ray) :=
  (localCells.map oppositeBFace).toFinset

def boundaryFacesInCoordinate (i : Fin 4) : Finset (Finset Ray) :=
  boundaryFaces.filter fun f => ∀ r ∈ f, scaledCoord r i = 0

/-- The four vertices of the scaled ambient simplex. -/
def ambientSimplexCell : Cell := ![.v0, .v1, .v2, .v3]

/-- Sum of absolute scaled determinants of all local tetrahedra. -/
def totalScaledCellVolume : ℕ :=
  localCells.foldl (fun total c => total + (scaledCellMatrix c).det.natAbs) 0

set_option maxRecDepth 10000

theorem barycentre_in_every_cell :
    ∀ c ∈ localCells, .b ∈ cellVertices c := by
  decide

theorem oppositeBFace_card :
    ∀ c ∈ localCells, (oppositeBFace c).card = 3 := by
  decide

/-- Removing the barycentre from the sixteen tetrahedra gives exactly the
sixteen incidence-one boundary triangles. -/
theorem oppositeBFaces_eq_boundaryFaces :
    oppositeBFaces = boundaryFaces := by
  decide

/-- Each local tetrahedron is exactly the cone from `b` over its opposite
boundary triangle. -/
theorem every_cell_is_barycentric_cone :
    ∀ c ∈ localCells,
      cellVertices c = insert .b (oppositeBFace c) := by
  decide

theorem barycentre_not_in_boundaryVertices : .b ∉ boundaryVertices := by
  decide

theorem boundaryVertices_card : boundaryVertices.card = 10 := by
  decide

theorem boundaryEdges_card : boundaryEdges.card = 24 := by
  decide

/-- The boundary is closed: every boundary edge belongs to exactly two
boundary triangles. -/
theorem boundaryEdgeMultiplicity_two :
    ∀ e ∈ boundaryEdges, boundaryEdgeMultiplicity e = 2 := by
  decide

/-- Each of the four coordinate facets is subdivided into four triangles. -/
theorem four_boundary_faces_per_coordinate :
    ∀ i : Fin 4, (boundaryFacesInCoordinate i).card = 4 := by
  decide

theorem boundary_complex_euler : 10 - 24 + 16 = (2 : ℤ) := by
  norm_num

theorem boundary_edge_face_incidence : 3 * 16 = 2 * 24 := by
  norm_num

theorem ambientSimplex_scaled_determinant :
    (scaledCellMatrix ambientSimplexCell).det.natAbs = 256 := by
  decide

theorem localCells_total_scaled_volume : totalScaledCellVolume = 256 := by
  decide

/-- The sixteen lower tetrahedra account for the full determinant volume of
the ambient simplex. -/
theorem local_volume_partition :
    totalScaledCellVolume = (scaledCellMatrix ambientSimplexCell).det.natAbs := by
  rw [localCells_total_scaled_volume, ambientSimplex_scaled_determinant]

end E11Paper1

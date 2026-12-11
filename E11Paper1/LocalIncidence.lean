module

public import E11Paper1.LocalTriangulation

@[expose] public section

namespace E11Paper1

/-!
# Incidence certificate for the local E11 triangulation

This module forgets orientations and checks the complete finite simplicial
complex carried by the sixteen lower facets.  In particular, it separates the
sixteen boundary triangles from the twenty-four interior triangles and checks
that every triangle has multiplicity one or two.
-/

/-- The unordered vertex set of an oriented tetrahedral cell. -/
def cellVertices (c : Cell) : Finset Ray :=
  Finset.univ.image c

/-- The sixteen tetrahedra, now regarded as unordered vertex sets. -/
def localCellSets : Finset (Finset Ray) :=
  (localCells.map cellVertices).toFinset

/-- All edges occurring in the local complex. -/
def localEdges : Finset (Finset Ray) :=
  localCellSets.biUnion fun c => c.powersetCard 2

/-- All triangular faces occurring in the local complex. -/
def localFaces : Finset (Finset Ray) :=
  localCellSets.biUnion fun c => c.powersetCard 3

/-- Number of tetrahedra incident to a triangular face. -/
def faceMultiplicity (f : Finset Ray) : ℕ :=
  localCells.countP fun c => f ⊆ cellVertices c

def boundaryFaces : Finset (Finset Ray) :=
  localFaces.filter fun f => faceMultiplicity f = 1

def interiorFaces : Finset (Finset Ray) :=
  localFaces.filter fun f => faceMultiplicity f = 2

/-- A face is on the boundary of the original simplex when one coordinate
vanishes on all its rays. -/
def LiesOnSimplexBoundary (f : Finset Ray) : Prop :=
  ∃ i : Fin 4, ∀ r ∈ f, scaledCoord r i = 0

instance (f : Finset Ray) : Decidable (LiesOnSimplexBoundary f) := by
  unfold LiesOnSimplexBoundary
  infer_instance

set_option maxRecDepth 10000

theorem every_cell_has_four_vertices :
    ∀ c ∈ localCells, (cellVertices c).card = 4 := by
  decide

theorem localCellSets_card : localCellSets.card = 16 := by
  decide

theorem localEdges_card : localEdges.card = 34 := by
  decide

theorem localFaces_card : localFaces.card = 40 := by
  decide

theorem boundaryFaces_card : boundaryFaces.card = 16 := by
  decide

theorem interiorFaces_card : interiorFaces.card = 24 := by
  decide

/-- Every triangle is incident to one or two tetrahedra, with no gaps or
branching inside the finite complex. -/
theorem faceMultiplicity_one_or_two :
    ∀ f ∈ localFaces, faceMultiplicity f = 1 ∨ faceMultiplicity f = 2 := by
  decide

/-- The incidence-one triangles are exactly the triangles lying on a
coordinate facet of the original simplex. -/
theorem boundaryFaces_geometric_characterization :
    ∀ f ∈ localFaces, faceMultiplicity f = 1 ↔ LiesOnSimplexBoundary f := by
  decide

/-- Euler characteristic of the local three-ball. -/
theorem local_complex_euler : 11 - 34 + 40 - 16 = (1 : ℤ) := by
  norm_num

/-- Double-counting of tetrahedron/triangle incidences. -/
theorem local_face_incidence_count : 4 * 16 = 16 + 2 * 24 := by
  norm_num

end E11Paper1

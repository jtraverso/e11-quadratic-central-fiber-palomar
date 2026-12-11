module

public import E11Paper1.HodgeSimplicialComplex

@[expose] public section

namespace E11Paper1

/-!
# The sparse anticanonical section

This file formalizes the manuscript section
`C_sp = sum_{i=0}^5 chi^(u_i)`.  It certifies its coefficients, support, and
Newton polytope.  Delta-regularity is deliberately not asserted here.
-/

/-- The six exponent vectors occurring in the sparse section. -/
def e11SparseAnticanonicalSupport : Finset GlobalLatticePoint :=
  Finset.univ.image deltaVertexCoord

/-- Laurent polynomials on the four-dimensional torus, represented as the
group algebra of the character lattice. -/
abbrev E11AnticanonicalLaurentPolynomial :=
  AddMonoidAlgebra ℂ GlobalLatticePoint

/-- The explicit sparse section with coefficient one at every vertex of
`Delta` and coefficient zero elsewhere. -/
noncomputable def e11SparseAnticanonicalSection :
    E11AnticanonicalLaurentPolynomial :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset e11SparseAnticanonicalSupport
    (fun m => if m ∈ e11SparseAnticanonicalSupport then 1 else 0) (by
      intro m hm
      by_contra hnot
      simp [hnot] at hm)

theorem e11SparseAnticanonicalSupport_card :
    e11SparseAnticanonicalSupport.card = 6 := by
  rw [e11SparseAnticanonicalSupport,
    Finset.card_image_of_injective _ deltaVertexCoord_injective]
  decide

theorem e11SparseAnticanonicalSection_coeff
    (m : GlobalLatticePoint) :
    e11SparseAnticanonicalSection.coeff m =
      if m ∈ e11SparseAnticanonicalSupport then 1 else 0 := by
  rfl

theorem e11SparseAnticanonicalSection_support :
    e11SparseAnticanonicalSection.coeff.support =
      e11SparseAnticanonicalSupport := by
  ext m
  simp [e11SparseAnticanonicalSection_coeff]

theorem e11SparseAnticanonicalSection_vertex_coeff
    (v : DeltaVertex) :
    e11SparseAnticanonicalSection.coeff (deltaVertexCoord v) = 1 := by
  rw [e11SparseAnticanonicalSection_coeff]
  simp [e11SparseAnticanonicalSupport]

theorem e11SparseAnticanonicalSection_ne_zero :
    e11SparseAnticanonicalSection ≠ 0 := by
  intro hzero
  have hcoeff := congrArg
    (fun p : E11AnticanonicalLaurentPolynomial =>
      p.coeff (deltaVertexCoord (0 : DeltaVertex))) hzero
  change e11SparseAnticanonicalSection.coeff
      (deltaVertexCoord (0 : DeltaVertex)) =
    (0 : E11AnticanonicalLaurentPolynomial).coeff
      (deltaVertexCoord (0 : DeltaVertex)) at hcoeff
  rw [e11SparseAnticanonicalSection_vertex_coeff] at hcoeff
  simp at hcoeff

/-- Real exponent support used to define the Newton polytope. -/
def e11SparseNewtonRealSupport : Set GlobalRealPoint :=
  latticePointToReal ''
    (e11SparseAnticanonicalSupport : Set GlobalLatticePoint)

/-- Real Newton support of an arbitrary E11 Laurent polynomial. -/
def e11LaurentNewtonRealSupport
    (p : E11AnticanonicalLaurentPolynomial) : Set GlobalRealPoint :=
  latticePointToReal '' (p.coeff.support : Set GlobalLatticePoint)

/-- The generic Newton support specializes to the previously certified support
for the explicit sparse anticanonical section. -/
theorem e11LaurentNewtonRealSupport_sparseSection :
    e11LaurentNewtonRealSupport e11SparseAnticanonicalSection =
      e11SparseNewtonRealSupport := by
  rw [e11LaurentNewtonRealSupport, e11SparseNewtonRealSupport,
    e11SparseAnticanonicalSection_support]

theorem e11SparseNewtonRealSupport_eq_deltaRealVertexSet :
    e11SparseNewtonRealSupport = deltaRealVertexSet := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    change m ∈ e11SparseAnticanonicalSupport at hm
    rcases Finset.mem_image.mp hm with ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨deltaVertexCoord v,
      Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, rfl⟩

/-- The Newton polytope of the sparse section is exactly the certified
anticanonical polytope `Delta`. -/
theorem e11SparseNewtonPolytope_eq_anticanonicalDelta :
    convexHull ℝ e11SparseNewtonRealSupport =
      {x : GlobalRealPoint | InAnticanonicalDeltaReal x} := by
  rw [e11SparseNewtonRealSupport_eq_deltaRealVertexSet,
    ← anticanonicalDeltaRealRegion_eq_convexHull_deltaRealVertexSet]

/-- The integral circuit coefficients recorded in the manuscript, transported
from manuscript order `[u0,u1,u2,u3,u4,u5]` to the internal `DeltaVertex`
order `[u0,u5,u3,u1,u2,u4]`. -/
def e11SparseCircuitCoefficient : DeltaVertex → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => 0
  | 4 => -1
  | 5 => -1

theorem e11SparseCircuitCoefficient_sum_zero :
    ∑ v : DeltaVertex, e11SparseCircuitCoefficient v = 0 := by
  decide

/-- The manuscript circuit is an actual integral affine dependence among the
six exponent vectors. -/
theorem e11SparseCircuit_relation :
    ∑ v : DeltaVertex,
      e11SparseCircuitCoefficient v • deltaVertexCoord v = 0 := by
  decide

theorem e11SparseCircuit_relation_real :
    ∑ v : DeltaVertex, (e11SparseCircuitCoefficient v : ℝ) •
        latticePointToReal (deltaVertexCoord v) = 0 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, latticePointToReal,
    Pi.zero_apply, smul_eq_mul]
  have hi := congrFun e11SparseCircuit_relation i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hi
  exact_mod_cast hi

/-- The full six-point support is affinely dependent, witnessed by the
nonzero manuscript circuit. -/
theorem e11SparseFullSupport_not_affineIndependent :
    ¬ AffineIndependent ℝ
      (fun v : DeltaVertex =>
        latticePointToReal (deltaVertexCoord v)) := by
  intro hIndependent
  rw [affineIndependent_iff] at hIndependent
  have hzero := hIndependent Finset.univ
    (fun v => (e11SparseCircuitCoefficient v : ℝ))
    (by exact_mod_cast e11SparseCircuitCoefficient_sum_zero)
    (by simpa using e11SparseCircuit_relation_real)
    (0 : DeltaVertex) (Finset.mem_univ _)
  norm_num [e11SparseCircuitCoefficient] at hzero

/-- Exactly the second vertex has zero coefficient in the full-support
circuit, the feature used by the manuscript's torus-singularity exclusion. -/
theorem e11SparseCircuitCoefficient_eq_zero_iff (v : DeltaVertex) :
    e11SparseCircuitCoefficient v = 0 ↔ v = 3 := by
  fin_cases v <;> decide

/-- Numbers of sparse-section exponents on the seven facets of `Delta`.  The
facet indexed by `3` is the unique five-vertex facet. -/
theorem e11SparseDeltaFacetSupport_card_profile :
    List.ofFn (fun v : GlobalVertex =>
      (deltaFacetIncidentVertices v).card) = [4, 4, 4, 5, 4, 4, 4] := by
  decide

/-- A simplex in the recorded triangulation that equals each tetrahedral
facet away from the unique exceptional facet. -/
def e11SparseDeltaFacetSimplexWitness :
    GlobalVertex → DeltaTriangulationConeIndex
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | 6 => 8

theorem e11SparseDeltaFacetWitness_vertices_exact
    (v : GlobalVertex) (hv : v ≠ 3) :
    deltaTriangulationConeVertices
        (e11SparseDeltaFacetSimplexWitness v) =
      deltaFacetIncidentVertices v := by
  fin_cases v <;> simp_all [e11SparseDeltaFacetSimplexWitness] <;> decide

theorem e11SparseDeltaFacetWitness_realVertices_exact
    (v : GlobalVertex) (hv : v ≠ 3) :
    deltaBoundarySimplexVertexFinset
        (e11SparseDeltaFacetSimplexWitness v) =
      deltaRealFacetVertexFinset v := by
  rw [deltaBoundarySimplexVertexFinset,
    deltaRealFacetVertexFinset_eq_incidentImage,
    e11SparseDeltaFacetWitness_vertices_exact v hv]

/-- Every facet support except the unique five-vertex circuit facet is
affinely independent. -/
theorem e11SparseDeltaFacetSupport_affineIndependent
    (v : GlobalVertex) (hv : v ≠ 3) :
    AffineIndependent ℝ
      ((↑) : deltaRealFacetVertexFinset v → GlobalRealPoint) := by
  rw [← e11SparseDeltaFacetWitness_realVertices_exact v hv]
  exact deltaBoundarySimplexVertexFinset_affineIndependent
    (e11SparseDeltaFacetSimplexWitness v)

/-- The exceptional facet consists of all sparse exponents except the unique
zero-coefficient circuit vertex. -/
theorem e11SparseExceptionalFacet_vertices_exact :
    deltaFacetIncidentVertices (3 : GlobalVertex) =
      Finset.univ.erase (3 : DeltaVertex) := by
  decide

/-- The signed circuit product on the exceptional five-vertex facet.  Negative
exponents are interpreted in `ℚ`; all factors on this facet are nonzero. -/
def e11SparseExceptionalCircuitProduct : ℚ :=
  (e11SparseCircuitCoefficient (0 : DeltaVertex) : ℚ) ^
      e11SparseCircuitCoefficient (0 : DeltaVertex) *
  (e11SparseCircuitCoefficient (1 : DeltaVertex) : ℚ) ^
      e11SparseCircuitCoefficient (1 : DeltaVertex) *
  (e11SparseCircuitCoefficient (2 : DeltaVertex) : ℚ) ^
      e11SparseCircuitCoefficient (2 : DeltaVertex) *
  (e11SparseCircuitCoefficient (4 : DeltaVertex) : ℚ) ^
      e11SparseCircuitCoefficient (4 : DeltaVertex) *
  (e11SparseCircuitCoefficient (5 : DeltaVertex) : ℚ) ^
      e11SparseCircuitCoefficient (5 : DeltaVertex)

/-- The numerical obstruction appearing in the manuscript's exceptional-face
calculation is exactly `-4`, hence in particular is not the singular value
`1`. -/
theorem e11SparseExceptionalCircuitProduct_eq_neg_four :
    e11SparseExceptionalCircuitProduct = -4 := by
  norm_num [e11SparseExceptionalCircuitProduct,
    e11SparseCircuitCoefficient]

theorem e11SparseExceptionalCircuitProduct_ne_one :
    e11SparseExceptionalCircuitProduct ≠ 1 := by
  rw [e11SparseExceptionalCircuitProduct_eq_neg_four]
  norm_num

/-- Kernel-checked finite data about the manuscript's explicit sparse
anticanonical section. -/
structure E11SparseAnticanonicalEvidence : Prop where
  supportCard : e11SparseAnticanonicalSupport.card = 6
  supportExact :
    e11SparseAnticanonicalSection.coeff.support = e11SparseAnticanonicalSupport
  vertexCoefficientsOne : ∀ v : DeltaVertex,
    e11SparseAnticanonicalSection.coeff (deltaVertexCoord v) = 1
  sectionNonzero : e11SparseAnticanonicalSection ≠ 0
  newtonPolytopeIsDelta :
    convexHull ℝ e11SparseNewtonRealSupport =
      {x : GlobalRealPoint | InAnticanonicalDeltaReal x}
  circuitCoefficientSumZero :
    ∑ v : DeltaVertex, e11SparseCircuitCoefficient v = 0
  circuitRelation :
    ∑ v : DeltaVertex,
      e11SparseCircuitCoefficient v • deltaVertexCoord v = 0
  circuitRelationReal :
    ∑ v : DeltaVertex, (e11SparseCircuitCoefficient v : ℝ) •
        latticePointToReal (deltaVertexCoord v) = 0
  fullSupportAffineDependent :
    ¬ AffineIndependent ℝ
      (fun v : DeltaVertex =>
        latticePointToReal (deltaVertexCoord v))
  circuitHasUniqueZeroCoefficient : ∀ v : DeltaVertex,
    e11SparseCircuitCoefficient v = 0 ↔ v = 3
  facetSupportCardProfile :
    List.ofFn (fun v : GlobalVertex =>
      (deltaFacetIncidentVertices v).card) = [4, 4, 4, 5, 4, 4, 4]
  ordinaryFacetSupportsAffineIndependent : ∀ v : GlobalVertex, v ≠ 3 →
    AffineIndependent ℝ
      ((↑) : deltaRealFacetVertexFinset v → GlobalRealPoint)
  exceptionalFacetVerticesExact :
    deltaFacetIncidentVertices (3 : GlobalVertex) =
      Finset.univ.erase (3 : DeltaVertex)

theorem e11SparseAnticanonicalEvidence :
    E11SparseAnticanonicalEvidence :=
  { supportCard := e11SparseAnticanonicalSupport_card
    supportExact := e11SparseAnticanonicalSection_support
    vertexCoefficientsOne := e11SparseAnticanonicalSection_vertex_coeff
    sectionNonzero := e11SparseAnticanonicalSection_ne_zero
    newtonPolytopeIsDelta :=
      e11SparseNewtonPolytope_eq_anticanonicalDelta
    circuitCoefficientSumZero := e11SparseCircuitCoefficient_sum_zero
    circuitRelation := e11SparseCircuit_relation
    circuitRelationReal := e11SparseCircuit_relation_real
    fullSupportAffineDependent :=
      e11SparseFullSupport_not_affineIndependent
    circuitHasUniqueZeroCoefficient :=
      e11SparseCircuitCoefficient_eq_zero_iff
    facetSupportCardProfile := e11SparseDeltaFacetSupport_card_profile
    ordinaryFacetSupportsAffineIndependent :=
      e11SparseDeltaFacetSupport_affineIndependent
    exceptionalFacetVerticesExact :=
      e11SparseExceptionalFacet_vertices_exact }

end E11Paper1

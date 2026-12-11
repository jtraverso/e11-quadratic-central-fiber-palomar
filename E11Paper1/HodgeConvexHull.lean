module

public import E11Paper1.HodgeLatticeData

@[expose] public section

namespace E11Paper1

set_option maxHeartbeats 1000000

/-!
# Radial simplex coordinates for the real polar polytope

The eleven cones below are the exact global triangulation.  Their rational
coordinate functions reconstruct every vector and their sums are the
negative pairing with the supporting vertex of `Delta`.  Thus, on a sector
where the four coordinates are nonnegative, membership in `P` makes them
barycentric coordinates with total mass at most one; the missing mass is
carried by the certified convex-hull point `0`.
-/

abbrev GlobalTriangulationConeIndex := Fin 11

def globalTriangulationCone : GlobalTriangulationConeIndex → GlobalCone
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  | 2 => fun | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 6
  | 3 => fun | 0 => 2 | 1 => 4 | 2 => 5 | 3 => 6
  | 4 => fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
  | 5 => fun | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 6
  | 6 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  | 7 => fun | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5
  | 8 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6
  | 9 => fun | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6
  | 10 => fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6

theorem globalTriangulationCone_list_exact :
    List.ofFn globalTriangulationCone = globalMaximalCones := by
  decide

/-- The actual facet of `P` containing each tetrahedron of the boundary
triangulation. -/
def globalTriangulationConeFacet :
    GlobalTriangulationConeIndex → DeltaVertex
  | 0 => 0
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 4
  | 5 => 4
  | 6 => 2
  | 7 => 2
  | 8 => 5
  | 9 => 5
  | 10 => 1

noncomputable def globalTriangulationConeWeight
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) : Fin 4 → ℝ :=
  match k with
  | 0 => fun
      | 0 => x 0 - x 1 - x 2 + x 3 / 2
      | 1 => x 1 - x 3 / 2
      | 2 => x 2 - x 3 / 2
      | 3 => x 3 / 2
  | 1 => fun
      | 0 => x 0 - x 1 - x 2 + x 3
      | 1 => x 1 - x 3
      | 2 => x 2 - x 3
      | 3 => -x 3
  | 2 => fun
      | 0 => x 0 - x 2
      | 1 => x 2 - x 3
      | 2 => x 0 - x 1 - x 2
      | 3 => -x 0 + x 1 + x 2 - x 3
  | 3 => fun
      | 0 => x 0 - x 3
      | 1 => x 0 - x 1 - x 2
      | 2 => -x 0 + x 2
      | 3 => x 1 - x 3
  | 4 => fun
      | 0 => x 0 - x 1
      | 1 => x 1 - x 2
      | 2 => -x 2 + x 3
      | 3 => -2 * x 2 + x 3
  | 5 => fun
      | 0 => x 0 - x 2
      | 1 => -x 2 + x 3
      | 2 => x 0 - x 1 - 2 * x 2 + x 3
      | 3 => -x 0 + x 1
  | 6 => fun
      | 0 => x 0 - x 2
      | 1 => -x 1 + x 2
      | 2 => -x 1 + x 3
      | 3 => -2 * x 1 + x 3
  | 7 => fun
      | 0 => x 0 - x 1
      | 1 => -x 1 + x 3
      | 2 => x 0 - 2 * x 1 - x 2 + x 3
      | 3 => -x 0 + x 2
  | 8 => fun
      | 0 => x 0 - x 2
      | 1 => -x 0 + x 1 + 2 * x 2 - x 3
      | 2 => -x 0 + x 1 + x 2
      | 3 => -2 * x 0 + 2 * x 1 + 2 * x 2 - x 3
  | 9 => fun
      | 0 => x 1 + x 2 - x 3
      | 1 => -x 0 + x 1 + x 2
      | 2 => -x 0 + x 2
      | 3 => -x 0 + 2 * x 1 + x 2 - x 3
  | 10 => fun
      | 0 => -x 0 + x 3
      | 1 => -x 1 - x 2 + x 3
      | 2 => -x 0 + x 2
      | 3 => -x 0 + x 1

def InGlobalTriangulationConeSector
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) : Prop :=
  ∀ j : Fin 4, 0 ≤ globalTriangulationConeWeight k x j

set_option linter.unusedSimpArgs false in
/-- The eleven cones cover the full ambient real vector space.  The proof is
an exact linear decision tree: each leaf supplies one cone and `linarith`
checks all four nonnegative radial coordinates. -/
theorem globalTriangulationConeSector_cover (x : GlobalRealPoint) :
    ∃ k, InGlobalTriangulationConeSector k x := by
  by_cases h8 : 0 ≤ x 0 - x 2
  · by_cases h13 : 0 ≤ x 0 - x 1
    · by_cases h14 : 0 ≤ x 1 - x 2
      · by_cases h6 : 0 ≤ x 2 - x 3
        · by_cases h4 : 0 ≤ x 0 - x 1 - x 2 + x 3
          · by_cases h3 : 0 ≤ x 3 / 2
            · by_cases h0 : 0 ≤ x 0 - x 1 - x 2 + x 3 / 2
              · refine ⟨0, ?_⟩
                intro j
                fin_cases j <;>
                  simp [InGlobalTriangulationConeSector,
                    globalTriangulationConeWeight] <;> linarith
              · have h0neg : x 0 - x 1 - x 2 + x 3 / 2 < 0 :=
                  lt_of_not_ge h0
                refine ⟨8, ?_⟩
                intro j
                fin_cases j <;>
                  simp [InGlobalTriangulationConeSector,
                    globalTriangulationConeWeight] <;> linarith
            · have h3neg : x 3 / 2 < 0 := lt_of_not_ge h3
              refine ⟨1, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
          · have h4neg : x 0 - x 1 - x 2 + x 3 < 0 := lt_of_not_ge h4
            by_cases h9 : 0 ≤ x 0 - x 1 - x 2
            · refine ⟨2, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
            · have h9neg : x 0 - x 1 - x 2 < 0 := lt_of_not_ge h9
              refine ⟨8, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
        · have h6neg : x 2 - x 3 < 0 := lt_of_not_ge h6
          by_cases h2 : 0 ≤ x 2 - x 3 / 2
          · by_cases h0 : 0 ≤ x 0 - x 1 - x 2 + x 3 / 2
            · refine ⟨0, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
            · have h0neg : x 0 - x 1 - x 2 + x 3 / 2 < 0 :=
                lt_of_not_ge h0
              refine ⟨8, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
          · have h2neg : x 2 - x 3 / 2 < 0 := lt_of_not_ge h2
            refine ⟨4, ?_⟩
            intro j
            fin_cases j <;>
              simp [InGlobalTriangulationConeSector,
                globalTriangulationConeWeight] <;> linarith
      · have h14neg : x 1 - x 2 < 0 := lt_of_not_ge h14
        by_cases h5 : 0 ≤ x 1 - x 3
        · by_cases h4 : 0 ≤ x 0 - x 1 - x 2 + x 3
          · by_cases h3 : 0 ≤ x 3 / 2
            · by_cases h0 : 0 ≤ x 0 - x 1 - x 2 + x 3 / 2
              · refine ⟨0, ?_⟩
                intro j
                fin_cases j <;>
                  simp [InGlobalTriangulationConeSector,
                    globalTriangulationConeWeight] <;> linarith
              · have h0neg : x 0 - x 1 - x 2 + x 3 / 2 < 0 :=
                  lt_of_not_ge h0
                refine ⟨8, ?_⟩
                intro j
                fin_cases j <;>
                  simp [InGlobalTriangulationConeSector,
                    globalTriangulationConeWeight] <;> linarith
            · have h3neg : x 3 / 2 < 0 := lt_of_not_ge h3
              refine ⟨1, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
          · have h4neg : x 0 - x 1 - x 2 + x 3 < 0 := lt_of_not_ge h4
            by_cases h9 : 0 ≤ x 0 - x 1 - x 2
            · refine ⟨2, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
            · have h9neg : x 0 - x 1 - x 2 < 0 := lt_of_not_ge h9
              refine ⟨8, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
        · have h5neg : x 1 - x 3 < 0 := lt_of_not_ge h5
          by_cases h1 : 0 ≤ x 1 - x 3 / 2
          · by_cases h0 : 0 ≤ x 0 - x 1 - x 2 + x 3 / 2
            · refine ⟨0, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
            · have h0neg : x 0 - x 1 - x 2 + x 3 / 2 < 0 :=
                lt_of_not_ge h0
              refine ⟨8, ?_⟩
              intro j
              fin_cases j <;>
                simp [InGlobalTriangulationConeSector,
                  globalTriangulationConeWeight] <;> linarith
          · have h1neg : x 1 - x 3 / 2 < 0 := lt_of_not_ge h1
            refine ⟨6, ?_⟩
            intro j
            fin_cases j <;>
              simp [InGlobalTriangulationConeSector,
                globalTriangulationConeWeight] <;> linarith
    · have h13neg : x 0 - x 1 < 0 := lt_of_not_ge h13
      by_cases h17 : 0 ≤ x 0 - x 1 - 2 * x 2 + x 3
      · by_cases h6 : 0 ≤ x 2 - x 3
        · refine ⟨2, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h6neg : x 2 - x 3 < 0 := lt_of_not_ge h6
          refine ⟨5, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
      · have h17neg : x 0 - x 1 - 2 * x 2 + x 3 < 0 := lt_of_not_ge h17
        by_cases h9 : 0 ≤ x 0 - x 1 - x 2
        · refine ⟨2, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h9neg : x 0 - x 1 - x 2 < 0 := lt_of_not_ge h9
          refine ⟨8, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
  · have h8neg : x 0 - x 2 < 0 := lt_of_not_ge h8
    by_cases h26 : 0 ≤ x 1 + x 2 - x 3
    · by_cases h22 : 0 ≤ x 0 - 2 * x 1 - x 2 + x 3
      · by_cases h5 : 0 ≤ x 1 - x 3
        · refine ⟨3, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h5neg : x 1 - x 3 < 0 := lt_of_not_ge h5
          refine ⟨7, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
      · have h22neg : x 0 - 2 * x 1 - x 2 + x 3 < 0 := lt_of_not_ge h22
        by_cases h9 : 0 ≤ x 0 - x 1 - x 2
        · refine ⟨3, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h9neg : x 0 - x 1 - x 2 < 0 := lt_of_not_ge h9
          refine ⟨9, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
    · have h26neg : x 1 + x 2 - x 3 < 0 := lt_of_not_ge h26
      by_cases h13 : 0 ≤ x 0 - x 1
      · by_cases h5 : 0 ≤ x 1 - x 3
        · refine ⟨3, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h5neg : x 1 - x 3 < 0 := lt_of_not_ge h5
          refine ⟨7, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
      · have h13neg : x 0 - x 1 < 0 := lt_of_not_ge h13
        by_cases h11 : 0 ≤ x 0 - x 3
        · refine ⟨3, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith
        · have h11neg : x 0 - x 3 < 0 := lt_of_not_ge h11
          refine ⟨10, ?_⟩
          intro j
          fin_cases j <;>
            simp [InGlobalTriangulationConeSector,
              globalTriangulationConeWeight] <;> linarith

theorem globalTriangulationConeWeight_reconstructs
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ j, globalTriangulationConeWeight k x j •
      latticePointToReal (globalRayCoord (globalTriangulationCone k j))) = x := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, globalTriangulationConeWeight,
      globalTriangulationCone, latticePointToReal, globalRayCoord] <;>
    ring_nf <;> rfl

theorem globalTriangulationConeWeight_sum_eq_neg_facetPairing
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ j, globalTriangulationConeWeight k x j) =
      -globalRealDeltaVertexPairing x (globalTriangulationConeFacet k) := by
  fin_cases k <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, globalTriangulationConeWeight,
      globalTriangulationConeFacet, globalRealDeltaVertexPairing] <;>
    ring

theorem globalTriangulationConeWeight_sum_le_one
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hx : InPolarPReal x) :
    (∑ j, globalTriangulationConeWeight k x j) ≤ 1 := by
  rw [globalTriangulationConeWeight_sum_eq_neg_facetPairing]
  have hfacet :=
    (inPolarPReal_iff_vertexFormulas x).mp hx
      (globalTriangulationConeFacet k)
  linarith

/-- Five points used for the convex combination attached to a radial sector:
the sector's four ray generators followed by the origin. -/
def polarSectorHullPoint
    (k : GlobalTriangulationConeIndex) : Fin 5 → GlobalRealPoint
  | 0 => latticePointToReal (globalRayCoord (globalTriangulationCone k 0))
  | 1 => latticePointToReal (globalRayCoord (globalTriangulationCone k 1))
  | 2 => latticePointToReal (globalRayCoord (globalTriangulationCone k 2))
  | 3 => latticePointToReal (globalRayCoord (globalTriangulationCone k 3))
  | 4 => 0

/-- The four radial coordinates, completed to total mass one by the weight
of the origin. -/
noncomputable def polarSectorHullWeight
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) : Fin 5 → ℝ
  | 0 => globalTriangulationConeWeight k x 0
  | 1 => globalTriangulationConeWeight k x 1
  | 2 => globalTriangulationConeWeight k x 2
  | 3 => globalTriangulationConeWeight k x 3
  | 4 => 1 - ∑ j, globalTriangulationConeWeight k x j

theorem polarSectorHullWeight_nonnegative
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hsector : InGlobalTriangulationConeSector k x)
    (hsum : (∑ j, globalTriangulationConeWeight k x j) ≤ 1) :
    ∀ i, 0 ≤ polarSectorHullWeight k x i := by
  intro i
  fin_cases i
  · exact hsector 0
  · exact hsector 1
  · exact hsector 2
  · exact hsector 3
  · simp [polarSectorHullWeight]
    linarith

theorem polarSectorHullWeight_sum
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    ∑ i, polarSectorHullWeight k x i = 1 := by
  simp [Fin.sum_univ_succ, polarSectorHullWeight]
  ring

theorem polarSectorHullWeight_reconstructs
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ i, polarSectorHullWeight k x i • polarSectorHullPoint k i) = x := by
  calc
    (∑ i, polarSectorHullWeight k x i • polarSectorHullPoint k i) =
        ∑ j, globalTriangulationConeWeight k x j •
          latticePointToReal (globalRayCoord (globalTriangulationCone k j)) := by
      funext coordinate
      simp [Fin.sum_univ_succ, polarSectorHullWeight, polarSectorHullPoint]
    _ = x := globalTriangulationConeWeight_reconstructs k x

theorem inPolarPReal_subset_convexHull_polarRealVertexSet :
    {x : GlobalRealPoint | InPolarPReal x} ⊆
      convexHull ℝ polarRealVertexSet := by
  intro x hx
  obtain ⟨k, hsector⟩ := globalTriangulationConeSector_cover x
  have hsum := globalTriangulationConeWeight_sum_le_one k x hx
  rw [← polarSectorHullWeight_reconstructs k x]
  apply (convex_convexHull ℝ polarRealVertexSet).sum_mem
  · intro i _
    exact polarSectorHullWeight_nonnegative k x hsector hsum i
  · simpa using polarSectorHullWeight_sum k x
  · intro i _
    fin_cases i
    · exact subset_convexHull ℝ polarRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ polarRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ polarRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ polarRealVertexSet ⟨_, rfl⟩
    · exact polarReal_origin_mem_convexHull

theorem polarRealRegion_eq_convexHull_polarRealVertexSet :
    {x : GlobalRealPoint | InPolarPReal x} =
      convexHull ℝ polarRealVertexSet :=
  Set.Subset.antisymm inPolarPReal_subset_convexHull_polarRealVertexSet
    convexHull_polarRealVertexSet_subset

/-! ## The dual radial triangulation -/

abbrev DeltaTriangulationConeIndex := Fin 9

/-- Radial tetrahedra over the seven facets of `Delta`.  The facet supported
by global ray `3` has five vertices and is split into three tetrahedra. -/
def deltaTriangulationCone : DeltaTriangulationConeIndex → DeltaVertexCone
  | 0 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  | 1 => fun | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5
  | 2 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  | 4 => fun | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5
  | 5 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5
  | 6 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
  | 7 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5
  | 8 => fun | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5

def deltaTriangulationConeFacet :
    DeltaTriangulationConeIndex → GlobalVertex
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 3 | 4 => 3 | 5 => 3
  | 6 => 4 | 7 => 5 | 8 => 6

noncomputable def deltaTriangulationConeWeight
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) : Fin 4 → ℝ :=
  match k with
  | 0 => fun
      | 0 => -x 0 - x 1 / 2 - x 2 / 2 - x 3 / 2
      | 1 => x 1 / 4
      | 2 => x 1 / 4 + x 2 / 4 + x 3 / 2
      | 3 => x 2 / 4
  | 1 => fun
      | 0 => -x 0 - x 1 / 2 - x 2 / 2 - x 3 / 2
      | 1 => x 2 / 4 + x 3 / 2
      | 2 => -x 1 / 4 + x 2 / 4
      | 3 => -x 1 / 4
  | 2 => fun
      | 0 => -x 0 - x 1 / 2 - x 2 / 2 - x 3 / 2
      | 1 => x 1 / 4 - x 2 / 4
      | 2 => x 1 / 4 + x 3 / 2
      | 3 => -x 2 / 4
  | 3 => fun
      | 0 => -x 0 - x 1 - x 2 - 3 * x 3 / 2
      | 1 => -x 1 / 4 - x 2 / 4 - x 3 / 2
      | 2 => x 1 / 4
      | 3 => x 2 / 4
  | 4 => fun
      | 0 => -x 0 - x 1 / 2 - x 2 - 3 * x 3 / 2
      | 1 => -x 2 / 4 - x 3 / 2
      | 2 => -x 1 / 4 + x 2 / 4
      | 3 => -x 1 / 4
  | 5 => fun
      | 0 => -x 0 - x 1 - x 2 / 2 - 3 * x 3 / 2
      | 1 => -x 1 / 4 - x 3 / 2
      | 2 => x 1 / 4 - x 2 / 4
      | 3 => -x 2 / 4
  | 6 => fun
      | 0 => x 0 / 2 + x 1 / 4 + x 2 / 4 + x 3 / 4
      | 1 => x 1 / 4
      | 2 => x 0 / 2 + x 1 / 2 + x 2 / 2 + 3 * x 3 / 4
      | 3 => x 2 / 4
  | 7 => fun
      | 0 => x 0 / 2 + x 1 / 4 + x 2 / 4 + x 3 / 4
      | 1 => x 1 / 4 - x 2 / 4
      | 2 => x 0 / 2 + x 1 / 2 + x 2 / 4 + 3 * x 3 / 4
      | 3 => -x 2 / 4
  | 8 => fun
      | 0 => x 0 / 2 + x 1 / 4 + x 2 / 4 + x 3 / 4
      | 1 => x 0 / 2 + x 1 / 4 + x 2 / 2 + 3 * x 3 / 4
      | 2 => -x 1 / 4 + x 2 / 4
      | 3 => -x 1 / 4

def InDeltaTriangulationConeSector
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) : Prop :=
  ∀ j : Fin 4, 0 ≤ deltaTriangulationConeWeight k x j

theorem deltaTriangulationConeWeight_reconstructs
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ j, deltaTriangulationConeWeight k x j •
      latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j))) = x := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, deltaTriangulationConeWeight,
      deltaTriangulationCone, latticePointToReal, deltaVertexCoord,
      deltaSupportCoord] <;> ring_nf <;> rfl

theorem deltaTriangulationConeWeight_sum_eq_neg_facetPairing
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ j, deltaTriangulationConeWeight k x j) =
      -globalRealRayPairing x (deltaTriangulationConeFacet k) := by
  fin_cases k <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, deltaTriangulationConeWeight,
      deltaTriangulationConeFacet, globalRealRayPairing] <;>
    ring_nf

theorem deltaTriangulationConeWeight_sum_le_one
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hx : InAnticanonicalDeltaReal x) :
    (∑ j, deltaTriangulationConeWeight k x j) ≤ 1 := by
  rw [deltaTriangulationConeWeight_sum_eq_neg_facetPairing]
  have hfacet :=
    (inAnticanonicalDeltaReal_iff_rayFormulas x).mp hx
      (deltaTriangulationConeFacet k)
  linarith

set_option linter.unusedSimpArgs false in
/-- Exact completeness of the nine-cone radial triangulation of `Delta`. -/
theorem deltaTriangulationConeSector_cover (x : GlobalRealPoint) :
    ∃ k, InDeltaTriangulationConeSector k x := by
  by_cases h0 : 0 ≤ -x 0 - x 1 / 2 - x 2 / 2 - x 3 / 2
  · by_cases h5 : 0 ≤ -x 1 / 4 + x 2 / 4
    · by_cases h4 : 0 ≤ x 2 / 4 + x 3 / 2
      · by_cases h1 : 0 ≤ x 1 / 4
        · refine ⟨0, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h1neg : x 1 / 4 < 0 := lt_of_not_ge h1
          refine ⟨1, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
      · have h4neg : x 2 / 4 + x 3 / 2 < 0 := lt_of_not_ge h4
        by_cases h1 : 0 ≤ x 1 / 4
        · by_cases h2 : 0 ≤ x 1 / 4 + x 2 / 4 + x 3 / 2
          · refine ⟨0, ?_⟩
            intro j
            fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
          · have h2neg : x 1 / 4 + x 2 / 4 + x 3 / 2 < 0 :=
              lt_of_not_ge h2
            refine ⟨3, ?_⟩
            intro j
            fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h1neg : x 1 / 4 < 0 := lt_of_not_ge h1
          refine ⟨4, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
    · have h5neg : -x 1 / 4 + x 2 / 4 < 0 := lt_of_not_ge h5
      by_cases h8 : 0 ≤ x 1 / 4 + x 3 / 2
      · by_cases h3 : 0 ≤ x 2 / 4
        · refine ⟨0, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h3neg : x 2 / 4 < 0 := lt_of_not_ge h3
          refine ⟨2, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
      · have h8neg : x 1 / 4 + x 3 / 2 < 0 := lt_of_not_ge h8
        by_cases h3 : 0 ≤ x 2 / 4
        · by_cases h2 : 0 ≤ x 1 / 4 + x 2 / 4 + x 3 / 2
          · refine ⟨0, ?_⟩
            intro j
            fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
          · have h2neg : x 1 / 4 + x 2 / 4 + x 3 / 2 < 0 :=
              lt_of_not_ge h2
            refine ⟨3, ?_⟩
            intro j
            fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h3neg : x 2 / 4 < 0 := lt_of_not_ge h3
          refine ⟨5, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
  · have h0neg : -x 0 - x 1 / 2 - x 2 / 2 - x 3 / 2 < 0 :=
      lt_of_not_ge h0
    by_cases h3 : 0 ≤ x 2 / 4
    · by_cases h1 : 0 ≤ x 1 / 4
      · by_cases h10 : 0 ≤ -x 0 - x 1 - x 2 - 3 * x 3 / 2
        · refine ⟨3, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h10neg : -x 0 - x 1 - x 2 - 3 * x 3 / 2 < 0 :=
            lt_of_not_ge h10
          refine ⟨6, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
      · have h1neg : x 1 / 4 < 0 := lt_of_not_ge h1
        by_cases h12 : 0 ≤ -x 0 - x 1 / 2 - x 2 - 3 * x 3 / 2
        · refine ⟨4, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h12neg : -x 0 - x 1 / 2 - x 2 - 3 * x 3 / 2 < 0 :=
            lt_of_not_ge h12
          refine ⟨8, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
    · have h3neg : x 2 / 4 < 0 := lt_of_not_ge h3
      by_cases h5 : 0 ≤ -x 1 / 4 + x 2 / 4
      · by_cases h12 : 0 ≤ -x 0 - x 1 / 2 - x 2 - 3 * x 3 / 2
        · refine ⟨4, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h12neg : -x 0 - x 1 / 2 - x 2 - 3 * x 3 / 2 < 0 :=
            lt_of_not_ge h12
          refine ⟨8, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
      · have h5neg : -x 1 / 4 + x 2 / 4 < 0 := lt_of_not_ge h5
        by_cases h14 : 0 ≤ -x 0 - x 1 - x 2 / 2 - 3 * x 3 / 2
        · refine ⟨5, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith
        · have h14neg : -x 0 - x 1 - x 2 / 2 - 3 * x 3 / 2 < 0 :=
            lt_of_not_ge h14
          refine ⟨7, ?_⟩
          intro j
          fin_cases j <;> simp [deltaTriangulationConeWeight] <;> linarith

def deltaSectorHullPoint
    (k : DeltaTriangulationConeIndex) : Fin 5 → GlobalRealPoint
  | 0 => latticePointToReal (deltaVertexCoord (deltaTriangulationCone k 0))
  | 1 => latticePointToReal (deltaVertexCoord (deltaTriangulationCone k 1))
  | 2 => latticePointToReal (deltaVertexCoord (deltaTriangulationCone k 2))
  | 3 => latticePointToReal (deltaVertexCoord (deltaTriangulationCone k 3))
  | 4 => 0

noncomputable def deltaSectorHullWeight
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) : Fin 5 → ℝ
  | 0 => deltaTriangulationConeWeight k x 0
  | 1 => deltaTriangulationConeWeight k x 1
  | 2 => deltaTriangulationConeWeight k x 2
  | 3 => deltaTriangulationConeWeight k x 3
  | 4 => 1 - ∑ j, deltaTriangulationConeWeight k x j

theorem deltaSectorHullWeight_nonnegative
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hsector : InDeltaTriangulationConeSector k x)
    (hsum : (∑ j, deltaTriangulationConeWeight k x j) ≤ 1) :
    ∀ i, 0 ≤ deltaSectorHullWeight k x i := by
  intro i
  fin_cases i
  · exact hsector 0
  · exact hsector 1
  · exact hsector 2
  · exact hsector 3
  · simp [deltaSectorHullWeight]
    linarith

theorem deltaSectorHullWeight_sum
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    ∑ i, deltaSectorHullWeight k x i = 1 := by
  simp [Fin.sum_univ_succ, deltaSectorHullWeight]
  ring

theorem deltaSectorHullWeight_reconstructs
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    (∑ i, deltaSectorHullWeight k x i • deltaSectorHullPoint k i) = x := by
  calc
    (∑ i, deltaSectorHullWeight k x i • deltaSectorHullPoint k i) =
        ∑ j, deltaTriangulationConeWeight k x j •
          latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j)) := by
      funext coordinate
      simp [Fin.sum_univ_succ, deltaSectorHullWeight, deltaSectorHullPoint]
    _ = x := deltaTriangulationConeWeight_reconstructs k x

theorem inAnticanonicalDeltaReal_subset_convexHull_deltaRealVertexSet :
    {x : GlobalRealPoint | InAnticanonicalDeltaReal x} ⊆
      convexHull ℝ deltaRealVertexSet := by
  intro x hx
  obtain ⟨k, hsector⟩ := deltaTriangulationConeSector_cover x
  have hsum := deltaTriangulationConeWeight_sum_le_one k x hx
  rw [← deltaSectorHullWeight_reconstructs k x]
  apply (convex_convexHull ℝ deltaRealVertexSet).sum_mem
  · intro i _
    exact deltaSectorHullWeight_nonnegative k x hsector hsum i
  · simpa using deltaSectorHullWeight_sum k x
  · intro i _
    fin_cases i
    · exact subset_convexHull ℝ deltaRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ deltaRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ deltaRealVertexSet ⟨_, rfl⟩
    · exact subset_convexHull ℝ deltaRealVertexSet ⟨_, rfl⟩
    · exact deltaReal_origin_mem_convexHull

theorem anticanonicalDeltaRealRegion_eq_convexHull_deltaRealVertexSet :
    {x : GlobalRealPoint | InAnticanonicalDeltaReal x} =
      convexHull ℝ deltaRealVertexSet :=
  Set.Subset.antisymm
    inAnticanonicalDeltaReal_subset_convexHull_deltaRealVertexSet
    convexHull_deltaRealVertexSet_subset

/-! ## Facet incidence and finite boundary subdivisions -/

/-- A ray vertex of `P` lies on the facet dual to a vertex of `Delta`. -/
def PolarVertexOnFacet (v : GlobalVertex) (f : DeltaVertex) : Prop :=
  globalPairing (globalRayCoord v) (deltaVertexCoord f) = -1

instance (v : GlobalVertex) (f : DeltaVertex) :
    Decidable (PolarVertexOnFacet v f) :=
  inferInstanceAs
    (Decidable (globalPairing (globalRayCoord v) (deltaVertexCoord f) = -1))

/-- A vertex of `Delta` lies on the facet dual to a ray vertex of `P`. -/
def DeltaVertexOnFacet (f : DeltaVertex) (v : GlobalVertex) : Prop :=
  globalPairing (deltaVertexCoord f) (globalRayCoord v) = -1

instance (f : DeltaVertex) (v : GlobalVertex) :
    Decidable (DeltaVertexOnFacet f v) :=
  inferInstanceAs
    (Decidable (globalPairing (deltaVertexCoord f) (globalRayCoord v) = -1))

theorem globalPairing_comm (m n : GlobalLatticePoint) :
    globalPairing m n = globalPairing n m := by
  simp [globalPairing]
  ring

/-- The two explicit vertex--facet incidence relations are mutually dual. -/
theorem polar_delta_vertex_facet_incidence_dual
    (v : GlobalVertex) (f : DeltaVertex) :
    PolarVertexOnFacet v f ↔ DeltaVertexOnFacet f v := by
  simp only [PolarVertexOnFacet, DeltaVertexOnFacet, globalPairing_comm]

/-- Every tetrahedron in the eleven-cone triangulation is supported on its
recorded facet of `P`. -/
theorem globalTriangulationCone_supported_on_recordedFacet
    (k : GlobalTriangulationConeIndex) (j : Fin 4) :
    PolarVertexOnFacet (globalTriangulationCone k j)
      (globalTriangulationConeFacet k) := by
  fin_cases k <;> fin_cases j <;>
    decide

/-- Every tetrahedron in the nine-cone triangulation is supported on its
recorded facet of `Delta`. -/
theorem deltaTriangulationCone_supported_on_recordedFacet
    (k : DeltaTriangulationConeIndex) (j : Fin 4) :
    DeltaVertexOnFacet (deltaTriangulationCone k j)
      (deltaTriangulationConeFacet k) := by
  fin_cases k <;> fin_cases j <;>
    decide

/-- Each recorded tetrahedron of the `P` boundary has four distinct
vertices. -/
theorem globalTriangulationCone_injective
    (k : GlobalTriangulationConeIndex) :
    Function.Injective (globalTriangulationCone k) := by
  fin_cases k <;> decide

/-- Each recorded tetrahedron of the `Delta` boundary has four distinct
vertices. -/
theorem deltaTriangulationCone_injective
    (k : DeltaTriangulationConeIndex) :
    Function.Injective (deltaTriangulationCone k) := by
  fin_cases k <;> decide

/-- Vertices contributed by all recorded tetrahedra assigned to a facet of
`P`. -/
def globalTriangulationFacetVertices
    (f : DeltaVertex) : Finset GlobalVertex :=
  Finset.univ.filter fun v =>
    ∃ k : GlobalTriangulationConeIndex,
      globalTriangulationConeFacet k = f ∧
        ∃ j : Fin 4, globalTriangulationCone k j = v

/-- The actual vertices incident to a facet of `P`, computed from the polar
pairing. -/
def polarFacetIncidentVertices (f : DeltaVertex) : Finset GlobalVertex :=
  Finset.univ.filter fun v => PolarVertexOnFacet v f

/-- The tetrahedral lists cover exactly the incident vertices of every facet
of `P`; in particular this includes its non-simplicial facets. -/
theorem globalTriangulationFacetVertices_exact (f : DeltaVertex) :
    globalTriangulationFacetVertices f = polarFacetIncidentVertices f := by
  fin_cases f <;>
    decide

/-- Vertices contributed by all recorded tetrahedra assigned to a facet of
`Delta`. -/
def deltaTriangulationFacetVertices
    (v : GlobalVertex) : Finset DeltaVertex :=
  Finset.univ.filter fun f =>
    ∃ k : DeltaTriangulationConeIndex,
      deltaTriangulationConeFacet k = v ∧
        ∃ j : Fin 4, deltaTriangulationCone k j = f

/-- The actual vertices incident to a facet of `Delta`, computed from the
polar pairing. -/
def deltaFacetIncidentVertices (v : GlobalVertex) : Finset DeltaVertex :=
  Finset.univ.filter fun f => DeltaVertexOnFacet f v

/-- The tetrahedral lists cover exactly the incident vertices of every facet
of `Delta`; this certifies in particular the three-tetrahedron subdivision of
the unique five-vertex facet. -/
theorem deltaTriangulationFacetVertices_exact (v : GlobalVertex) :
    deltaTriangulationFacetVertices v = deltaFacetIncidentVertices v := by
  fin_cases v <;>
    decide

/-- Number of tetrahedra assigned to each facet of `P`, in `DeltaVertex`
order. -/
def globalTriangulationFacetConeCount (f : DeltaVertex) : ℕ :=
  (Finset.univ.filter fun k : GlobalTriangulationConeIndex =>
    globalTriangulationConeFacet k = f).card

theorem globalTriangulationFacetConeCounts_exact :
    List.ofFn globalTriangulationFacetConeCount = [1, 1, 2, 3, 2, 2] := by
  decide

/-- Number of tetrahedra assigned to each facet of `Delta`, in
`GlobalVertex` order. -/
def deltaTriangulationFacetConeCount (v : GlobalVertex) : ℕ :=
  (Finset.univ.filter fun k : DeltaTriangulationConeIndex =>
    deltaTriangulationConeFacet k = v).card

theorem deltaTriangulationFacetConeCounts_exact :
    List.ofFn deltaTriangulationFacetConeCount = [1, 1, 1, 3, 1, 1, 1] := by
  decide

/-! ## Set-theoretic real polar duality -/

def realLatticePairing (x y : GlobalRealPoint) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

def realPolarRegionOfSet (s : Set GlobalRealPoint) : Set GlobalRealPoint :=
  {x | ∀ y ∈ s, -1 ≤ realLatticePairing x y}

theorem realLatticePairing_latticePointToReal
    (x : GlobalRealPoint) (n : GlobalLatticePoint) :
    realLatticePairing x (latticePointToReal n) = globalRealPairing x n := by
  simp [realLatticePairing, latticePointToReal, globalRealPairing]

theorem realLatticePairing_comm (x y : GlobalRealPoint) :
    realLatticePairing x y = realLatticePairing y x := by
  simp [realLatticePairing]
  ring

theorem realLatticePairing_lowerHalfspace_convex (x : GlobalRealPoint) :
    Convex ℝ {y : GlobalRealPoint | -1 ≤ realLatticePairing x y} := by
  rw [convex_iff_add_mem]
  intro y hy z hz a b ha hb hab
  simp [realLatticePairing] at hy hz ⊢
  nlinarith

theorem mem_realPolarRegionOfSet_convexHull_range_iff
    {ι : Type*} (vertices : ι → GlobalRealPoint) (x : GlobalRealPoint) :
    x ∈ realPolarRegionOfSet (convexHull ℝ (Set.range vertices)) ↔
      ∀ i, -1 ≤ realLatticePairing x (vertices i) := by
  constructor
  · intro hx i
    exact hx (vertices i) (subset_convexHull ℝ (Set.range vertices) ⟨i, rfl⟩)
  · intro hx y hy
    apply (convexHull_min ?_ (realLatticePairing_lowerHalfspace_convex x)) hy
    rintro z ⟨i, rfl⟩
    exact hx i

theorem realPolarRegionOfDelta_eq_polarRealRegion :
    realPolarRegionOfSet
        {x : GlobalRealPoint | InAnticanonicalDeltaReal x} =
      {x : GlobalRealPoint | InPolarPReal x} := by
  rw [anticanonicalDeltaRealRegion_eq_convexHull_deltaRealVertexSet]
  ext x
  change x ∈ realPolarRegionOfSet
      (convexHull ℝ (Set.range fun f : DeltaVertex =>
        latticePointToReal (deltaVertexCoord f))) ↔ InPolarPReal x
  rw [mem_realPolarRegionOfSet_convexHull_range_iff]
  simpa [realLatticePairing_latticePointToReal,
    globalRealDeltaVertexPairing_eq_globalRealPairing] using
    (inPolarPReal_iff_vertexFormulas x).symm

theorem realPolarRegionOfPolar_eq_deltaRealRegion :
    realPolarRegionOfSet {x : GlobalRealPoint | InPolarPReal x} =
      {x : GlobalRealPoint | InAnticanonicalDeltaReal x} := by
  rw [polarRealRegion_eq_convexHull_polarRealVertexSet]
  ext x
  change x ∈ realPolarRegionOfSet
      (convexHull ℝ (Set.range fun v : GlobalVertex =>
        latticePointToReal (globalRayCoord v))) ↔ InAnticanonicalDeltaReal x
  rw [mem_realPolarRegionOfSet_convexHull_range_iff]
  simpa [realLatticePairing_latticePointToReal,
    globalRealRayPairing_eq_globalRealPairing] using
      (inAnticanonicalDeltaReal_iff_rayFormulas x).symm

end E11Paper1

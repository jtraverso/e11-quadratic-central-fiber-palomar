module

public import E11Paper1.HodgeConvexHull

@[expose] public section

namespace E11Paper1

set_option maxHeartbeats 1000000

/-!
# Real facet geometry of the explicit polar pair

This file upgrades the certified vertex--facet incidence tables to equalities
of actual real convex sets.  The key lemma is independent of E11: a supporting
level of the convex hull of a finite set is the convex hull of precisely the
generators on that level.
-/

/-- A supporting level of a finite convex hull is generated exactly by the
points of the finite set on that level. -/
theorem convexHull_inter_linearLevel_eq_convexHull_filter
    (s : Finset GlobalRealPoint)
    (L : GlobalRealPoint →ₗ[ℝ] ℝ) (a : ℝ)
    (hlower : ∀ y ∈ s, a ≤ L y) :
    {x | x ∈ convexHull ℝ (s : Set GlobalRealPoint) ∧ L x = a} =
      convexHull ℝ ((s.filter fun y => L y = a) : Set GlobalRealPoint) := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ convexHull ℝ (s : Set GlobalRealPoint) ∧ L x = a at hx
    rw [Finset.mem_convexHull'] at hx
    obtain ⟨w, hw_nonneg, hw_sum, hw_center⟩ := hx.1
    have hterm_nonneg :
        ∀ y ∈ s, 0 ≤ w y * (L y - a) := by
      intro y hy
      exact mul_nonneg (hw_nonneg y hy) (sub_nonneg.mpr (hlower y hy))
    have hslack_sum : ∑ y ∈ s, w y * (L y - a) = 0 := by
      have hmap :
          L (∑ y ∈ s, w y • y) = ∑ y ∈ s, w y * L y := by
        simp
      calc
        ∑ y ∈ s, w y * (L y - a) =
            (∑ y ∈ s, w y * L y) - (∑ y ∈ s, w y) * a := by
              simp only [mul_sub, Finset.sum_sub_distrib,
                Finset.sum_mul]
        _ = L (∑ y ∈ s, w y • y) - (∑ y ∈ s, w y) * a := by
              rw [hmap]
        _ = 0 := by rw [hw_center, hw_sum, hx.2]; ring
    have hzero_off_level :
        ∀ y ∈ s, y ∉ s.filter (fun z => L z = a) → w y = 0 := by
      intro y hy hyfilter
      have hLy_ne : L y ≠ a := by
        intro hLy
        exact hyfilter (Finset.mem_filter.mpr ⟨hy, hLy⟩)
      have hslack_pos : 0 < L y - a := by
        exact sub_pos.mpr
          (lt_of_le_of_ne (hlower y hy) (Ne.symm hLy_ne))
      have hproduct_zero : w y * (L y - a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hslack_sum y hy
      exact (mul_eq_zero.mp hproduct_zero).resolve_right
        (ne_of_gt hslack_pos)
    rw [Finset.mem_convexHull']
    refine ⟨w, ?_, ?_, ?_⟩
    · intro y hy
      exact hw_nonneg y
        (Finset.filter_subset (fun z => L z = a) s hy)
    · exact (Finset.sum_subset
        (Finset.filter_subset (fun z => L z = a) s)
        hzero_off_level).trans hw_sum
    · exact (Finset.sum_subset
        (Finset.filter_subset (fun z => L z = a) s)
        (fun y hy hyfilter => by rw [hzero_off_level y hy hyfilter, zero_smul])).trans
          hw_center
  · apply convexHull_min
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      exact ⟨subset_convexHull ℝ (s : Set GlobalRealPoint) hy.1, hy.2⟩
    · rw [convex_iff_add_mem]
      intro x hx y hy p q hp hq hpq
      constructor
      · have hconv := convex_convexHull ℝ (s : Set GlobalRealPoint)
        exact hconv hx.1 hy.1 hp hq hpq
      · simp only [map_add, map_smul]
        rw [hx.2, hy.2]
        simp only [smul_eq_mul]
        calc
          p * a + q * a = (p + q) * a := by ring
          _ = a := by rw [hpq, one_mul]

/-- Pairing with a fixed integral point as a real linear functional. -/
def globalRealPairingLinear (n : GlobalLatticePoint) :
    GlobalRealPoint →ₗ[ℝ] ℝ where
  toFun := fun x => globalRealPairing x n
  map_add' := by
    intro x y
    simp [globalRealPairing]
    ring
  map_smul' := by
    intro c x
    simp [globalRealPairing]
    ring

noncomputable def polarRealVertexFinset : Finset GlobalRealPoint :=
  Finset.univ.image fun v : GlobalVertex =>
    latticePointToReal (globalRayCoord v)

noncomputable def deltaRealVertexFinset : Finset GlobalRealPoint :=
  Finset.univ.image fun f : DeltaVertex =>
    latticePointToReal (deltaVertexCoord f)

theorem polarRealVertexFinset_coe :
    (polarRealVertexFinset : Set GlobalRealPoint) = polarRealVertexSet := by
  ext x
  simp [polarRealVertexFinset, polarRealVertexSet]

theorem deltaRealVertexFinset_coe :
    (deltaRealVertexFinset : Set GlobalRealPoint) = deltaRealVertexSet := by
  ext x
  simp [deltaRealVertexFinset, deltaRealVertexSet]

/-- The actual real facet of `P` dual to `f`. -/
def polarRealFacet (f : DeltaVertex) : Set GlobalRealPoint :=
  {x | InPolarPReal x ∧ globalRealPairing x (deltaVertexCoord f) = -1}

/-- The actual real facet of `Delta` dual to `v`. -/
def deltaRealFacet (v : GlobalVertex) : Set GlobalRealPoint :=
  {x | InAnticanonicalDeltaReal x ∧
    globalRealPairing x (globalRayCoord v) = -1}

noncomputable def polarRealFacetVertexFinset
    (f : DeltaVertex) : Finset GlobalRealPoint :=
  polarRealVertexFinset.filter fun x =>
    globalRealPairing x (deltaVertexCoord f) = -1

noncomputable def deltaRealFacetVertexFinset
    (v : GlobalVertex) : Finset GlobalRealPoint :=
  deltaRealVertexFinset.filter fun x =>
    globalRealPairing x (globalRayCoord v) = -1

theorem polarRealFacetVertexFinset_eq_incidentImage (f : DeltaVertex) :
    polarRealFacetVertexFinset f =
      (polarFacetIncidentVertices f).image (fun v =>
        latticePointToReal (globalRayCoord v)) := by
  classical
  ext x
  constructor
  · intro hx
    rw [polarRealFacetVertexFinset, Finset.mem_filter] at hx
    rcases hx with ⟨hxvertex, hxpair⟩
    rw [polarRealVertexFinset, Finset.mem_image] at hxvertex
    rcases hxvertex with ⟨v, _, rfl⟩
    rw [Finset.mem_image]
    refine ⟨v, ?_, rfl⟩
    rw [polarFacetIncidentVertices, Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    rw [globalRealPairing_latticePointToReal] at hxpair
    exact_mod_cast hxpair
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rw [polarFacetIncidentVertices, Finset.mem_filter] at hv
    rw [polarRealFacetVertexFinset, Finset.mem_filter]
    constructor
    · rw [polarRealVertexFinset, Finset.mem_image]
      exact ⟨v, Finset.mem_univ v, rfl⟩
    · rw [globalRealPairing_latticePointToReal]
      exact_mod_cast hv.2

theorem deltaRealFacetVertexFinset_eq_incidentImage (v : GlobalVertex) :
    deltaRealFacetVertexFinset v =
      (deltaFacetIncidentVertices v).image (fun f =>
        latticePointToReal (deltaVertexCoord f)) := by
  classical
  ext x
  constructor
  · intro hx
    rw [deltaRealFacetVertexFinset, Finset.mem_filter] at hx
    rcases hx with ⟨hxvertex, hxpair⟩
    rw [deltaRealVertexFinset, Finset.mem_image] at hxvertex
    rcases hxvertex with ⟨f, _, rfl⟩
    rw [Finset.mem_image]
    refine ⟨f, ?_, rfl⟩
    rw [deltaFacetIncidentVertices, Finset.mem_filter]
    refine ⟨Finset.mem_univ f, ?_⟩
    rw [globalRealPairing_latticePointToReal] at hxpair
    exact_mod_cast hxpair
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨f, hf, rfl⟩
    rw [deltaFacetIncidentVertices, Finset.mem_filter] at hf
    rw [deltaRealFacetVertexFinset, Finset.mem_filter]
    constructor
    · rw [deltaRealVertexFinset, Finset.mem_image]
      exact ⟨f, Finset.mem_univ f, rfl⟩
    · rw [globalRealPairing_latticePointToReal]
      exact_mod_cast hf.2

theorem polarRealFacet_eq_convexHull_incidentVertices (f : DeltaVertex) :
    polarRealFacet f =
      convexHull ℝ (polarRealFacetVertexFinset f : Set GlobalRealPoint) := by
  have hlower : ∀ y ∈ polarRealVertexFinset,
      (-1 : ℝ) ≤ (globalRealPairingLinear (deltaVertexCoord f)) y := by
    intro y hy
    rw [polarRealVertexFinset, Finset.mem_image] at hy
    obtain ⟨v, _, rfl⟩ := hy
    exact every_globalRay_in_real_polarP v f
  have hface := convexHull_inter_linearLevel_eq_convexHull_filter
    polarRealVertexFinset (globalRealPairingLinear (deltaVertexCoord f))
      (-1) hlower
  rw [polarRealFacet, polarRealFacetVertexFinset]
  change {x | x ∈ {x | InPolarPReal x} ∧
      globalRealPairing x (deltaVertexCoord f) = -1} = _
  rw [polarRealRegion_eq_convexHull_polarRealVertexSet,
    ← polarRealVertexFinset_coe]
  refine hface.trans (congrArg (convexHull ℝ) ?_)
  apply Set.ext
  intro x
  simp only [Finset.mem_coe, Finset.mem_filter] <;> rfl

theorem deltaRealFacet_eq_convexHull_incidentVertices (v : GlobalVertex) :
    deltaRealFacet v =
      convexHull ℝ (deltaRealFacetVertexFinset v : Set GlobalRealPoint) := by
  have hlower : ∀ y ∈ deltaRealVertexFinset,
      (-1 : ℝ) ≤ (globalRealPairingLinear (globalRayCoord v)) y := by
    intro y hy
    rw [deltaRealVertexFinset, Finset.mem_image] at hy
    obtain ⟨f, _, rfl⟩ := hy
    exact every_deltaVertex_in_real_anticanonicalDelta f v
  have hface := convexHull_inter_linearLevel_eq_convexHull_filter
    deltaRealVertexFinset (globalRealPairingLinear (globalRayCoord v))
      (-1) hlower
  rw [deltaRealFacet, deltaRealFacetVertexFinset]
  change {x | x ∈ {x | InAnticanonicalDeltaReal x} ∧
      globalRealPairing x (globalRayCoord v) = -1} = _
  rw [anticanonicalDeltaRealRegion_eq_convexHull_deltaRealVertexSet,
    ← deltaRealVertexFinset_coe]
  refine hface.trans (congrArg (convexHull ℝ) ?_)
  apply Set.ext
  intro x
  simp only [Finset.mem_coe, Finset.mem_filter] <;> rfl

/-- Each real facet of `P` is the convex hull of exactly the ray vertices
contributed by the tetrahedra assigned to it. -/
theorem polarRealFacet_eq_convexHull_triangulationVertices
    (f : DeltaVertex) :
    polarRealFacet f =
      convexHull ℝ
        (((globalTriangulationFacetVertices f).image (fun v =>
          latticePointToReal (globalRayCoord v))) : Set GlobalRealPoint) := by
  rw [polarRealFacet_eq_convexHull_incidentVertices,
    polarRealFacetVertexFinset_eq_incidentImage,
    globalTriangulationFacetVertices_exact]

/-- Each real facet of `Delta` is the convex hull of exactly the vertices
contributed by the tetrahedra assigned to it. -/
theorem deltaRealFacet_eq_convexHull_triangulationVertices
    (v : GlobalVertex) :
    deltaRealFacet v =
      convexHull ℝ
        (((deltaTriangulationFacetVertices v).image (fun f =>
          latticePointToReal (deltaVertexCoord f))) : Set GlobalRealPoint) := by
  rw [deltaRealFacet_eq_convexHull_incidentVertices,
    deltaRealFacetVertexFinset_eq_incidentImage,
    deltaTriangulationFacetVertices_exact]

/-! ## Compatibility needed for facetwise simplex coverage -/

def globalTriangulationConeVertices
    (k : GlobalTriangulationConeIndex) : Finset GlobalVertex :=
  Finset.univ.image (globalTriangulationCone k)

def deltaTriangulationConeVertices
    (k : DeltaTriangulationConeIndex) : Finset DeltaVertex :=
  Finset.univ.image (deltaTriangulationCone k)

def globalConeVerticesIncidentToFacet
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex) :
    Finset GlobalVertex :=
  (globalTriangulationConeVertices k).filter fun v =>
    PolarVertexOnFacet v f

def deltaConeVerticesIncidentToFacet
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex) :
    Finset DeltaVertex :=
  (deltaTriangulationConeVertices k).filter fun f =>
    DeltaVertexOnFacet f v

/-- Every face cut out on a global tetrahedron by a facet of `P` is contained
in a tetrahedron explicitly assigned to that facet. -/
theorem globalConeFacetIntersection_extends_to_assignedCone
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex) :
    ∃ k' : GlobalTriangulationConeIndex,
      globalTriangulationConeFacet k' = f ∧
        globalConeVerticesIncidentToFacet k f ⊆
          globalTriangulationConeVertices k' := by
  fin_cases k <;> fin_cases f <;> decide

/-- Every face cut out on a dual tetrahedron by a facet of `Delta` is
contained in a tetrahedron explicitly assigned to that facet. -/
theorem deltaConeFacetIntersection_extends_to_assignedCone
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex) :
    ∃ k' : DeltaTriangulationConeIndex,
      deltaTriangulationConeFacet k' = v ∧
      deltaConeVerticesIncidentToFacet k v ⊆
          deltaTriangulationConeVertices k' := by
  fin_cases k <;> fin_cases v <;> decide

noncomputable def polarSectorHullVertexFinset
    (k : GlobalTriangulationConeIndex) : Finset GlobalRealPoint :=
  Finset.univ.image (polarSectorHullPoint k)

noncomputable def deltaSectorHullVertexFinset
    (k : DeltaTriangulationConeIndex) : Finset GlobalRealPoint :=
  Finset.univ.image (deltaSectorHullPoint k)

noncomputable def globalBoundarySimplexVertexFinset
    (k : GlobalTriangulationConeIndex) : Finset GlobalRealPoint :=
  (globalTriangulationConeVertices k).image fun v =>
    latticePointToReal (globalRayCoord v)

noncomputable def deltaBoundarySimplexVertexFinset
    (k : DeltaTriangulationConeIndex) : Finset GlobalRealPoint :=
  (deltaTriangulationConeVertices k).image fun f =>
    latticePointToReal (deltaVertexCoord f)

def globalBoundarySimplex (k : GlobalTriangulationConeIndex) :
    Set GlobalRealPoint :=
  convexHull ℝ (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint)

def deltaBoundarySimplex (k : DeltaTriangulationConeIndex) :
    Set GlobalRealPoint :=
  convexHull ℝ (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint)

/-- Union of the boundary tetrahedra assigned to a facet of `P`. -/
def polarFacetTriangulationRegion (f : DeltaVertex) : Set GlobalRealPoint :=
  ⋃ k : GlobalTriangulationConeIndex,
    ⋃ (_ : globalTriangulationConeFacet k = f), globalBoundarySimplex k

/-- Union of the boundary tetrahedra assigned to a facet of `Delta`. -/
def deltaFacetTriangulationRegion (v : GlobalVertex) : Set GlobalRealPoint :=
  ⋃ k : DeltaTriangulationConeIndex,
    ⋃ (_ : deltaTriangulationConeFacet k = v), deltaBoundarySimplex k

theorem polarSectorHullVertexFinset_lowerBound
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex) :
    ∀ y ∈ polarSectorHullVertexFinset k,
      (-1 : ℝ) ≤ (globalRealPairingLinear (deltaVertexCoord f)) y := by
  intro y hy
  rw [polarSectorHullVertexFinset, Finset.mem_image] at hy
  rcases hy with ⟨i, _, rfl⟩
  fin_cases i
  · exact every_globalRay_in_real_polarP (globalTriangulationCone k 0) f
  · exact every_globalRay_in_real_polarP (globalTriangulationCone k 1) f
  · exact every_globalRay_in_real_polarP (globalTriangulationCone k 2) f
  · exact every_globalRay_in_real_polarP (globalTriangulationCone k 3) f
  · norm_num [polarSectorHullPoint, globalRealPairingLinear,
      globalRealPairing]

theorem deltaSectorHullVertexFinset_lowerBound
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex) :
    ∀ y ∈ deltaSectorHullVertexFinset k,
      (-1 : ℝ) ≤ (globalRealPairingLinear (globalRayCoord v)) y := by
  intro y hy
  rw [deltaSectorHullVertexFinset, Finset.mem_image] at hy
  rcases hy with ⟨i, _, rfl⟩
  fin_cases i
  · exact every_deltaVertex_in_real_anticanonicalDelta
      (deltaTriangulationCone k 0) v
  · exact every_deltaVertex_in_real_anticanonicalDelta
      (deltaTriangulationCone k 1) v
  · exact every_deltaVertex_in_real_anticanonicalDelta
      (deltaTriangulationCone k 2) v
  · exact every_deltaVertex_in_real_anticanonicalDelta
      (deltaTriangulationCone k 3) v
  · norm_num [deltaSectorHullPoint, globalRealPairingLinear,
      globalRealPairing]

theorem point_mem_polarSectorHull
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hsector : InGlobalTriangulationConeSector k x)
    (hx : InPolarPReal x) :
    x ∈ convexHull ℝ (polarSectorHullVertexFinset k : Set GlobalRealPoint) := by
  apply mem_convexHull_of_exists_fintype
    (polarSectorHullWeight k x) (polarSectorHullPoint k)
  · exact polarSectorHullWeight_nonnegative k x hsector
      (globalTriangulationConeWeight_sum_le_one k x hx)
  · exact polarSectorHullWeight_sum k x
  · intro i
    rw [Finset.mem_coe, polarSectorHullVertexFinset, Finset.mem_image]
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · exact polarSectorHullWeight_reconstructs k x

theorem point_mem_deltaSectorHull
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hsector : InDeltaTriangulationConeSector k x)
    (hx : InAnticanonicalDeltaReal x) :
    x ∈ convexHull ℝ (deltaSectorHullVertexFinset k : Set GlobalRealPoint) := by
  apply mem_convexHull_of_exists_fintype
    (deltaSectorHullWeight k x) (deltaSectorHullPoint k)
  · exact deltaSectorHullWeight_nonnegative k x hsector
      (deltaTriangulationConeWeight_sum_le_one k x hx)
  · exact deltaSectorHullWeight_sum k x
  · intro i
    rw [Finset.mem_coe, deltaSectorHullVertexFinset, Finset.mem_image]
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · exact deltaSectorHullWeight_reconstructs k x

theorem polarConeVertex_mem_incidentImage_of_level
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex) (j : Fin 4)
    (hlevel :
      (globalRealPairingLinear (deltaVertexCoord f))
        (latticePointToReal (globalRayCoord
          (globalTriangulationCone k j))) = -1) :
    latticePointToReal (globalRayCoord (globalTriangulationCone k j)) ∈
      (globalConeVerticesIncidentToFacet k f).image (fun v =>
        latticePointToReal (globalRayCoord v)) := by
  rw [Finset.mem_image]
  refine ⟨globalTriangulationCone k j, ?_, rfl⟩
  rw [globalConeVerticesIncidentToFacet, Finset.mem_filter]
  constructor
  · rw [globalTriangulationConeVertices, Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · rw [PolarVertexOnFacet]
    change globalRealPairing
      (latticePointToReal (globalRayCoord (globalTriangulationCone k j)))
        (deltaVertexCoord f) = -1 at hlevel
    rw [globalRealPairing_latticePointToReal] at hlevel
    exact_mod_cast hlevel

theorem deltaConeVertex_mem_incidentImage_of_level
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex) (j : Fin 4)
    (hlevel :
      (globalRealPairingLinear (globalRayCoord v))
        (latticePointToReal (deltaVertexCoord
          (deltaTriangulationCone k j))) = -1) :
    latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j)) ∈
      (deltaConeVerticesIncidentToFacet k v).image (fun f =>
        latticePointToReal (deltaVertexCoord f)) := by
  rw [Finset.mem_image]
  refine ⟨deltaTriangulationCone k j, ?_, rfl⟩
  rw [deltaConeVerticesIncidentToFacet, Finset.mem_filter]
  constructor
  · rw [deltaTriangulationConeVertices, Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · rw [DeltaVertexOnFacet]
    change globalRealPairing
      (latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j)))
        (globalRayCoord v) = -1 at hlevel
    rw [globalRealPairing_latticePointToReal] at hlevel
    exact_mod_cast hlevel

theorem polarSectorLevelVertices_subset_incidentImage
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex) :
    (polarSectorHullVertexFinset k).filter (fun y =>
      (globalRealPairingLinear (deltaVertexCoord f)) y = -1) ⊆
      (globalConeVerticesIncidentToFacet k f).image (fun v =>
        latticePointToReal (globalRayCoord v)) := by
  intro y hy
  rw [Finset.mem_filter] at hy
  rcases hy with ⟨hyvertex, hylevel⟩
  rw [polarSectorHullVertexFinset, Finset.mem_image] at hyvertex
  rcases hyvertex with ⟨i, _, rfl⟩
  fin_cases i
  · exact polarConeVertex_mem_incidentImage_of_level k f 0 hylevel
  · exact polarConeVertex_mem_incidentImage_of_level k f 1 hylevel
  · exact polarConeVertex_mem_incidentImage_of_level k f 2 hylevel
  · exact polarConeVertex_mem_incidentImage_of_level k f 3 hylevel
  · norm_num [polarSectorHullPoint, globalRealPairingLinear,
      globalRealPairing] at hylevel

theorem deltaSectorLevelVertices_subset_incidentImage
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex) :
    (deltaSectorHullVertexFinset k).filter (fun y =>
      (globalRealPairingLinear (globalRayCoord v)) y = -1) ⊆
      (deltaConeVerticesIncidentToFacet k v).image (fun f =>
        latticePointToReal (deltaVertexCoord f)) := by
  intro y hy
  rw [Finset.mem_filter] at hy
  rcases hy with ⟨hyvertex, hylevel⟩
  rw [deltaSectorHullVertexFinset, Finset.mem_image] at hyvertex
  rcases hyvertex with ⟨i, _, rfl⟩
  fin_cases i
  · exact deltaConeVertex_mem_incidentImage_of_level k v 0 hylevel
  · exact deltaConeVertex_mem_incidentImage_of_level k v 1 hylevel
  · exact deltaConeVertex_mem_incidentImage_of_level k v 2 hylevel
  · exact deltaConeVertex_mem_incidentImage_of_level k v 3 hylevel
  · norm_num [deltaSectorHullPoint, globalRealPairingLinear,
      globalRealPairing] at hylevel

theorem globalBoundarySimplex_subset_polarRealFacet
    (k : GlobalTriangulationConeIndex) (f : DeltaVertex)
    (hk : globalTriangulationConeFacet k = f) :
    globalBoundarySimplex k ⊆ polarRealFacet f := by
  rw [polarRealFacet_eq_convexHull_triangulationVertices]
  apply convexHull_mono
  intro y hy
  rw [Finset.mem_coe, globalBoundarySimplexVertexFinset,
    Finset.mem_image] at hy
  rcases hy with ⟨v, hv, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨v, ?_, rfl⟩
  rw [globalTriangulationFacetVertices, Finset.mem_filter]
  constructor
  · exact Finset.mem_univ v
  · rw [globalTriangulationConeVertices, Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    exact ⟨k, hk, j, rfl⟩

theorem deltaBoundarySimplex_subset_deltaRealFacet
    (k : DeltaTriangulationConeIndex) (v : GlobalVertex)
    (hk : deltaTriangulationConeFacet k = v) :
    deltaBoundarySimplex k ⊆ deltaRealFacet v := by
  rw [deltaRealFacet_eq_convexHull_triangulationVertices]
  apply convexHull_mono
  intro y hy
  rw [Finset.mem_coe, deltaBoundarySimplexVertexFinset,
    Finset.mem_image] at hy
  rcases hy with ⟨f, hf, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨f, ?_, rfl⟩
  rw [deltaTriangulationFacetVertices, Finset.mem_filter]
  constructor
  · exact Finset.mem_univ f
  · rw [deltaTriangulationConeVertices, Finset.mem_image] at hf
    rcases hf with ⟨j, _, rfl⟩
    exact ⟨k, hk, j, rfl⟩

theorem polarRealFacet_subset_triangulationRegion (f : DeltaVertex) :
    polarRealFacet f ⊆ polarFacetTriangulationRegion f := by
  intro x hx
  change InPolarPReal x ∧
    globalRealPairing x (deltaVertexCoord f) = -1 at hx
  obtain ⟨k, hsector⟩ := globalTriangulationConeSector_cover x
  have hsectorHull := point_mem_polarSectorHull k x hsector hx.1
  have hlocalFace :
      x ∈ convexHull ℝ
        (((polarSectorHullVertexFinset k).filter (fun y =>
          (globalRealPairingLinear (deltaVertexCoord f)) y = -1)) :
            Set GlobalRealPoint) := by
    rw [← convexHull_inter_linearLevel_eq_convexHull_filter
      (polarSectorHullVertexFinset k)
      (globalRealPairingLinear (deltaVertexCoord f)) (-1)
      (polarSectorHullVertexFinset_lowerBound k f)]
    exact ⟨hsectorHull, by simpa [globalRealPairingLinear] using hx.2⟩
  obtain ⟨k', hk'facet, hk'subset⟩ :=
    globalConeFacetIntersection_extends_to_assignedCone k f
  have hverticesSubset :
      (polarSectorHullVertexFinset k).filter (fun y =>
        (globalRealPairingLinear (deltaVertexCoord f)) y = -1) ⊆
        globalBoundarySimplexVertexFinset k' := by
    calc
      _ ⊆ (globalConeVerticesIncidentToFacet k f).image (fun v =>
          latticePointToReal (globalRayCoord v)) :=
        polarSectorLevelVertices_subset_incidentImage k f
      _ ⊆ (globalTriangulationConeVertices k').image (fun v =>
          latticePointToReal (globalRayCoord v)) :=
        Finset.image_mono (fun v => latticePointToReal (globalRayCoord v))
          hk'subset
      _ = globalBoundarySimplexVertexFinset k' := by
        rfl
  have hxSimplex : x ∈ globalBoundarySimplex k' := by
    exact convexHull_mono (fun _ hy => hverticesSubset hy) hlocalFace
  rw [polarFacetTriangulationRegion]
  exact Set.mem_iUnion.2 ⟨k', Set.mem_iUnion.2 ⟨hk'facet, hxSimplex⟩⟩

theorem deltaRealFacet_subset_triangulationRegion (v : GlobalVertex) :
    deltaRealFacet v ⊆ deltaFacetTriangulationRegion v := by
  intro x hx
  change InAnticanonicalDeltaReal x ∧
    globalRealPairing x (globalRayCoord v) = -1 at hx
  obtain ⟨k, hsector⟩ := deltaTriangulationConeSector_cover x
  have hsectorHull := point_mem_deltaSectorHull k x hsector hx.1
  have hlocalFace :
      x ∈ convexHull ℝ
        (((deltaSectorHullVertexFinset k).filter (fun y =>
          (globalRealPairingLinear (globalRayCoord v)) y = -1)) :
            Set GlobalRealPoint) := by
    rw [← convexHull_inter_linearLevel_eq_convexHull_filter
      (deltaSectorHullVertexFinset k)
      (globalRealPairingLinear (globalRayCoord v)) (-1)
      (deltaSectorHullVertexFinset_lowerBound k v)]
    exact ⟨hsectorHull, by simpa [globalRealPairingLinear] using hx.2⟩
  obtain ⟨k', hk'facet, hk'subset⟩ :=
    deltaConeFacetIntersection_extends_to_assignedCone k v
  have hverticesSubset :
      (deltaSectorHullVertexFinset k).filter (fun y =>
        (globalRealPairingLinear (globalRayCoord v)) y = -1) ⊆
        deltaBoundarySimplexVertexFinset k' := by
    calc
      _ ⊆ (deltaConeVerticesIncidentToFacet k v).image (fun f =>
          latticePointToReal (deltaVertexCoord f)) :=
        deltaSectorLevelVertices_subset_incidentImage k v
      _ ⊆ (deltaTriangulationConeVertices k').image (fun f =>
          latticePointToReal (deltaVertexCoord f)) :=
        Finset.image_mono (fun f => latticePointToReal (deltaVertexCoord f))
          hk'subset
      _ = deltaBoundarySimplexVertexFinset k' := by
        rfl
  have hxSimplex : x ∈ deltaBoundarySimplex k' := by
    exact convexHull_mono (fun _ hy => hverticesSubset hy) hlocalFace
  rw [deltaFacetTriangulationRegion]
  exact Set.mem_iUnion.2 ⟨k', Set.mem_iUnion.2 ⟨hk'facet, hxSimplex⟩⟩

/-- The assigned boundary tetrahedra cover each real facet of `P` exactly. -/
theorem polarRealFacet_eq_triangulationRegion (f : DeltaVertex) :
    polarRealFacet f = polarFacetTriangulationRegion f := by
  apply Set.Subset.antisymm (polarRealFacet_subset_triangulationRegion f)
  intro x hx
  rw [polarFacetTriangulationRegion] at hx
  rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨hk, hx⟩
  exact globalBoundarySimplex_subset_polarRealFacet k f hk hx

/-- The assigned boundary tetrahedra cover each real facet of `Delta`
exactly. -/
theorem deltaRealFacet_eq_triangulationRegion (v : GlobalVertex) :
    deltaRealFacet v = deltaFacetTriangulationRegion v := by
  apply Set.Subset.antisymm (deltaRealFacet_subset_triangulationRegion v)
  intro x hx
  rw [deltaFacetTriangulationRegion] at hx
  rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨hk, hx⟩
  exact deltaBoundarySimplex_subset_deltaRealFacet k v hk hx

/-! ## Barycentric characterization of the boundary tetrahedra -/

theorem globalTriangulationConeWeight_on_vertex
    (k : GlobalTriangulationConeIndex) (i j : Fin 4) :
    globalTriangulationConeWeight k
      (latticePointToReal (globalRayCoord (globalTriangulationCone k i))) j =
        if i = j then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [globalTriangulationConeWeight, globalTriangulationCone,
      globalRayCoord, latticePointToReal, Matrix.cons_val] <;>
    norm_num

theorem deltaTriangulationConeWeight_on_vertex
    (k : DeltaTriangulationConeIndex) (i j : Fin 4) :
    deltaTriangulationConeWeight k
      (latticePointToReal (deltaVertexCoord (deltaTriangulationCone k i))) j =
        if i = j then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [deltaTriangulationConeWeight, deltaTriangulationCone,
      deltaVertexCoord, deltaSupportCoord, latticePointToReal,
      Matrix.cons_val] <;>
    norm_num

theorem globalTriangulationConeWeight_nonnegativeSet_convex
    (k : GlobalTriangulationConeIndex) (j : Fin 4) :
    Convex ℝ {x : GlobalRealPoint | 0 ≤ globalTriangulationConeWeight k x j} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  fin_cases k <;> fin_cases j <;>
    simp [globalTriangulationConeWeight] at hx hy ⊢ <;> nlinarith

theorem deltaTriangulationConeWeight_nonnegativeSet_convex
    (k : DeltaTriangulationConeIndex) (j : Fin 4) :
    Convex ℝ {x : GlobalRealPoint | 0 ≤ deltaTriangulationConeWeight k x j} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  fin_cases k <;> fin_cases j <;>
    simp [deltaTriangulationConeWeight] at hx hy ⊢ <;> nlinarith

theorem globalTriangulationConeWeightSumOneSet_convex
    (k : GlobalTriangulationConeIndex) :
    Convex ℝ {x : GlobalRealPoint |
      (∑ j, globalTriangulationConeWeight k x j) = 1} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  fin_cases k <;>
    simp [Fin.sum_univ_succ, globalTriangulationConeWeight] at hx hy ⊢ <;>
      nlinarith

theorem deltaTriangulationConeWeightSumOneSet_convex
    (k : DeltaTriangulationConeIndex) :
    Convex ℝ {x : GlobalRealPoint |
      (∑ j, deltaTriangulationConeWeight k x j) = 1} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  fin_cases k <;>
    simp [Fin.sum_univ_succ, deltaTriangulationConeWeight] at hx hy ⊢ <;>
      nlinarith

theorem mem_globalBoundarySimplex_iff_coordinates
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    x ∈ globalBoundarySimplex k ↔
      (∀ j : Fin 4, 0 ≤ globalTriangulationConeWeight k x j) ∧
        (∑ j, globalTriangulationConeWeight k x j) = 1 := by
  constructor
  · intro hx
    constructor
    · intro j
      apply (convexHull_min ?_
        (globalTriangulationConeWeight_nonnegativeSet_convex k j)) hx
      intro y hy
      rw [Finset.mem_coe, globalBoundarySimplexVertexFinset,
        Finset.mem_image] at hy
      rcases hy with ⟨v, hv, rfl⟩
      rw [globalTriangulationConeVertices, Finset.mem_image] at hv
      rcases hv with ⟨i, _, rfl⟩
      change 0 ≤ globalTriangulationConeWeight k
        (latticePointToReal (globalRayCoord
          (globalTriangulationCone k i))) j
      rw [globalTriangulationConeWeight_on_vertex]
      split_ifs <;> norm_num
    · apply (convexHull_min ?_
        (globalTriangulationConeWeightSumOneSet_convex k)) hx
      intro y hy
      rw [Finset.mem_coe, globalBoundarySimplexVertexFinset,
        Finset.mem_image] at hy
      rcases hy with ⟨v, hv, rfl⟩
      rw [globalTriangulationConeVertices, Finset.mem_image] at hv
      rcases hv with ⟨i, _, rfl⟩
      change (∑ j, globalTriangulationConeWeight k
        (latticePointToReal (globalRayCoord
          (globalTriangulationCone k i))) j) = 1
      simp_rw [globalTriangulationConeWeight_on_vertex]
      simp
  · rintro ⟨hnonneg, hsum⟩
    apply mem_convexHull_of_exists_fintype
      (globalTriangulationConeWeight k x)
      (fun j => latticePointToReal
        (globalRayCoord (globalTriangulationCone k j)))
    · exact hnonneg
    · exact hsum
    · intro j
      rw [Finset.mem_coe, globalBoundarySimplexVertexFinset,
        Finset.mem_image]
      refine ⟨globalTriangulationCone k j, ?_, rfl⟩
      rw [globalTriangulationConeVertices, Finset.mem_image]
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · exact globalTriangulationConeWeight_reconstructs k x

theorem mem_deltaBoundarySimplex_iff_coordinates
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    x ∈ deltaBoundarySimplex k ↔
      (∀ j : Fin 4, 0 ≤ deltaTriangulationConeWeight k x j) ∧
        (∑ j, deltaTriangulationConeWeight k x j) = 1 := by
  constructor
  · intro hx
    constructor
    · intro j
      apply (convexHull_min ?_
        (deltaTriangulationConeWeight_nonnegativeSet_convex k j)) hx
      intro y hy
      rw [Finset.mem_coe, deltaBoundarySimplexVertexFinset,
        Finset.mem_image] at hy
      rcases hy with ⟨f, hf, rfl⟩
      rw [deltaTriangulationConeVertices, Finset.mem_image] at hf
      rcases hf with ⟨i, _, rfl⟩
      change 0 ≤ deltaTriangulationConeWeight k
        (latticePointToReal (deltaVertexCoord
          (deltaTriangulationCone k i))) j
      rw [deltaTriangulationConeWeight_on_vertex]
      split_ifs <;> norm_num
    · apply (convexHull_min ?_
        (deltaTriangulationConeWeightSumOneSet_convex k)) hx
      intro y hy
      rw [Finset.mem_coe, deltaBoundarySimplexVertexFinset,
        Finset.mem_image] at hy
      rcases hy with ⟨f, hf, rfl⟩
      rw [deltaTriangulationConeVertices, Finset.mem_image] at hf
      rcases hf with ⟨i, _, rfl⟩
      change (∑ j, deltaTriangulationConeWeight k
        (latticePointToReal (deltaVertexCoord
          (deltaTriangulationCone k i))) j) = 1
      simp_rw [deltaTriangulationConeWeight_on_vertex]
      simp
  · rintro ⟨hnonneg, hsum⟩
    apply mem_convexHull_of_exists_fintype
      (deltaTriangulationConeWeight k x)
      (fun j => latticePointToReal
        (deltaVertexCoord (deltaTriangulationCone k j)))
    · exact hnonneg
    · exact hsum
    · intro j
      rw [Finset.mem_coe, deltaBoundarySimplexVertexFinset,
        Finset.mem_image]
      refine ⟨deltaTriangulationCone k j, ?_, rfl⟩
      rw [deltaTriangulationConeVertices, Finset.mem_image]
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · exact deltaTriangulationConeWeight_reconstructs k x

/-! ## Regular support certificates for simplex intersections -/

/-- Linear support function determined by the recorded global height on a
maximal cone. -/
noncomputable def globalConeHeightSupport
    (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint) : ℝ :=
  match k with
  | 0 => 4 * x 0 - 6 * x 1 - 9 * x 2 + 5 * x 3
  | 1 => 4 * x 0 - 6 * x 1 - 9 * x 2 + 4 * x 3
  | 2 => 2 * x 0 - 4 * x 1 - 7 * x 2 + 2 * x 3
  | 3 => -6 * x 0 - 4 * x 1 + x 2 + 2 * x 3
  | 4 => 4 * x 0 - 6 * x 1 - 11 * x 2 + 6 * x 3
  | 5 => 2 * x 0 - 4 * x 1 - 11 * x 2 + 6 * x 3
  | 6 => 4 * x 0 - 8 * x 1 - 9 * x 2 + 6 * x 3
  | 7 => -6 * x 0 - 8 * x 1 + x 2 + 6 * x 3
  | 8 => -2 * x 0 - 3 * x 2 + 2 * x 3
  | 9 => -10 * x 0 + 5 * x 2 + 2 * x 3
  | 10 => -10 * x 0 - 4 * x 1 + x 2 + 6 * x 3

noncomputable def globalConeHeightSupportLinearMap
    (k : GlobalTriangulationConeIndex) : GlobalRealPoint →ₗ[ℝ] ℝ where
  toFun := globalConeHeightSupport k
  map_add' := by
    intro x y
    fin_cases k <;> simp [globalConeHeightSupport] <;> ring
  map_smul' := by
    intro a x
    fin_cases k <;> simp [globalConeHeightSupport] <;> ring

theorem globalConeHeightSupport_decompose
    (k l : GlobalTriangulationConeIndex) (x : GlobalRealPoint) :
    globalConeHeightSupport k x =
      ∑ j, globalTriangulationConeWeight l x j *
        globalConeHeightSupport k
          (latticePointToReal
            (globalRayCoord (globalTriangulationCone l j))) := by
  change globalConeHeightSupportLinearMap k x = _
  calc
    globalConeHeightSupportLinearMap k x =
        globalConeHeightSupportLinearMap k
          (∑ j, globalTriangulationConeWeight l x j •
            latticePointToReal
              (globalRayCoord (globalTriangulationCone l j))) :=
      congrArg (globalConeHeightSupportLinearMap k)
        (globalTriangulationConeWeight_reconstructs l x).symm
    _ = _ := by simp [globalConeHeightSupportLinearMap, smul_eq_mul]

theorem globalConeHeightSupport_on_own_vertex
    (k : GlobalTriangulationConeIndex) (j : Fin 4) :
    globalConeHeightSupport k
      (latticePointToReal
        (globalRayCoord (globalTriangulationCone k j))) =
      (globalFanHeight (globalTriangulationCone k j) : ℝ) := by
  fin_cases k <;> fin_cases j <;>
    simp [globalConeHeightSupport, globalTriangulationCone,
      globalRayCoord, globalFanHeight, latticePointToReal,
      Matrix.cons_val] <;> norm_num

theorem globalConeHeightSupport_le_height
    (k : GlobalTriangulationConeIndex) (v : GlobalVertex) :
    globalConeHeightSupport k (latticePointToReal (globalRayCoord v)) ≤
      (globalFanHeight v : ℝ) := by
  fin_cases k <;> fin_cases v <;>
    simp [globalConeHeightSupport, globalRayCoord, globalFanHeight,
      latticePointToReal, Matrix.cons_val] <;> norm_num

theorem globalConeHeightSupport_eq_height_vertex_mem
    (k : GlobalTriangulationConeIndex) (v : GlobalVertex)
    (h : globalConeHeightSupport k
        (latticePointToReal (globalRayCoord v)) =
      (globalFanHeight v : ℝ)) :
    v ∈ globalTriangulationConeVertices k := by
  fin_cases k <;> fin_cases v <;>
    simp [globalConeHeightSupport, globalRayCoord, globalFanHeight,
      latticePointToReal, Matrix.cons_val] at h <;>
    norm_num at h <;> decide

/-- A small integral regular height realizing the recorded dual
triangulation. -/
def deltaTriangulationHeight : DeltaVertex → ℤ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 0

noncomputable def deltaConeHeightSupport
    (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint) : ℝ :=
  match k with
  | 0 => 3 * x 1 / 4 + x 2 / 2 + x 3
  | 1 => x 2 / 2 + x 3
  | 2 => 3 * x 1 / 4 - x 2 / 4 + x 3
  | 3 => x 1 / 4
  | 4 => 0
  | 5 => x 1 / 4 - x 2 / 4
  | 6 => x 0 + 5 * x 1 / 4 + x 2 + 3 * x 3 / 2
  | 7 => x 0 + 5 * x 1 / 4 + x 2 / 4 + 3 * x 3 / 2
  | 8 => x 0 + x 1 / 2 + x 2 + 3 * x 3 / 2

noncomputable def deltaConeHeightSupportLinearMap
    (k : DeltaTriangulationConeIndex) : GlobalRealPoint →ₗ[ℝ] ℝ where
  toFun := deltaConeHeightSupport k
  map_add' := by
    intro x y
    fin_cases k <;> simp [deltaConeHeightSupport] <;> ring
  map_smul' := by
    intro a x
    fin_cases k <;> simp [deltaConeHeightSupport] <;> ring

theorem deltaConeHeightSupport_decompose
    (k l : DeltaTriangulationConeIndex) (x : GlobalRealPoint) :
    deltaConeHeightSupport k x =
      ∑ j, deltaTriangulationConeWeight l x j *
        deltaConeHeightSupport k
          (latticePointToReal
            (deltaVertexCoord (deltaTriangulationCone l j))) := by
  change deltaConeHeightSupportLinearMap k x = _
  calc
    deltaConeHeightSupportLinearMap k x =
        deltaConeHeightSupportLinearMap k
          (∑ j, deltaTriangulationConeWeight l x j •
            latticePointToReal
              (deltaVertexCoord (deltaTriangulationCone l j))) :=
      congrArg (deltaConeHeightSupportLinearMap k)
        (deltaTriangulationConeWeight_reconstructs l x).symm
    _ = _ := by simp [deltaConeHeightSupportLinearMap, smul_eq_mul]

theorem deltaConeHeightSupport_on_own_vertex
    (k : DeltaTriangulationConeIndex) (j : Fin 4) :
    deltaConeHeightSupport k
      (latticePointToReal
        (deltaVertexCoord (deltaTriangulationCone k j))) =
      (deltaTriangulationHeight (deltaTriangulationCone k j) : ℝ) := by
  fin_cases k <;> fin_cases j <;>
    simp [deltaConeHeightSupport, deltaTriangulationCone,
      deltaVertexCoord, deltaSupportCoord, deltaTriangulationHeight,
      latticePointToReal, Matrix.cons_val] <;> norm_num

theorem deltaConeHeightSupport_le_height
    (k : DeltaTriangulationConeIndex) (v : DeltaVertex) :
    deltaConeHeightSupport k (latticePointToReal (deltaVertexCoord v)) ≤
      (deltaTriangulationHeight v : ℝ) := by
  fin_cases k <;> fin_cases v <;>
    simp [deltaConeHeightSupport, deltaVertexCoord, deltaSupportCoord,
      deltaTriangulationHeight, latticePointToReal, Matrix.cons_val] <;>
    norm_num

theorem deltaConeHeightSupport_eq_height_vertex_mem
    (k : DeltaTriangulationConeIndex) (v : DeltaVertex)
    (h : deltaConeHeightSupport k
        (latticePointToReal (deltaVertexCoord v)) =
      (deltaTriangulationHeight v : ℝ)) :
    v ∈ deltaTriangulationConeVertices k := by
  fin_cases k <;> fin_cases v <;>
    simp [deltaConeHeightSupport, deltaVertexCoord, deltaSupportCoord,
      deltaTriangulationHeight, latticePointToReal, Matrix.cons_val] at h <;>
    norm_num at h <;> decide

theorem globalConeHeightSupport_le_of_mem
    (k l : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hx : x ∈ globalBoundarySimplex l) :
    globalConeHeightSupport k x ≤ globalConeHeightSupport l x := by
  have hcoord := (mem_globalBoundarySimplex_iff_coordinates l x).mp hx
  rw [globalConeHeightSupport_decompose k l,
    globalConeHeightSupport_decompose l l]
  apply Finset.sum_le_sum
  intro j _
  rw [globalConeHeightSupport_on_own_vertex]
  exact mul_le_mul_of_nonneg_left
    (globalConeHeightSupport_le_height k (globalTriangulationCone l j))
    (hcoord.1 j)

theorem globalConeHeightSupport_eq_of_mem_inter
    (k l : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hxk : x ∈ globalBoundarySimplex k)
    (hxl : x ∈ globalBoundarySimplex l) :
    globalConeHeightSupport k x = globalConeHeightSupport l x :=
  le_antisymm (globalConeHeightSupport_le_of_mem k l x hxl)
    (globalConeHeightSupport_le_of_mem l k x hxk)

theorem globalTriangulationConeWeight_eq_zero_of_not_mem_other
    (k l : GlobalTriangulationConeIndex) (x : GlobalRealPoint)
    (hxk : x ∈ globalBoundarySimplex k)
    (hxl : x ∈ globalBoundarySimplex l) (j : Fin 4)
    (hnot : globalTriangulationCone k j ∉
      globalTriangulationConeVertices l) :
    globalTriangulationConeWeight k x j = 0 := by
  have hkcoord := (mem_globalBoundarySimplex_iff_coordinates k x).mp hxk
  have heq := globalConeHeightSupport_eq_of_mem_inter k l x hxk hxl
  have hkdecomp := globalConeHeightSupport_decompose k k x
  simp_rw [globalConeHeightSupport_on_own_vertex] at hkdecomp
  have hldecomp := globalConeHeightSupport_decompose l k x
  let term : Fin 4 → ℝ := fun m =>
    globalTriangulationConeWeight k x m *
      ((globalFanHeight (globalTriangulationCone k m) : ℝ) -
        globalConeHeightSupport l
          (latticePointToReal
            (globalRayCoord (globalTriangulationCone k m))))
  have hterm_nonneg : ∀ m, 0 ≤ term m := by
    intro m
    exact mul_nonneg (hkcoord.1 m)
      (sub_nonneg.mpr
        (globalConeHeightSupport_le_height l
          (globalTriangulationCone k m)))
  have hsumzero : (∑ m, term m) = 0 := by
    calc
      (∑ m, term m) =
          (∑ m, globalTriangulationConeWeight k x m *
            (globalFanHeight (globalTriangulationCone k m) : ℝ)) -
          (∑ m, globalTriangulationConeWeight k x m *
            globalConeHeightSupport l
              (latticePointToReal
                (globalRayCoord (globalTriangulationCone k m)))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        simp only [term]
        ring
      _ = globalConeHeightSupport k x - globalConeHeightSupport l x := by
        rw [← hkdecomp, ← hldecomp]
      _ = 0 := sub_eq_zero.mpr heq
  have hterm_le : term j ≤ ∑ m, term m :=
    Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_univ j)
  rw [hsumzero] at hterm_le
  have hterm_zero : term j = 0 :=
    le_antisymm hterm_le (hterm_nonneg j)
  have hgap_ne :
      (globalFanHeight (globalTriangulationCone k j) : ℝ) -
        globalConeHeightSupport l
          (latticePointToReal
            (globalRayCoord (globalTriangulationCone k j))) ≠ 0 := by
    intro hgap
    apply hnot
    apply globalConeHeightSupport_eq_height_vertex_mem l
    linarith
  exact (mul_eq_zero.mp hterm_zero).resolve_right hgap_ne

noncomputable def globalBoundarySimplexCommonVertexFinset
    (k l : GlobalTriangulationConeIndex) : Finset GlobalRealPoint :=
  globalBoundarySimplexVertexFinset k ∩
    globalBoundarySimplexVertexFinset l

theorem globalRealVertex_mem_boundarySimplexVertexFinset
    (k : GlobalTriangulationConeIndex) (v : GlobalVertex)
    (hv : v ∈ globalTriangulationConeVertices k) :
    latticePointToReal (globalRayCoord v) ∈
      globalBoundarySimplexVertexFinset k := by
  rw [globalBoundarySimplexVertexFinset, Finset.mem_image]
  exact ⟨v, hv, rfl⟩

theorem globalBoundarySimplex_inter_subset_commonVertexHull
    (k l : GlobalTriangulationConeIndex) :
    globalBoundarySimplex k ∩ globalBoundarySimplex l ⊆
      convexHull ℝ
        (globalBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint) := by
  rintro x ⟨hxk, hxl⟩
  have hkcoord := (mem_globalBoundarySimplex_iff_coordinates k x).mp hxk
  have hex : ∃ j : Fin 4,
      globalTriangulationCone k j ∈ globalTriangulationConeVertices l := by
    by_contra h
    push_neg at h
    have hz : ∀ j : Fin 4,
        globalTriangulationConeWeight k x j = 0 := fun j =>
      globalTriangulationConeWeight_eq_zero_of_not_mem_other
        k l x hxk hxl j (h j)
    have hs := hkcoord.2
    simp [hz] at hs
  obtain ⟨j0, hj0⟩ := hex
  let point : Fin 4 → GlobalRealPoint := fun j =>
    if hj : globalTriangulationCone k j ∈
        globalTriangulationConeVertices l then
      latticePointToReal (globalRayCoord (globalTriangulationCone k j))
    else
      latticePointToReal (globalRayCoord (globalTriangulationCone k j0))
  apply mem_convexHull_of_exists_fintype
    (globalTriangulationConeWeight k x) point
  · exact hkcoord.1
  · exact hkcoord.2
  · intro j
    rw [Finset.mem_coe, globalBoundarySimplexCommonVertexFinset,
      Finset.mem_inter]
    dsimp [point]
    split_ifs with hj
    · exact ⟨globalRealVertex_mem_boundarySimplexVertexFinset k _
          (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩),
        globalRealVertex_mem_boundarySimplexVertexFinset l _ hj⟩
    · exact ⟨globalRealVertex_mem_boundarySimplexVertexFinset k _
          (Finset.mem_image.2 ⟨j0, Finset.mem_univ j0, rfl⟩),
        globalRealVertex_mem_boundarySimplexVertexFinset l _ hj0⟩
  · calc
      (∑ j, globalTriangulationConeWeight k x j • point j) =
          ∑ j, globalTriangulationConeWeight k x j •
            latticePointToReal
              (globalRayCoord (globalTriangulationCone k j)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : globalTriangulationCone k j ∈
            globalTriangulationConeVertices l
        · simp [point, hj]
        · have hz :=
            globalTriangulationConeWeight_eq_zero_of_not_mem_other
              k l x hxk hxl j hj
          rw [hz]
          simp
      _ = x := globalTriangulationConeWeight_reconstructs k x

/-- Any two global boundary tetrahedra meet exactly in the convex hull of
their common vertices. -/
theorem globalBoundarySimplex_pairwise_intersection
    (k l : GlobalTriangulationConeIndex) :
    globalBoundarySimplex k ∩ globalBoundarySimplex l =
      convexHull ℝ
        (globalBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint) := by
  apply Set.Subset.antisymm
    (globalBoundarySimplex_inter_subset_commonVertexHull k l)
  intro x hx
  change x ∈ convexHull ℝ
      (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
    convexHull ℝ
      (globalBoundarySimplexVertexFinset l : Set GlobalRealPoint)
  apply (convexHull_min _
    ((convex_convexHull ℝ
      (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint)).inter
    (convex_convexHull ℝ
      (globalBoundarySimplexVertexFinset l : Set GlobalRealPoint)))) hx
  intro y hy
  rw [Finset.mem_coe, globalBoundarySimplexCommonVertexFinset,
    Finset.mem_inter] at hy
  exact ⟨subset_convexHull ℝ
      (globalBoundarySimplexVertexFinset k : Set GlobalRealPoint) hy.1,
    subset_convexHull ℝ
      (globalBoundarySimplexVertexFinset l : Set GlobalRealPoint) hy.2⟩

theorem deltaConeHeightSupport_le_of_mem
    (k l : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hx : x ∈ deltaBoundarySimplex l) :
    deltaConeHeightSupport k x ≤ deltaConeHeightSupport l x := by
  have hcoord := (mem_deltaBoundarySimplex_iff_coordinates l x).mp hx
  rw [deltaConeHeightSupport_decompose k l,
    deltaConeHeightSupport_decompose l l]
  apply Finset.sum_le_sum
  intro j _
  rw [deltaConeHeightSupport_on_own_vertex]
  exact mul_le_mul_of_nonneg_left
    (deltaConeHeightSupport_le_height k (deltaTriangulationCone l j))
    (hcoord.1 j)

theorem deltaConeHeightSupport_eq_of_mem_inter
    (k l : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hxk : x ∈ deltaBoundarySimplex k)
    (hxl : x ∈ deltaBoundarySimplex l) :
    deltaConeHeightSupport k x = deltaConeHeightSupport l x :=
  le_antisymm (deltaConeHeightSupport_le_of_mem k l x hxl)
    (deltaConeHeightSupport_le_of_mem l k x hxk)

theorem deltaTriangulationConeWeight_eq_zero_of_not_mem_other
    (k l : DeltaTriangulationConeIndex) (x : GlobalRealPoint)
    (hxk : x ∈ deltaBoundarySimplex k)
    (hxl : x ∈ deltaBoundarySimplex l) (j : Fin 4)
    (hnot : deltaTriangulationCone k j ∉
      deltaTriangulationConeVertices l) :
    deltaTriangulationConeWeight k x j = 0 := by
  have hkcoord := (mem_deltaBoundarySimplex_iff_coordinates k x).mp hxk
  have heq := deltaConeHeightSupport_eq_of_mem_inter k l x hxk hxl
  have hkdecomp := deltaConeHeightSupport_decompose k k x
  simp_rw [deltaConeHeightSupport_on_own_vertex] at hkdecomp
  have hldecomp := deltaConeHeightSupport_decompose l k x
  let term : Fin 4 → ℝ := fun m =>
    deltaTriangulationConeWeight k x m *
      ((deltaTriangulationHeight (deltaTriangulationCone k m) : ℝ) -
        deltaConeHeightSupport l
          (latticePointToReal
            (deltaVertexCoord (deltaTriangulationCone k m))))
  have hterm_nonneg : ∀ m, 0 ≤ term m := by
    intro m
    exact mul_nonneg (hkcoord.1 m)
      (sub_nonneg.mpr
        (deltaConeHeightSupport_le_height l
          (deltaTriangulationCone k m)))
  have hsumzero : (∑ m, term m) = 0 := by
    calc
      (∑ m, term m) =
          (∑ m, deltaTriangulationConeWeight k x m *
            (deltaTriangulationHeight (deltaTriangulationCone k m) : ℝ)) -
          (∑ m, deltaTriangulationConeWeight k x m *
            deltaConeHeightSupport l
              (latticePointToReal
                (deltaVertexCoord (deltaTriangulationCone k m)))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        simp only [term]
        ring
      _ = deltaConeHeightSupport k x - deltaConeHeightSupport l x := by
        rw [← hkdecomp, ← hldecomp]
      _ = 0 := sub_eq_zero.mpr heq
  have hterm_le : term j ≤ ∑ m, term m :=
    Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_univ j)
  rw [hsumzero] at hterm_le
  have hterm_zero : term j = 0 :=
    le_antisymm hterm_le (hterm_nonneg j)
  have hgap_ne :
      (deltaTriangulationHeight (deltaTriangulationCone k j) : ℝ) -
        deltaConeHeightSupport l
          (latticePointToReal
            (deltaVertexCoord (deltaTriangulationCone k j))) ≠ 0 := by
    intro hgap
    apply hnot
    apply deltaConeHeightSupport_eq_height_vertex_mem l
    linarith
  exact (mul_eq_zero.mp hterm_zero).resolve_right hgap_ne

noncomputable def deltaBoundarySimplexCommonVertexFinset
    (k l : DeltaTriangulationConeIndex) : Finset GlobalRealPoint :=
  deltaBoundarySimplexVertexFinset k ∩
    deltaBoundarySimplexVertexFinset l

/-- Combinatorial incidence matrix for the global boundary tetrahedra.
The `(k,l)` entry is the number of lattice vertices shared by the two
tetrahedra, before embedding the lattice in the ambient real space. -/
def globalBoundaryCommonVertexCountMatrix : List (List ℕ) :=
  List.ofFn fun k : GlobalTriangulationConeIndex =>
    List.ofFn fun l : GlobalTriangulationConeIndex =>
      ((globalTriangulationConeVertices k) ∩
        (globalTriangulationConeVertices l)).card

/-- Combinatorial incidence matrix for the dual boundary tetrahedra. -/
def deltaBoundaryCommonVertexCountMatrix : List (List ℕ) :=
  List.ofFn fun k : DeltaTriangulationConeIndex =>
    List.ofFn fun l : DeltaTriangulationConeIndex =>
      ((deltaTriangulationConeVertices k) ∩
        (deltaTriangulationConeVertices l)).card

theorem globalBoundaryCommonVertexCountMatrix_exact :
    globalBoundaryCommonVertexCountMatrix =
      [[4, 3, 2, 1, 3, 2, 3, 2, 3, 2, 1],
       [3, 4, 3, 2, 3, 2, 3, 2, 2, 1, 1],
       [2, 3, 4, 3, 2, 3, 2, 2, 3, 2, 2],
       [1, 2, 3, 4, 1, 2, 2, 3, 2, 3, 3],
       [3, 3, 2, 1, 4, 3, 3, 2, 2, 1, 2],
       [2, 2, 3, 2, 3, 4, 2, 2, 3, 2, 3],
       [3, 3, 2, 2, 3, 2, 4, 3, 2, 2, 2],
       [2, 2, 2, 3, 2, 2, 3, 4, 2, 3, 3],
       [3, 2, 3, 2, 2, 3, 2, 2, 4, 3, 2],
       [2, 1, 2, 3, 1, 2, 2, 3, 3, 4, 3],
       [1, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4]] := by
  decide

theorem deltaBoundaryCommonVertexCountMatrix_exact :
    deltaBoundaryCommonVertexCountMatrix =
      [[4, 3, 3, 3, 2, 2, 3, 2, 2],
       [3, 4, 3, 2, 3, 2, 2, 2, 3],
       [3, 3, 4, 2, 2, 3, 2, 3, 2],
       [3, 2, 2, 4, 3, 3, 3, 2, 2],
       [2, 3, 2, 3, 4, 3, 2, 2, 3],
       [2, 2, 3, 3, 3, 4, 2, 3, 2],
       [3, 2, 2, 3, 2, 2, 4, 3, 3],
       [2, 2, 3, 2, 2, 3, 3, 4, 3],
       [2, 3, 2, 2, 3, 2, 3, 3, 4]] := by
  decide

theorem globalBoundarySimplexCommonVertexFinset_eq_image_inter
    (k l : GlobalTriangulationConeIndex) :
    globalBoundarySimplexCommonVertexFinset k l =
      ((globalTriangulationConeVertices k) ∩
        (globalTriangulationConeVertices l)).image (fun v =>
          latticePointToReal (globalRayCoord v)) := by
  rw [globalBoundarySimplexCommonVertexFinset,
    globalBoundarySimplexVertexFinset,
    globalBoundarySimplexVertexFinset,
    Finset.image_inter]
  exact Function.Injective.comp latticePointToReal_injective
    globalRayCoord_injective

theorem deltaBoundarySimplexCommonVertexFinset_eq_image_inter
    (k l : DeltaTriangulationConeIndex) :
    deltaBoundarySimplexCommonVertexFinset k l =
      ((deltaTriangulationConeVertices k) ∩
        (deltaTriangulationConeVertices l)).image (fun f =>
          latticePointToReal (deltaVertexCoord f)) := by
  rw [deltaBoundarySimplexCommonVertexFinset,
    deltaBoundarySimplexVertexFinset,
    deltaBoundarySimplexVertexFinset,
    Finset.image_inter]
  exact Function.Injective.comp latticePointToReal_injective
    deltaVertexCoord_injective

theorem globalBoundarySimplexCommonVertexFinset_card
    (k l : GlobalTriangulationConeIndex) :
    (globalBoundarySimplexCommonVertexFinset k l).card =
      ((globalTriangulationConeVertices k) ∩
        (globalTriangulationConeVertices l)).card := by
  rw [globalBoundarySimplexCommonVertexFinset_eq_image_inter,
    Finset.card_image_of_injective]
  exact Function.Injective.comp latticePointToReal_injective
    globalRayCoord_injective

theorem deltaBoundarySimplexCommonVertexFinset_card
    (k l : DeltaTriangulationConeIndex) :
    (deltaBoundarySimplexCommonVertexFinset k l).card =
      ((deltaTriangulationConeVertices k) ∩
        (deltaTriangulationConeVertices l)).card := by
  rw [deltaBoundarySimplexCommonVertexFinset_eq_image_inter,
    Finset.card_image_of_injective]
  exact Function.Injective.comp latticePointToReal_injective
    deltaVertexCoord_injective

/-- Distinct global tetrahedra share a proper face (at most three
vertices), while every tetrahedron has four distinct combinatorial
vertices. -/
theorem globalBoundaryCommonVertexCount_self
    (k : GlobalTriangulationConeIndex) :
    ((globalTriangulationConeVertices k) ∩
      (globalTriangulationConeVertices k)).card = 4 := by
  fin_cases k <;> decide

theorem globalBoundaryCommonVertexCount_lt_self
    (k l : GlobalTriangulationConeIndex) (hkl : k ≠ l) :
    ((globalTriangulationConeVertices k) ∩
      (globalTriangulationConeVertices l)).card < 4 := by
  fin_cases k <;> fin_cases l <;> simp_all <;> decide

theorem deltaBoundaryCommonVertexCount_self
    (k : DeltaTriangulationConeIndex) :
    ((deltaTriangulationConeVertices k) ∩
      (deltaTriangulationConeVertices k)).card = 4 := by
  fin_cases k <;> decide

theorem deltaBoundaryCommonVertexCount_lt_self
    (k l : DeltaTriangulationConeIndex) (hkl : k ≠ l) :
    ((deltaTriangulationConeVertices k) ∩
      (deltaTriangulationConeVertices l)).card < 4 := by
  fin_cases k <;> fin_cases l <;> simp_all <;> decide

theorem deltaRealVertex_mem_boundarySimplexVertexFinset
    (k : DeltaTriangulationConeIndex) (v : DeltaVertex)
    (hv : v ∈ deltaTriangulationConeVertices k) :
    latticePointToReal (deltaVertexCoord v) ∈
      deltaBoundarySimplexVertexFinset k := by
  rw [deltaBoundarySimplexVertexFinset, Finset.mem_image]
  exact ⟨v, hv, rfl⟩

theorem deltaBoundarySimplex_inter_subset_commonVertexHull
    (k l : DeltaTriangulationConeIndex) :
    deltaBoundarySimplex k ∩ deltaBoundarySimplex l ⊆
      convexHull ℝ
        (deltaBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint) := by
  rintro x ⟨hxk, hxl⟩
  have hkcoord := (mem_deltaBoundarySimplex_iff_coordinates k x).mp hxk
  have hex : ∃ j : Fin 4,
      deltaTriangulationCone k j ∈ deltaTriangulationConeVertices l := by
    by_contra h
    push_neg at h
    have hz : ∀ j : Fin 4,
        deltaTriangulationConeWeight k x j = 0 := fun j =>
      deltaTriangulationConeWeight_eq_zero_of_not_mem_other
        k l x hxk hxl j (h j)
    have hs := hkcoord.2
    simp [hz] at hs
  obtain ⟨j0, hj0⟩ := hex
  let point : Fin 4 → GlobalRealPoint := fun j =>
    if hj : deltaTriangulationCone k j ∈
        deltaTriangulationConeVertices l then
      latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j))
    else
      latticePointToReal (deltaVertexCoord (deltaTriangulationCone k j0))
  apply mem_convexHull_of_exists_fintype
    (deltaTriangulationConeWeight k x) point
  · exact hkcoord.1
  · exact hkcoord.2
  · intro j
    rw [Finset.mem_coe, deltaBoundarySimplexCommonVertexFinset,
      Finset.mem_inter]
    dsimp [point]
    split_ifs with hj
    · exact ⟨deltaRealVertex_mem_boundarySimplexVertexFinset k _
          (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩),
        deltaRealVertex_mem_boundarySimplexVertexFinset l _ hj⟩
    · exact ⟨deltaRealVertex_mem_boundarySimplexVertexFinset k _
          (Finset.mem_image.2 ⟨j0, Finset.mem_univ j0, rfl⟩),
        deltaRealVertex_mem_boundarySimplexVertexFinset l _ hj0⟩
  · calc
      (∑ j, deltaTriangulationConeWeight k x j • point j) =
          ∑ j, deltaTriangulationConeWeight k x j •
            latticePointToReal
              (deltaVertexCoord (deltaTriangulationCone k j)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : deltaTriangulationCone k j ∈
            deltaTriangulationConeVertices l
        · simp [point, hj]
        · have hz :=
            deltaTriangulationConeWeight_eq_zero_of_not_mem_other
              k l x hxk hxl j hj
          rw [hz]
          simp
      _ = x := deltaTriangulationConeWeight_reconstructs k x

/-- Any two dual boundary tetrahedra meet exactly in the convex hull of
their common vertices. -/
theorem deltaBoundarySimplex_pairwise_intersection
    (k l : DeltaTriangulationConeIndex) :
    deltaBoundarySimplex k ∩ deltaBoundarySimplex l =
      convexHull ℝ
        (deltaBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint) := by
  apply Set.Subset.antisymm
    (deltaBoundarySimplex_inter_subset_commonVertexHull k l)
  intro x hx
  change x ∈ convexHull ℝ
      (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) ∩
    convexHull ℝ
      (deltaBoundarySimplexVertexFinset l : Set GlobalRealPoint)
  apply (convexHull_min _
    ((convex_convexHull ℝ
      (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint)).inter
    (convex_convexHull ℝ
      (deltaBoundarySimplexVertexFinset l : Set GlobalRealPoint)))) hx
  intro y hy
  rw [Finset.mem_coe, deltaBoundarySimplexCommonVertexFinset,
    Finset.mem_inter] at hy
  exact ⟨subset_convexHull ℝ
      (deltaBoundarySimplexVertexFinset k : Set GlobalRealPoint) hy.1,
    subset_convexHull ℝ
      (deltaBoundarySimplexVertexFinset l : Set GlobalRealPoint) hy.2⟩

theorem globalConeHeightSupport_eq_height_iff_mem
    (k : GlobalTriangulationConeIndex) (v : GlobalVertex) :
    globalConeHeightSupport k (latticePointToReal (globalRayCoord v)) =
        (globalFanHeight v : ℝ) ↔
      v ∈ globalTriangulationConeVertices k := by
  constructor
  · exact globalConeHeightSupport_eq_height_vertex_mem k v
  · intro hv
    rw [globalTriangulationConeVertices, Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    exact globalConeHeightSupport_on_own_vertex k j

theorem deltaConeHeightSupport_eq_height_iff_mem
    (k : DeltaTriangulationConeIndex) (v : DeltaVertex) :
    deltaConeHeightSupport k (latticePointToReal (deltaVertexCoord v)) =
        (deltaTriangulationHeight v : ℝ) ↔
      v ∈ deltaTriangulationConeVertices k := by
  constructor
  · exact deltaConeHeightSupport_eq_height_vertex_mem k v
  · intro hv
    rw [deltaTriangulationConeVertices, Finset.mem_image] at hv
    rcases hv with ⟨j, _, rfl⟩
    exact deltaConeHeightSupport_on_own_vertex k j

theorem globalConeHeightSupport_lt_height_iff_not_mem
    (k : GlobalTriangulationConeIndex) (v : GlobalVertex) :
    globalConeHeightSupport k (latticePointToReal (globalRayCoord v)) <
        (globalFanHeight v : ℝ) ↔
      v ∉ globalTriangulationConeVertices k := by
  constructor
  · intro hlt hv
    have heq := (globalConeHeightSupport_eq_height_iff_mem k v).2 hv
    linarith
  · intro hnot
    have hle := globalConeHeightSupport_le_height k v
    exact lt_of_le_of_ne hle fun heq =>
      hnot ((globalConeHeightSupport_eq_height_iff_mem k v).1 heq)

theorem deltaConeHeightSupport_lt_height_iff_not_mem
    (k : DeltaTriangulationConeIndex) (v : DeltaVertex) :
    deltaConeHeightSupport k (latticePointToReal (deltaVertexCoord v)) <
        (deltaTriangulationHeight v : ℝ) ↔
      v ∉ deltaTriangulationConeVertices k := by
  constructor
  · intro hlt hv
    have heq := (deltaConeHeightSupport_eq_height_iff_mem k v).2 hv
    linarith
  · intro hnot
    have hle := deltaConeHeightSupport_le_height k v
    exact lt_of_le_of_ne hle fun heq =>
      hnot ((deltaConeHeightSupport_eq_height_iff_mem k v).1 heq)

def polarRealBoundary : Set GlobalRealPoint :=
  ⋃ f : DeltaVertex, polarRealFacet f

def deltaRealBoundary : Set GlobalRealPoint :=
  ⋃ v : GlobalVertex, deltaRealFacet v

def globalBoundaryTriangulationRegion : Set GlobalRealPoint :=
  ⋃ k : GlobalTriangulationConeIndex, globalBoundarySimplex k

def deltaBoundaryTriangulationRegion : Set GlobalRealPoint :=
  ⋃ k : DeltaTriangulationConeIndex, deltaBoundarySimplex k

theorem polarRealBoundary_eq_globalBoundaryTriangulationRegion :
    polarRealBoundary = globalBoundaryTriangulationRegion := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [polarRealBoundary] at hx
    rcases Set.mem_iUnion.mp hx with ⟨f, hx⟩
    rw [polarRealFacet_eq_triangulationRegion] at hx
    rw [polarFacetTriangulationRegion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    rw [globalBoundaryTriangulationRegion]
    exact Set.mem_iUnion.2 ⟨k, hx⟩
  · intro x hx
    rw [globalBoundaryTriangulationRegion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
    rw [polarRealBoundary]
    exact Set.mem_iUnion.2
      ⟨globalTriangulationConeFacet k,
        globalBoundarySimplex_subset_polarRealFacet k _ rfl hx⟩

theorem deltaRealBoundary_eq_deltaBoundaryTriangulationRegion :
    deltaRealBoundary = deltaBoundaryTriangulationRegion := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [deltaRealBoundary] at hx
    rcases Set.mem_iUnion.mp hx with ⟨v, hx⟩
    rw [deltaRealFacet_eq_triangulationRegion] at hx
    rw [deltaFacetTriangulationRegion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hx⟩
    rw [deltaBoundaryTriangulationRegion]
    exact Set.mem_iUnion.2 ⟨k, hx⟩
  · intro x hx
    rw [deltaBoundaryTriangulationRegion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
    rw [deltaRealBoundary]
    exact Set.mem_iUnion.2
      ⟨deltaTriangulationConeFacet k,
        deltaBoundarySimplex_subset_deltaRealFacet k _ rfl hx⟩

def globalBoundaryTriangulationDeterminants : List ℤ :=
  List.ofFn fun k : GlobalTriangulationConeIndex =>
    (globalConeMatrix (globalTriangulationCone k)).det

def deltaBoundaryTriangulationDeterminants : List ℤ :=
  List.ofFn fun k : DeltaTriangulationConeIndex =>
    (deltaVertexConeMatrix (deltaTriangulationCone k)).det

theorem globalBoundaryTriangulationDeterminants_exact :
    globalBoundaryTriangulationDeterminants =
      [2, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1] := by
  decide

theorem deltaBoundaryTriangulationDeterminants_exact :
    deltaBoundaryTriangulationDeterminants =
      [32, -32, -32, 32, 32, -32, -64, 64, 64] := by
  decide

theorem globalTriangulationCone_determinant_ne_zero
    (k : GlobalTriangulationConeIndex) :
    (globalConeMatrix (globalTriangulationCone k)).det ≠ 0 := by
  fin_cases k <;> decide

theorem deltaTriangulationCone_determinant_ne_zero
    (k : DeltaTriangulationConeIndex) :
    (deltaVertexConeMatrix (deltaTriangulationCone k)).det ≠ 0 := by
  fin_cases k <;> decide

/-- Fully internal geometric certificate for the two regular boundary
triangulations.  This deliberately does not assert unimodularity or the
manuscript-level MPCP identification. -/
structure E11RegularBoundaryTriangulationsCertificate : Prop where
  globalBarycentricMembership :
    ∀ (k : GlobalTriangulationConeIndex) (x : GlobalRealPoint),
      x ∈ globalBoundarySimplex k ↔
        (∀ j : Fin 4, 0 ≤ globalTriangulationConeWeight k x j) ∧
          (∑ j, globalTriangulationConeWeight k x j) = 1
  deltaBarycentricMembership :
    ∀ (k : DeltaTriangulationConeIndex) (x : GlobalRealPoint),
      x ∈ deltaBoundarySimplex k ↔
        (∀ j : Fin 4, 0 ≤ deltaTriangulationConeWeight k x j) ∧
          (∑ j, deltaTriangulationConeWeight k x j) = 1
  globalRegularCells : ∀ (k : GlobalTriangulationConeIndex) (v : GlobalVertex),
    globalConeHeightSupport k (latticePointToReal (globalRayCoord v)) =
        (globalFanHeight v : ℝ) ↔
      v ∈ globalTriangulationConeVertices k
  deltaRegularCells : ∀ (k : DeltaTriangulationConeIndex) (v : DeltaVertex),
    deltaConeHeightSupport k (latticePointToReal (deltaVertexCoord v)) =
        (deltaTriangulationHeight v : ℝ) ↔
      v ∈ deltaTriangulationConeVertices k
  globalNondegenerate : ∀ k : GlobalTriangulationConeIndex,
    (globalConeMatrix (globalTriangulationCone k)).det ≠ 0
  deltaNondegenerate : ∀ k : DeltaTriangulationConeIndex,
    (deltaVertexConeMatrix (deltaTriangulationCone k)).det ≠ 0
  globalDeterminantProfile : globalBoundaryTriangulationDeterminants =
    [2, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1]
  deltaDeterminantProfile : deltaBoundaryTriangulationDeterminants =
    [32, -32, -32, 32, 32, -32, -64, 64, 64]
  globalCommonVertexCountProfile :
    globalBoundaryCommonVertexCountMatrix =
      [[4, 3, 2, 1, 3, 2, 3, 2, 3, 2, 1],
       [3, 4, 3, 2, 3, 2, 3, 2, 2, 1, 1],
       [2, 3, 4, 3, 2, 3, 2, 2, 3, 2, 2],
       [1, 2, 3, 4, 1, 2, 2, 3, 2, 3, 3],
       [3, 3, 2, 1, 4, 3, 3, 2, 2, 1, 2],
       [2, 2, 3, 2, 3, 4, 2, 2, 3, 2, 3],
       [3, 3, 2, 2, 3, 2, 4, 3, 2, 2, 2],
       [2, 2, 2, 3, 2, 2, 3, 4, 2, 3, 3],
       [3, 2, 3, 2, 2, 3, 2, 2, 4, 3, 2],
       [2, 1, 2, 3, 1, 2, 2, 3, 3, 4, 3],
       [1, 1, 2, 3, 2, 3, 2, 3, 2, 3, 4]]
  deltaCommonVertexCountProfile :
    deltaBoundaryCommonVertexCountMatrix =
      [[4, 3, 3, 3, 2, 2, 3, 2, 2],
       [3, 4, 3, 2, 3, 2, 2, 2, 3],
       [3, 3, 4, 2, 2, 3, 2, 3, 2],
       [3, 2, 2, 4, 3, 3, 3, 2, 2],
       [2, 3, 2, 3, 4, 3, 2, 2, 3],
       [2, 2, 3, 3, 3, 4, 2, 3, 2],
       [3, 2, 2, 3, 2, 2, 4, 3, 3],
       [2, 2, 3, 2, 2, 3, 3, 4, 3],
       [2, 3, 2, 2, 3, 2, 3, 3, 4]]
  globalCommonVertexEmbeddingPreservesCount :
    ∀ k l : GlobalTriangulationConeIndex,
      (globalBoundarySimplexCommonVertexFinset k l).card =
        ((globalTriangulationConeVertices k) ∩
          (globalTriangulationConeVertices l)).card
  deltaCommonVertexEmbeddingPreservesCount :
    ∀ k l : DeltaTriangulationConeIndex,
      (deltaBoundarySimplexCommonVertexFinset k l).card =
        ((deltaTriangulationConeVertices k) ∩
          (deltaTriangulationConeVertices l)).card
  globalPairwiseFaces : ∀ k l : GlobalTriangulationConeIndex,
    globalBoundarySimplex k ∩ globalBoundarySimplex l =
      convexHull ℝ
        (globalBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint)
  deltaPairwiseFaces : ∀ k l : DeltaTriangulationConeIndex,
    deltaBoundarySimplex k ∩ deltaBoundarySimplex l =
      convexHull ℝ
        (deltaBoundarySimplexCommonVertexFinset k l : Set GlobalRealPoint)
  globalFacetCoverage : ∀ f : DeltaVertex,
    polarRealFacet f = polarFacetTriangulationRegion f
  deltaFacetCoverage : ∀ v : GlobalVertex,
    deltaRealFacet v = deltaFacetTriangulationRegion v
  globalBoundaryCoverage :
    polarRealBoundary = globalBoundaryTriangulationRegion
  deltaBoundaryCoverage :
    deltaRealBoundary = deltaBoundaryTriangulationRegion

theorem e11RegularBoundaryTriangulationsCertificate :
    E11RegularBoundaryTriangulationsCertificate where
  globalBarycentricMembership := mem_globalBoundarySimplex_iff_coordinates
  deltaBarycentricMembership := mem_deltaBoundarySimplex_iff_coordinates
  globalRegularCells := globalConeHeightSupport_eq_height_iff_mem
  deltaRegularCells := deltaConeHeightSupport_eq_height_iff_mem
  globalNondegenerate := globalTriangulationCone_determinant_ne_zero
  deltaNondegenerate := deltaTriangulationCone_determinant_ne_zero
  globalDeterminantProfile :=
    globalBoundaryTriangulationDeterminants_exact
  deltaDeterminantProfile :=
    deltaBoundaryTriangulationDeterminants_exact
  globalCommonVertexCountProfile :=
    globalBoundaryCommonVertexCountMatrix_exact
  deltaCommonVertexCountProfile :=
    deltaBoundaryCommonVertexCountMatrix_exact
  globalCommonVertexEmbeddingPreservesCount :=
    globalBoundarySimplexCommonVertexFinset_card
  deltaCommonVertexEmbeddingPreservesCount :=
    deltaBoundarySimplexCommonVertexFinset_card
  globalPairwiseFaces := globalBoundarySimplex_pairwise_intersection
  deltaPairwiseFaces := deltaBoundarySimplex_pairwise_intersection
  globalFacetCoverage := polarRealFacet_eq_triangulationRegion
  deltaFacetCoverage := deltaRealFacet_eq_triangulationRegion
  globalBoundaryCoverage :=
    polarRealBoundary_eq_globalBoundaryTriangulationRegion
  deltaBoundaryCoverage :=
    deltaRealBoundary_eq_deltaBoundaryTriangulationRegion

end E11Paper1

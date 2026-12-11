module

public import E11Paper1.GlobalFan
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

namespace E11Paper1

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev GlobalLatticePoint := Fin 4 → ℤ
abbrev GlobalRealPoint := Fin 4 → ℝ

def latticePointToReal (m : GlobalLatticePoint) : GlobalRealPoint :=
  fun i => (m i : ℝ)

theorem latticePointToReal_injective : Function.Injective latticePointToReal := by
  intro m n hmn
  funext i
  have hi := congrFun hmn i
  change (m i : ℝ) = (n i : ℝ) at hi
  exact_mod_cast hi

def globalPairing (m n : GlobalLatticePoint) : ℤ :=
  m 0 * n 0 + m 1 * n 1 + m 2 * n 2 + m 3 * n 3

/-- Real extension of the integral lattice pairing, used to certify actual
polytope vertices rather than only integral solutions of the halfspaces. -/
def globalRealPairing (x : GlobalRealPoint) (n : GlobalLatticePoint) : ℝ :=
  x 0 * n 0 + x 1 * n 1 + x 2 * n 2 + x 3 * n 3

/-- Polar region of a finite integral vertex family, with the sign convention
used by Batyrev: every pairing is at least `-1`. -/
def finitePolarRegion {ι : Type*}
    (vertices : ι → GlobalLatticePoint) : Set GlobalRealPoint :=
  {x | ∀ i, -1 ≤ globalRealPairing x (vertices i)}

theorem finitePolarRegion_convex {ι : Type*}
    (vertices : ι → GlobalLatticePoint) :
    Convex ℝ (finitePolarRegion vertices) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp [globalRealPairing] at hxi hyi ⊢
  nlinarith

def InOpenCoordinateCube (ε : ℝ) (x : GlobalRealPoint) : Prop :=
  ∀ i : Fin 4, |x i| < ε

def globalRealRayPairing (x : GlobalRealPoint) : GlobalVertex → ℝ
  | 0 => x 0
  | 1 => x 0 + x 1
  | 2 => x 0 + x 2
  | 3 => x 0 + x 1 + x 2 + 2 * x 3
  | 4 => -x 0 - x 1 - x 2 - x 3
  | 5 => -x 0 - x 1 - x 3
  | 6 => -x 0 - x 2 - x 3

theorem globalRealRayPairing_eq_globalRealPairing
    (x : GlobalRealPoint) (v : GlobalVertex) :
    globalRealRayPairing x v = globalRealPairing x (globalRayCoord v) := by
  fin_cases v <;>
    simp [globalRealRayPairing, globalRealPairing, globalRayCoord] <;> ring

/-- Real half-space realization of the anticanonical polytope `Delta`. -/
def InAnticanonicalDeltaReal (x : GlobalRealPoint) : Prop :=
  ∀ v : GlobalVertex, -1 ≤ globalRealPairing x (globalRayCoord v)

theorem inAnticanonicalDeltaReal_iff_mem_finitePolarRays
    (x : GlobalRealPoint) :
    InAnticanonicalDeltaReal x ↔
      x ∈ finitePolarRegion globalRayCoord := by
  rfl

theorem inAnticanonicalDeltaReal_iff_rayFormulas
    (x : GlobalRealPoint) :
    InAnticanonicalDeltaReal x ↔
      ∀ v : GlobalVertex, -1 ≤ globalRealRayPairing x v := by
  simp [InAnticanonicalDeltaReal,
    globalRealRayPairing_eq_globalRealPairing]

theorem anticanonicalDeltaReal_coordinate_bounds
    (x : GlobalRealPoint) (h : InAnticanonicalDeltaReal x) :
    -1 ≤ x 0 ∧ x 0 ≤ 3 ∧
    -4 ≤ x 1 ∧ x 1 ≤ 4 ∧
    -4 ≤ x 2 ∧ x 2 ≤ 4 ∧
    -2 ≤ x 3 ∧ x 3 ≤ 2 := by
  rw [inAnticanonicalDeltaReal_iff_rayFormulas] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  norm_num [globalRealRayPairing] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- A concrete open neighborhood of the origin contained in `Delta`. -/
theorem deltaReal_contains_open_coordinate_cube
    (x : GlobalRealPoint)
    (h : InOpenCoordinateCube (1 / 8) x) :
    InAnticanonicalDeltaReal x := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [InOpenCoordinateCube, abs_lt] at h0 h1 h2 h3
  rw [inAnticanonicalDeltaReal_iff_rayFormulas]
  intro v
  fin_cases v <;> norm_num [globalRealRayPairing] <;> linarith

theorem globalRealPairing_latticePointToReal
    (m n : GlobalLatticePoint) :
    globalRealPairing (latticePointToReal m) n = globalPairing m n := by
  simp [globalRealPairing, latticePointToReal, globalPairing]

def globalRayPairing (m : GlobalLatticePoint) : GlobalVertex → ℤ
  | 0 => m 0
  | 1 => m 0 + m 1
  | 2 => m 0 + m 2
  | 3 => m 0 + m 1 + m 2 + 2 * m 3
  | 4 => -m 0 - m 1 - m 2 - m 3
  | 5 => -m 0 - m 1 - m 3
  | 6 => -m 0 - m 2 - m 3

theorem globalRayPairing_eq_globalPairing
    (m : GlobalLatticePoint) (v : GlobalVertex) :
    globalRayPairing m v = globalPairing m (globalRayCoord v) := by
  fin_cases v <;> simp [globalRayPairing, globalPairing, globalRayCoord] <;> ring

theorem globalRayCoord_injective : Function.Injective globalRayCoord := by
  decide

/-- The seven polar inequalities defining the anticanonical Newton
polytope `Delta`. -/
def InAnticanonicalDelta (m : GlobalLatticePoint) : Prop :=
  ∀ v : GlobalVertex, -1 ≤ globalRayPairing m v

theorem inAnticanonicalDelta_iff_pairing_globalRays
    (m : GlobalLatticePoint) :
    InAnticanonicalDelta m ↔
      ∀ v : GlobalVertex, -1 ≤ globalPairing m (globalRayCoord v) := by
  simp [InAnticanonicalDelta, globalRayPairing_eq_globalPairing]

theorem delta_origin_is_strictly_interior :
    ∀ v : GlobalVertex, -1 < globalRayPairing ![0, 0, 0, 0] v := by
  decide

instance (m : GlobalLatticePoint) : Decidable (InAnticanonicalDelta m) :=
  by unfold InAnticanonicalDelta; infer_instance

/-- Every lattice point satisfying the seven polar inequalities lies in the
finite box used by the exact enumeration. -/
theorem anticanonicalDelta_coordinate_bounds
    (m : GlobalLatticePoint) (h : InAnticanonicalDelta m) :
    -1 ≤ m 0 ∧ m 0 ≤ 3 ∧
    -4 ≤ m 1 ∧ m 1 ≤ 4 ∧
    -4 ≤ m 2 ∧ m 2 ≤ 4 ∧
    -2 ≤ m 3 ∧ m 3 ≤ 2 := by
  have h0 := h (0 : GlobalVertex)
  have h1 := h (1 : GlobalVertex)
  have h2 := h (2 : GlobalVertex)
  have h3 := h (3 : GlobalVertex)
  have h4 := h (4 : GlobalVertex)
  have h5 := h (5 : GlobalVertex)
  have h6 := h (6 : GlobalVertex)
  norm_num [globalRayPairing] at h0 h1 h2 h3 h4 h5 h6
  omega

structure DeltaBoxIndex where
  c0 : Fin 5
  c1 : Fin 9
  c2 : Fin 9
  c3 : Fin 5
deriving DecidableEq, Fintype

def deltaBoxPoint (i : DeltaBoxIndex) : GlobalLatticePoint :=
  ![(i.c0 : ℤ) - 1, (i.c1 : ℤ) - 4,
    (i.c2 : ℤ) - 4, (i.c3 : ℤ) - 2]

/-- All lattice points of `Delta`, enumerated inside the certified bounding
box. -/
def anticanonicalDeltaLatticePoints : Finset DeltaBoxIndex :=
  Finset.univ.filter fun i => InAnticanonicalDelta (deltaBoxPoint i)

theorem anticanonicalDelta_latticePoint_count :
    anticanonicalDeltaLatticePoints.card = 81 := by
  decide

def InDeltaFacetInterior (v : GlobalVertex) (m : GlobalLatticePoint) : Prop :=
  globalRayPairing m v = -1 ∧
    ∀ w : GlobalVertex, w ≠ v →
      -1 < globalRayPairing m w

instance (v : GlobalVertex) (m : GlobalLatticePoint) :
    Decidable (InDeltaFacetInterior v m) := by
  unfold InDeltaFacetInterior
  infer_instance

def deltaFacetInteriorLatticePoints (v : GlobalVertex) :
    Finset DeltaBoxIndex :=
  Finset.univ.filter fun i => InDeltaFacetInterior v (deltaBoxPoint i)

def deltaFacetInteriorCounts : List ℕ :=
  List.ofFn fun v : GlobalVertex => (deltaFacetInteriorLatticePoints v).card

theorem deltaFacetInteriorCounts_exact :
    deltaFacetInteriorCounts = [0, 0, 0, 4, 1, 1, 1] := by
  decide

theorem deltaFacetInteriorCount_sum :
    deltaFacetInteriorCounts.sum = 7 := by
  rw [deltaFacetInteriorCounts_exact]
  decide

/-- An integral half-space presentation of the polar polytope `P`.  The
seven inequalities are the exact primitive supporting hyperplanes of the
convex hull of the seven global rays. -/
def polarFacetPairing (n : GlobalLatticePoint) : GlobalVertex → ℤ
  | 0 => n 0
  | 1 => -3 * n 0 + 2 * n 3
  | 2 => n 0 - 2 * n 1
  | 3 => n 0 - 4 * n 1 + 2 * n 3
  | 4 => n 0 - 2 * n 3
  | 5 => n 0 - 4 * n 2 + 2 * n 3
  | 6 => -3 * n 0 + 4 * n 1 + 4 * n 2 - 2 * n 3

/-- The seven integral support normals occurring in the chosen half-space
presentation of `P`.  The normal with index `2` is redundant; the six actual
vertex coordinates of `Delta` are separated below. -/
def deltaSupportCoord : GlobalVertex → GlobalLatticePoint
  | 0 => ![-1, 0, 0, 0]
  | 1 => ![3, 0, 0, -2]
  | 2 => ![-1, 2, 0, 0]
  | 3 => ![-1, 4, 0, -2]
  | 4 => ![-1, 0, 0, 2]
  | 5 => ![-1, 0, 4, -2]
  | 6 => ![3, -4, -4, 2]

theorem polarFacetPairing_eq_globalPairing
    (n : GlobalLatticePoint) (f : GlobalVertex) :
    polarFacetPairing n f = -globalPairing n (deltaSupportCoord f) := by
  fin_cases f <;> simp [polarFacetPairing, globalPairing, deltaSupportCoord] <;> ring

def InPolarP (n : GlobalLatticePoint) : Prop :=
  ∀ f : GlobalVertex, polarFacetPairing n f ≤ 1

theorem inPolarP_iff_pairing_deltaSupports
    (n : GlobalLatticePoint) :
    InPolarP n ↔
      ∀ f : GlobalVertex, -1 ≤ globalPairing n (deltaSupportCoord f) := by
  rw [InPolarP]
  constructor
  · intro h f
    have hf := h f
    rw [polarFacetPairing_eq_globalPairing] at hf
    omega
  · intro h f
    rw [polarFacetPairing_eq_globalPairing]
    have hf := h f
    omega

theorem every_deltaSupport_in_anticanonicalDelta
    (f : GlobalVertex) : InAnticanonicalDelta (deltaSupportCoord f) := by
  fin_cases f <;> decide

theorem deltaSupportCoord_injective : Function.Injective deltaSupportCoord := by
  decide

theorem every_deltaSupport_on_boundary :
    ∀ f : GlobalVertex, ∃ v : GlobalVertex,
      globalPairing (deltaSupportCoord f) (globalRayCoord v) = -1 := by
  decide

/-- The six actual integral vertices of `Delta`. -/
abbrev DeltaVertex := Fin 6

def deltaVertexCoord : DeltaVertex → GlobalLatticePoint
  | 0 => deltaSupportCoord 0
  | 1 => deltaSupportCoord 1
  | 2 => deltaSupportCoord 3
  | 3 => deltaSupportCoord 4
  | 4 => deltaSupportCoord 5
  | 5 => deltaSupportCoord 6

theorem deltaVertexCoord_injective : Function.Injective deltaVertexCoord := by
  decide

/-- The six nonredundant `Delta`-vertex pairings over the integral lattice. -/
def globalDeltaVertexPairing
    (n : GlobalLatticePoint) : DeltaVertex → ℤ
  | 0 => -n 0
  | 1 => 3 * n 0 - 2 * n 3
  | 2 => -n 0 + 4 * n 1 - 2 * n 3
  | 3 => -n 0 + 2 * n 3
  | 4 => -n 0 + 4 * n 2 - 2 * n 3
  | 5 => 3 * n 0 - 4 * n 1 - 4 * n 2 + 2 * n 3

theorem globalDeltaVertexPairing_eq_globalPairing
    (n : GlobalLatticePoint) (f : DeltaVertex) :
    globalDeltaVertexPairing n f =
      globalPairing n (deltaVertexCoord f) := by
  fin_cases f <;>
    simp [globalDeltaVertexPairing, globalPairing,
      deltaVertexCoord, deltaSupportCoord] <;> ring

def globalRealDeltaVertexPairing
    (x : GlobalRealPoint) : DeltaVertex → ℝ
  | 0 => -x 0
  | 1 => 3 * x 0 - 2 * x 3
  | 2 => -x 0 + 4 * x 1 - 2 * x 3
  | 3 => -x 0 + 2 * x 3
  | 4 => -x 0 + 4 * x 2 - 2 * x 3
  | 5 => 3 * x 0 - 4 * x 1 - 4 * x 2 + 2 * x 3

theorem globalRealDeltaVertexPairing_eq_globalRealPairing
    (x : GlobalRealPoint) (f : DeltaVertex) :
    globalRealDeltaVertexPairing x f =
      globalRealPairing x (deltaVertexCoord f) := by
  fin_cases f <;>
    simp [globalRealDeltaVertexPairing, globalRealPairing,
      deltaVertexCoord, deltaSupportCoord] <;> ring

/-- Real half-space realization of the polar polytope `P`, using exactly
the six nonredundant vertices of `Delta`. -/
def InPolarPReal (x : GlobalRealPoint) : Prop :=
  ∀ f : DeltaVertex, -1 ≤ globalRealPairing x (deltaVertexCoord f)

theorem inPolarPReal_iff_mem_finitePolarDeltaVertices
    (x : GlobalRealPoint) :
    InPolarPReal x ↔
      x ∈ finitePolarRegion deltaVertexCoord := by
  rfl

theorem inPolarPReal_iff_vertexFormulas (x : GlobalRealPoint) :
    InPolarPReal x ↔
      ∀ f : DeltaVertex, -1 ≤ globalRealDeltaVertexPairing x f := by
  simp [InPolarPReal, globalRealDeltaVertexPairing_eq_globalRealPairing]

theorem polarPReal_coordinate_bounds
    (x : GlobalRealPoint) (h : InPolarPReal x) :
    -1 ≤ x 0 ∧ x 0 ≤ 1 ∧
    -1 ≤ x 1 ∧ x 1 ≤ 1 ∧
    -1 ≤ x 2 ∧ x 2 ≤ 1 ∧
    -1 ≤ x 3 ∧ x 3 ≤ 2 := by
  rw [inPolarPReal_iff_vertexFormulas] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [globalRealDeltaVertexPairing] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- A concrete open neighborhood of the origin contained in `P`. -/
theorem polarReal_contains_open_coordinate_cube
    (x : GlobalRealPoint)
    (h : InOpenCoordinateCube (1 / 16) x) :
    InPolarPReal x := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [InOpenCoordinateCube, abs_lt] at h0 h1 h2 h3
  rw [inPolarPReal_iff_vertexFormulas]
  intro f
  fin_cases f <;> norm_num [globalRealDeltaVertexPairing] <;> linarith

def deltaRealVertexSet : Set GlobalRealPoint :=
  Set.range fun f : DeltaVertex => latticePointToReal (deltaVertexCoord f)

def polarRealVertexSet : Set GlobalRealPoint :=
  Set.range fun v : GlobalVertex => latticePointToReal (globalRayCoord v)

theorem weighted_sum_mem_convexHull_range
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vertices : ι → GlobalRealPoint) (weights : ι → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hsum : ∑ i, weights i = 1) :
    (∑ i, weights i • vertices i) ∈
      convexHull ℝ (Set.range vertices) := by
  apply (convex_convexHull ℝ (Set.range vertices)).sum_mem
  · intro i _
    exact hweights i
  · simpa using hsum
  · intro i _
    exact subset_convexHull ℝ (Set.range vertices) ⟨i, rfl⟩

noncomputable def deltaOriginConvexWeight : DeltaVertex → ℝ
  | 0 => 1 / 4
  | 1 => 1 / 8
  | 2 => 1 / 8
  | 3 => 1 / 4
  | 4 => 1 / 8
  | 5 => 1 / 8

noncomputable def polarOriginConvexWeight : GlobalVertex → ℝ
  | 0 => 1 / 12
  | 1 => 1 / 12
  | 2 => 1 / 12
  | 3 => 1 / 4
  | 4 => 1 / 6
  | 5 => 1 / 6
  | 6 => 1 / 6

theorem deltaOriginConvexWeight_positive
    (f : DeltaVertex) : 0 < deltaOriginConvexWeight f := by
  fin_cases f <;> norm_num [deltaOriginConvexWeight]

theorem polarOriginConvexWeight_positive
    (v : GlobalVertex) : 0 < polarOriginConvexWeight v := by
  fin_cases v <;> norm_num [polarOriginConvexWeight]

theorem deltaOriginConvexWeight_sum :
    ∑ f, deltaOriginConvexWeight f = 1 := by
  norm_num [Fin.sum_univ_succ, Fin.succ, deltaOriginConvexWeight]

theorem polarOriginConvexWeight_sum :
    ∑ v, polarOriginConvexWeight v = 1 := by
  norm_num [Fin.sum_univ_succ, Fin.succ, polarOriginConvexWeight]

theorem deltaOriginConvexWeight_center :
    (∑ f, deltaOriginConvexWeight f •
      latticePointToReal (deltaVertexCoord f)) =
      (0 : GlobalRealPoint) := by
  funext i
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, deltaOriginConvexWeight,
      latticePointToReal, deltaVertexCoord, deltaSupportCoord]

theorem polarOriginConvexWeight_center :
    (∑ v, polarOriginConvexWeight v •
      latticePointToReal (globalRayCoord v)) =
      (0 : GlobalRealPoint) := by
  funext i
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Fin.succ, polarOriginConvexWeight,
      latticePointToReal, globalRayCoord]

theorem deltaReal_origin_mem_convexHull :
    (0 : GlobalRealPoint) ∈ convexHull ℝ deltaRealVertexSet := by
  rw [← deltaOriginConvexWeight_center]
  exact weighted_sum_mem_convexHull_range
    (fun f : DeltaVertex => latticePointToReal (deltaVertexCoord f))
    deltaOriginConvexWeight
    (fun f => (deltaOriginConvexWeight_positive f).le)
    deltaOriginConvexWeight_sum

theorem polarReal_origin_mem_convexHull :
    (0 : GlobalRealPoint) ∈ convexHull ℝ polarRealVertexSet := by
  rw [← polarOriginConvexWeight_center]
  exact weighted_sum_mem_convexHull_range
    (fun v : GlobalVertex => latticePointToReal (globalRayCoord v))
    polarOriginConvexWeight
    (fun v => (polarOriginConvexWeight_positive v).le)
    polarOriginConvexWeight_sum

theorem every_deltaVertex_in_anticanonicalDelta
    (f : DeltaVertex) : InAnticanonicalDelta (deltaVertexCoord f) := by
  fin_cases f <;> decide

theorem every_deltaVertex_on_boundary :
    ∀ f : DeltaVertex, ∃ v : GlobalVertex,
      globalPairing (deltaVertexCoord f) (globalRayCoord v) = -1 := by
  decide

theorem every_globalRay_on_polar_boundary :
    ∀ v : GlobalVertex, ∃ f : DeltaVertex,
      globalPairing (globalRayCoord v) (deltaVertexCoord f) = -1 := by
  decide

/-- The support normal with index `2` is the midpoint of the support normals
with indices `3` and `4`; this is the exact redundancy relation in the
seven-inequality presentation of `P`. -/
theorem twice_pairing_deltaSupport_two
    (n : GlobalLatticePoint) :
    2 * globalPairing n (deltaSupportCoord 2) =
      globalPairing n (deltaSupportCoord 3) +
        globalPairing n (deltaSupportCoord 4) := by
  simp [globalPairing, deltaSupportCoord]
  ring

theorem inPolarP_iff_pairing_deltaVertices
    (n : GlobalLatticePoint) :
    InPolarP n ↔
      ∀ f : DeltaVertex, -1 ≤ globalPairing n (deltaVertexCoord f) := by
  rw [inPolarP_iff_pairing_deltaSupports]
  constructor
  · intro h f
    fin_cases f
    · exact h 0
    · exact h 1
    · exact h 3
    · exact h 4
    · exact h 5
    · exact h 6
  · intro h f
    fin_cases f
    · exact h 0
    · exact h 1
    · have h3 := h (2 : DeltaVertex)
      have h4 := h (3 : DeltaVertex)
      have hmid := twice_pairing_deltaSupport_two n
      change -1 ≤ globalPairing n (deltaSupportCoord 3) at h3
      change -1 ≤ globalPairing n (deltaSupportCoord 4) at h4
      change -1 ≤ globalPairing n (deltaSupportCoord 2)
      omega
    · exact h 2
    · exact h 3
    · exact h 4
    · exact h 5

/-- Four active ray normals witnessing each of the six vertices of `Delta`.
Their matrices are nonsingular below. -/
def deltaVertexActiveCone : DeltaVertex → GlobalCone
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 1 => fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6
  | 2 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  | 4 => fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
  | 5 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6

theorem deltaVertexActiveCone_mem_globalMaximalCones
    (f : DeltaVertex) : deltaVertexActiveCone f ∈ globalMaximalCones := by
  fin_cases f <;> decide

theorem deltaVertexActiveCone_nonsingular
    (f : DeltaVertex) :
    (globalConeMatrix (deltaVertexActiveCone f)).det ≠ 0 := by
  fin_cases f <;> decide

theorem deltaVertexActiveCone_pairing
    (f : DeltaVertex) (j : Fin 4) :
    globalPairing (deltaVertexCoord f)
      (globalRayCoord (deltaVertexActiveCone f j)) = -1 := by
  fin_cases f <;> fin_cases j <;> decide

/-- The four active ray hyperplanes determine each listed vertex of `Delta`
uniquely even in the ambient real vector space. -/
theorem deltaVertex_unique_of_real_active_pairings
    (f : DeltaVertex) (x : GlobalRealPoint)
    (h : ∀ j : Fin 4, globalRealPairing x
      (globalRayCoord (deltaVertexActiveCone f j)) = -1) :
    x = latticePointToReal (deltaVertexCoord f) := by
  fin_cases f <;>
    have h0 := h 0 <;>
    have h1 := h 1 <;>
    have h2 := h 2 <;>
    have h3 := h 3 <;>
    rw [← globalRealRayPairing_eq_globalRealPairing] at h0 h1 h2 h3 <;>
    norm_num [globalRealRayPairing, deltaVertexActiveCone] at h0 h1 h2 h3 <;>
    funext i <;> fin_cases i <;>
    (first
    | change x (0 : Fin 4) = _
    | change x (1 : Fin 4) = _
    | change x (2 : Fin 4) = _
    | change x (3 : Fin 4) = _) <;>
    norm_num [latticePointToReal, deltaVertexCoord, deltaSupportCoord] <;>
    linarith

abbrev DeltaVertexCone := Fin 4 → DeltaVertex

def deltaVertexConeMatrix (c : DeltaVertexCone) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => deltaVertexCoord (c j) i

/-- Four active `Delta` vertices witnessing each of the seven vertices of
`P`. -/
def polarVertexActiveDeltaCone : GlobalVertex → DeltaVertexCone
  | 0 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4
  | 1 => fun | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5
  | 2 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4
  | 4 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
  | 5 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5
  | 6 => fun | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5

theorem polarVertexActiveDeltaCone_nonsingular
    (v : GlobalVertex) :
    (deltaVertexConeMatrix (polarVertexActiveDeltaCone v)).det ≠ 0 := by
  fin_cases v <;> decide

theorem polarVertexActiveDeltaCone_pairing
    (v : GlobalVertex) (j : Fin 4) :
    globalPairing (globalRayCoord v)
      (deltaVertexCoord (polarVertexActiveDeltaCone v j)) = -1 := by
  fin_cases v <;> fin_cases j <;> decide

/-- The four active `Delta` hyperplanes determine each listed vertex of `P`
uniquely in the ambient real vector space. -/
theorem polarVertex_unique_of_real_active_pairings
    (v : GlobalVertex) (x : GlobalRealPoint)
    (h : ∀ j : Fin 4, globalRealPairing x
      (deltaVertexCoord (polarVertexActiveDeltaCone v j)) = -1) :
    x = latticePointToReal (globalRayCoord v) := by
  fin_cases v <;>
    have h0 := h 0 <;>
    have h1 := h 1 <;>
    have h2 := h 2 <;>
    have h3 := h 3 <;>
    rw [← globalRealDeltaVertexPairing_eq_globalRealPairing] at h0 h1 h2 h3 <;>
    norm_num [globalRealDeltaVertexPairing,
      polarVertexActiveDeltaCone] at h0 h1 h2 h3 <;>
    funext i <;> fin_cases i <;>
    (first
    | change x (0 : Fin 4) = _
    | change x (1 : Fin 4) = _
    | change x (2 : Fin 4) = _
    | change x (3 : Fin 4) = _) <;>
    norm_num [latticePointToReal, globalRayCoord] <;>
    linarith

instance (n : GlobalLatticePoint) : Decidable (InPolarP n) := by
  unfold InPolarP
  infer_instance

theorem polarP_coordinate_bounds (n : GlobalLatticePoint) (h : InPolarP n) :
    -1 ≤ n 0 ∧ n 0 ≤ 1 ∧
    -1 ≤ n 1 ∧ n 1 ≤ 1 ∧
    -1 ≤ n 2 ∧ n 2 ≤ 1 ∧
    -1 ≤ n 3 ∧ n 3 ≤ 2 := by
  have h0 := h (0 : GlobalVertex)
  have h1 := h (1 : GlobalVertex)
  have h2 := h (2 : GlobalVertex)
  have h3 := h (3 : GlobalVertex)
  have h4 := h (4 : GlobalVertex)
  have h5 := h (5 : GlobalVertex)
  have h6 := h (6 : GlobalVertex)
  norm_num [polarFacetPairing] at h0 h1 h2 h3 h4 h5 h6
  omega

structure PolarBoxIndex where
  c0 : Fin 3
  c1 : Fin 3
  c2 : Fin 3
  c3 : Fin 4
deriving DecidableEq, Fintype

def polarBoxPoint (i : PolarBoxIndex) : GlobalLatticePoint :=
  ![(i.c0 : ℤ) - 1, (i.c1 : ℤ) - 1,
    (i.c2 : ℤ) - 1, (i.c3 : ℤ) - 1]

def polarPLatticePoints : Finset PolarBoxIndex :=
  Finset.univ.filter fun i => InPolarP (polarBoxPoint i)

theorem polarP_latticePoint_count : polarPLatticePoints.card = 8 := by
  decide

def polarPLatticePointCoords : Finset GlobalLatticePoint :=
  polarPLatticePoints.image polarBoxPoint

def expectedPolarPLatticePointIndices : Finset PolarBoxIndex :=
  {⟨1, 1, 1, 1⟩,
   ⟨2, 1, 1, 1⟩, ⟨2, 2, 1, 1⟩, ⟨2, 1, 2, 1⟩,
   ⟨2, 2, 2, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩,
   ⟨0, 1, 0, 0⟩}

def expectedPolarPLatticePointCoords : Finset GlobalLatticePoint :=
  expectedPolarPLatticePointIndices.image polarBoxPoint

/-- The exhaustive coordinate-level certificate: the only lattice points of
the half-space presentation are the origin and the seven primitive rays. -/
theorem polarP_lattice_point_indices_exact :
    polarPLatticePoints = expectedPolarPLatticePointIndices := by
  decide

theorem polarP_lattice_points_exact :
    polarPLatticePointCoords = expectedPolarPLatticePointCoords := by
  rw [polarPLatticePointCoords, expectedPolarPLatticePointCoords,
    polarP_lattice_point_indices_exact]

theorem polar_lattice_point_is_origin_or_globalRay
    (i : PolarBoxIndex) (hi : i ∈ polarPLatticePoints) :
    polarBoxPoint i = ![0, 0, 0, 0] ∨
      ∃ v : GlobalVertex, polarBoxPoint i = globalRayCoord v := by
  revert i
  decide

/-- Intrinsic form of the exhaustive polar-lattice classification: no box
index is needed in the statement. Every integral point of `P` is either the
origin or one of the seven primitive rays. -/
theorem inPolarP_iff_origin_or_globalRay (n : GlobalLatticePoint) :
    InPolarP n ↔
      n = ![0, 0, 0, 0] ∨ ∃ v : GlobalVertex, n = globalRayCoord v := by
  constructor
  · intro h
    have h0 := h (0 : GlobalVertex)
    have h1 := h (1 : GlobalVertex)
    have h2 := h (2 : GlobalVertex)
    have h3 := h (3 : GlobalVertex)
    have h4 := h (4 : GlobalVertex)
    have h5 := h (5 : GlobalVertex)
    have h6 := h (6 : GlobalVertex)
    norm_num [polarFacetPairing] at h0 h1 h2 h3 h4 h5 h6
    have hc :
        (n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 ∧ n 3 = 0) ∨
        (n 0 = 1 ∧ n 1 = 0 ∧ n 2 = 0 ∧ n 3 = 0) ∨
        (n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 0 ∧ n 3 = 0) ∨
        (n 0 = 1 ∧ n 1 = 0 ∧ n 2 = 1 ∧ n 3 = 0) ∨
        (n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 1 ∧ n 3 = 2) ∨
        (n 0 = -1 ∧ n 1 = -1 ∧ n 2 = -1 ∧ n 3 = -1) ∨
        (n 0 = -1 ∧ n 1 = -1 ∧ n 2 = 0 ∧ n 3 = -1) ∨
        (n 0 = -1 ∧ n 1 = 0 ∧ n 2 = -1 ∧ n 3 = -1) := by
      omega
    have point_eq (a b c d : ℤ)
        (ha : n 0 = a) (hb : n 1 = b) (hc : n 2 = c) (hd : n 3 = d) :
        n = ![a, b, c, d] := by
      funext i
      fin_cases i <;> simp [ha, hb, hc, hd]
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc
    · exact Or.inl (point_eq 0 0 0 0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    · exact Or.inr ⟨0, (point_eq 1 0 0 0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans
        (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨1, (point_eq 1 1 0 0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans
        (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨2, (point_eq 1 0 1 0 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans
        (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨3, (point_eq 1 1 1 2 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans
        (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨4, (point_eq (-1) (-1) (-1) (-1)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨5, (point_eq (-1) (-1) 0 (-1)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans (by simp [globalRayCoord])⟩
    · exact Or.inr ⟨6, (point_eq (-1) 0 (-1) (-1)
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans (by simp [globalRayCoord])⟩
  · rintro (rfl | ⟨v, rfl⟩)
    · decide
    · fin_cases v <;> decide

theorem every_globalRay_in_polarP (v : GlobalVertex) :
    InPolarP (globalRayCoord v) := by
  fin_cases v <;> decide

def polarVertexIndices : Finset PolarBoxIndex :=
  {⟨2, 1, 1, 1⟩, ⟨2, 2, 1, 1⟩, ⟨2, 1, 2, 1⟩,
   ⟨2, 2, 2, 3⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩,
   ⟨0, 1, 0, 0⟩}

def OnPolarBoundary (n : GlobalLatticePoint) : Prop :=
  ∃ f : GlobalVertex, polarFacetPairing n f = 1

instance (n : GlobalLatticePoint) : Decidable (OnPolarBoundary n) := by
  unfold OnPolarBoundary
  infer_instance

def polarNonvertexBoundaryLatticePoints : Finset PolarBoxIndex :=
  Finset.univ.filter fun i =>
    InPolarP (polarBoxPoint i) ∧ OnPolarBoundary (polarBoxPoint i) ∧
      i ∉ polarVertexIndices

/-- There is no lattice point on the boundary of `P` other than its seven
vertices.  In particular, every positive-dimensional proper face has zero
relative-interior lattice points. -/
theorem polar_nonvertex_boundary_latticePoint_count :
    polarNonvertexBoundaryLatticePoints.card = 0 := by
  decide

theorem polar_origin_is_strictly_interior_of_supports :
    ∀ f : GlobalVertex, polarFacetPairing ![0, 0, 0, 0] f < 1 := by
  decide

theorem polar_origin_is_strictly_interior :
    ∀ f : DeltaVertex,
      -1 < globalPairing ![0, 0, 0, 0] (deltaVertexCoord f) := by
  decide

/-- Integral points in the strict interior of the anticanonical polytope.
Because all pairings are integral, strictness at level `-1` is equivalent
to nonnegativity, but the strict formulation matches the real interior. -/
def InAnticanonicalDeltaLatticeInterior
    (m : GlobalLatticePoint) : Prop :=
  ∀ v : GlobalVertex, -1 < globalRayPairing m v

/-- Integral points in the strict interior of the polar polytope. -/
def InPolarPLatticeInterior (n : GlobalLatticePoint) : Prop :=
  ∀ f : DeltaVertex, -1 < globalPairing n (deltaVertexCoord f)

instance (m : GlobalLatticePoint) :
    Decidable (InAnticanonicalDeltaLatticeInterior m) := by
  unfold InAnticanonicalDeltaLatticeInterior
  infer_instance

instance (n : GlobalLatticePoint) : Decidable (InPolarPLatticeInterior n) := by
  unfold InPolarPLatticeInterior
  infer_instance

/-- The origin is the unique interior lattice point of `Delta`. -/
theorem anticanonicalDelta_latticeInterior_iff_origin
    (m : GlobalLatticePoint) :
    InAnticanonicalDeltaLatticeInterior m ↔ m = ![0, 0, 0, 0] := by
  constructor
  · intro h
    have h0 := h (0 : GlobalVertex)
    have h1 := h (1 : GlobalVertex)
    have h2 := h (2 : GlobalVertex)
    have h3 := h (3 : GlobalVertex)
    have h4 := h (4 : GlobalVertex)
    have h5 := h (5 : GlobalVertex)
    have h6 := h (6 : GlobalVertex)
    norm_num [globalRayPairing] at h0 h1 h2 h3 h4 h5 h6
    funext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    exact delta_origin_is_strictly_interior

/-- The origin is the unique interior lattice point of `P`. -/
theorem polarP_latticeInterior_iff_origin (n : GlobalLatticePoint) :
    InPolarPLatticeInterior n ↔ n = ![0, 0, 0, 0] := by
  constructor
  · intro h
    have h0 := h (0 : DeltaVertex)
    have h1 := h (1 : DeltaVertex)
    have h2 := h (2 : DeltaVertex)
    have h3 := h (3 : DeltaVertex)
    have h4 := h (4 : DeltaVertex)
    have h5 := h (5 : DeltaVertex)
    rw [← globalDeltaVertexPairing_eq_globalPairing] at h0 h1 h2 h3 h4 h5
    norm_num [globalDeltaVertexPairing] at h0 h1 h2 h3 h4 h5
    funext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    exact polar_origin_is_strictly_interior

theorem every_deltaVertex_in_real_anticanonicalDelta
    (f : DeltaVertex) :
    InAnticanonicalDeltaReal (latticePointToReal (deltaVertexCoord f)) := by
  intro v
  rw [globalRealPairing_latticePointToReal]
  have hv := (every_deltaVertex_in_anticanonicalDelta f) v
  rw [globalRayPairing_eq_globalPairing] at hv
  exact_mod_cast hv

theorem every_globalRay_in_real_polarP (v : GlobalVertex) :
    InPolarPReal (latticePointToReal (globalRayCoord v)) := by
  intro f
  rw [globalRealPairing_latticePointToReal]
  have hf := (inPolarP_iff_pairing_deltaVertices (globalRayCoord v)).mp
    (every_globalRay_in_polarP v) f
  exact_mod_cast hf

theorem deltaReal_origin_strictly_interior :
    ∀ v : GlobalVertex,
      -1 < globalRealPairing (latticePointToReal ![0, 0, 0, 0])
        (globalRayCoord v) := by
  intro v
  rw [globalRealPairing_latticePointToReal]
  have hv := delta_origin_is_strictly_interior v
  rw [globalRayPairing_eq_globalPairing] at hv
  exact_mod_cast hv

theorem polarReal_origin_strictly_interior :
    ∀ f : DeltaVertex,
      -1 < globalRealPairing (latticePointToReal ![0, 0, 0, 0])
        (deltaVertexCoord f) := by
  intro f
  rw [globalRealPairing_latticePointToReal]
  have hf := polar_origin_is_strictly_interior f
  exact_mod_cast hf

/-- The convex hull of the six certified integral vertices lies in the real
half-space realization of `Delta`. -/
theorem convexHull_deltaRealVertexSet_subset :
    convexHull ℝ deltaRealVertexSet ⊆
      {x : GlobalRealPoint | InAnticanonicalDeltaReal x} := by
  apply convexHull_min
  · rintro x ⟨f, rfl⟩
    exact every_deltaVertex_in_real_anticanonicalDelta f
  · simpa [InAnticanonicalDeltaReal, finitePolarRegion] using
      finitePolarRegion_convex globalRayCoord

/-- The convex hull of the seven certified integral rays lies in the real
half-space realization of `P`. -/
theorem convexHull_polarRealVertexSet_subset :
    convexHull ℝ polarRealVertexSet ⊆
      {x : GlobalRealPoint | InPolarPReal x} := by
  apply convexHull_min
  · rintro x ⟨v, rfl⟩
    exact every_globalRay_in_real_polarP v
  · simpa [InPolarPReal, finitePolarRegion] using
      finitePolarRegion_convex deltaVertexCoord

def InPolarFacetInterior (f : DeltaVertex) (n : GlobalLatticePoint) : Prop :=
  globalPairing n (deltaVertexCoord f) = -1 ∧
    ∀ g : DeltaVertex, g ≠ f →
      -1 < globalPairing n (deltaVertexCoord g)

instance (f : DeltaVertex) (n : GlobalLatticePoint) :
    Decidable (InPolarFacetInterior f n) := by
  unfold InPolarFacetInterior
  infer_instance

def polarFacetInteriorLatticePoints (f : DeltaVertex) :
    Finset PolarBoxIndex :=
  Finset.univ.filter fun i => InPolarFacetInterior f (polarBoxPoint i)

def polarFacetInteriorCounts : List ℕ :=
  List.ofFn fun f : DeltaVertex => (polarFacetInteriorLatticePoints f).card

theorem polarFacetInteriorCounts_exact :
    polarFacetInteriorCounts = [0, 0, 0, 0, 0, 0] := by
  decide

theorem polarFacetInteriorLatticePoints_subset_nonvertexBoundary
    (f : DeltaVertex) :
    polarFacetInteriorLatticePoints f ⊆
      polarNonvertexBoundaryLatticePoints := by
  fin_cases f <;> decide

theorem polarFacetInteriorCount_sum : polarFacetInteriorCounts.sum = 0 := by
  rw [polarFacetInteriorCounts_exact]
  decide

/-- The coordinate gcd of the difference of two primitive global rays. -/
def globalRayDifferenceGcd (v w : GlobalVertex) : ℕ :=
  Nat.gcd ((globalRayCoord v 0 - globalRayCoord w 0).natAbs)
    (Nat.gcd ((globalRayCoord v 1 - globalRayCoord w 1).natAbs)
      (Nat.gcd ((globalRayCoord v 2 - globalRayCoord w 2).natAbs)
        ((globalRayCoord v 3 - globalRayCoord w 3).natAbs)))

def polarEdgeInteriorLatticeCount (v w : GlobalVertex) : ℕ :=
  globalRayDifferenceGcd v w - 1

/-- Facets of `P` active at one of its seven vertices. -/
def polarActiveDeltaFacets (v : GlobalVertex) : Finset DeltaVertex :=
  Finset.univ.filter fun f =>
    globalPairing (globalRayCoord v) (deltaVertexCoord f) = -1

/-- Coordinate-level edge criterion for `P`: two distinct vertices share at
least three facets in dimension four. -/
def ArePolarEdgeVertices (v w : GlobalVertex) : Prop :=
  v ≠ w ∧
    3 ≤ (polarActiveDeltaFacets v ∩ polarActiveDeltaFacets w).card

instance (v w : GlobalVertex) : Decidable (ArePolarEdgeVertices v w) := by
  unfold ArePolarEdgeVertices
  infer_instance

abbrev DeltaFacetTriple := Fin 3 → DeltaVertex
abbrev CoordinateTriple := Fin 3 → Fin 4

def deltaFacetTripleMinor
    (facets : DeltaFacetTriple) (coordinates : CoordinateTriple) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => deltaVertexCoord (facets j) (coordinates i)

/-- Intrinsic rank witness for an edge: two distinct vertices have three
common active facets whose normal vectors have rank three. -/
def HasIndependentCommonActiveDeltaFacets
    (v w : GlobalVertex) : Prop :=
  v ≠ w ∧
    ∃ facets : DeltaFacetTriple, ∃ coordinates : CoordinateTriple,
      Function.Injective facets ∧ Function.Injective coordinates ∧
      (deltaFacetTripleMinor facets coordinates).det ≠ 0 ∧
      ∀ j : Fin 3,
        globalPairing (globalRayCoord v) (deltaVertexCoord (facets j)) = -1 ∧
        globalPairing (globalRayCoord w) (deltaVertexCoord (facets j)) = -1

instance (v w : GlobalVertex) :
    Decidable (HasIndependentCommonActiveDeltaFacets v w) := by
  unfold HasIndependentCommonActiveDeltaFacets
  infer_instance

/-- Symmetric numerical code used only to index the explicit edge witnesses. -/
def globalVertexPairCode (v w : GlobalVertex) : ℕ :=
  7 * min v.val w.val + max v.val w.val

/-- Three common active facets for each of the fifteen actual edges of `P`.
The default branch is irrelevant once `ArePolarEdgeVertices v w` is known. -/
def polarEdgeFacetWitness (v w : GlobalVertex) : DeltaFacetTriple :=
  match globalVertexPairCode v w with
  | 1  => ![0, 3, 4]
  | 2  => ![0, 2, 3]
  | 3  => ![0, 2, 4]
  | 4  => ![2, 3, 4]
  | 9  => ![0, 3, 5]
  | 10 => ![0, 4, 5]
  | 13 => ![3, 4, 5]
  | 17 => ![0, 2, 5]
  | 19 => ![2, 3, 5]
  | 25 => ![1, 2, 4]
  | 26 => ![1, 2, 5]
  | 27 => ![1, 4, 5]
  | 33 => ![1, 2, 3]
  | 34 => ![1, 3, 4]
  | 41 => ![1, 3, 5]
  | _  => ![0, 1, 2]

/-- Coordinate rows displaying a nonzero minor for each explicit edge
facet witness. -/
def polarEdgeCoordinateWitness (v w : GlobalVertex) : CoordinateTriple :=
  match globalVertexPairCode v w with
  | 1  => ![0, 2, 3]
  | 2  => ![0, 1, 3]
  | 9  => ![0, 1, 3]
  | 33 => ![0, 1, 3]
  | 34 => ![0, 2, 3]
  | 41 => ![0, 1, 3]
  | _  => ![0, 1, 2]

theorem polarEdgeExplicitWitness
    (v w : GlobalVertex) :
    ArePolarEdgeVertices v w →
      Function.Injective (polarEdgeFacetWitness v w) ∧
      Function.Injective (polarEdgeCoordinateWitness v w) ∧
      (deltaFacetTripleMinor (polarEdgeFacetWitness v w)
        (polarEdgeCoordinateWitness v w)).det ≠ 0 ∧
      ∀ j : Fin 3,
        globalPairing (globalRayCoord v)
            (deltaVertexCoord (polarEdgeFacetWitness v w j)) = -1 ∧
        globalPairing (globalRayCoord w)
            (deltaVertexCoord (polarEdgeFacetWitness v w j)) = -1 := by
  fin_cases v <;> fin_cases w <;> decide

theorem arePolarEdgeVertices_iff_independent_common_active_facets
    (v w : GlobalVertex) :
    ArePolarEdgeVertices v w ↔
      HasIndependentCommonActiveDeltaFacets v w := by
  constructor
  · intro hedge
    exact ⟨hedge.1, polarEdgeFacetWitness v w,
      polarEdgeCoordinateWitness v w, polarEdgeExplicitWitness v w hedge⟩
  · rintro ⟨hne, facets, coordinates, hfacets, _, _, hactive⟩
    refine ⟨hne, ?_⟩
    let commonFacets : Finset DeltaVertex := Finset.univ.image facets
    have hcard : commonFacets.card = 3 := by
      rw [Finset.card_image_iff.mpr hfacets.injOn]
      simp
    have hsubset : commonFacets ⊆
        polarActiveDeltaFacets v ∩ polarActiveDeltaFacets w := by
      intro f hf
      simp only [commonFacets, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      obtain ⟨j, rfl⟩ := hf
      simp [polarActiveDeltaFacets, hactive j]
    rw [← hcard]
    exact Finset.card_le_card hsubset

def polarEdgePairs : Finset (Finset GlobalVertex) :=
  (Finset.univ.powersetCard 2).filter fun e =>
    ∃ v ∈ e, ∃ w ∈ e, ArePolarEdgeVertices v w

theorem polarEdgePairs_card : polarEdgePairs.card = 15 := by
  decide

def polarTriangulationDiagonals : Finset (Finset GlobalVertex) :=
  {{1, 4}, {2, 4}, {2, 6}}

/-- The fan triangulation adds exactly three diagonals inside nonsimplicial
facets of `P`; these are not polytope edges. -/
theorem originalDoubleStrata_eq_polarEdges_union_diagonals :
    originalDoubleStrata =
      polarEdgePairs ∪ polarTriangulationDiagonals := by
  decide

theorem pair_mem_polarEdgePairs_iff
    (v w : GlobalVertex) :
    {v, w} ∈ polarEdgePairs ↔ ArePolarEdgeVertices v w := by
  fin_cases v <;> fin_cases w <;> decide

/-- Every edge in the triangulated fan boundary, including the three
internal diagonals, has primitive coordinate difference. -/
theorem every_triangulation_edge_is_primitive :
    ∀ v w : GlobalVertex,
      v ≠ w → {v, w} ∈ originalDoubleStrata →
        globalRayDifferenceGcd v w = 1 := by
  decide

theorem every_triangulation_edge_interior_lattice_count_zero :
    ∀ v w : GlobalVertex,
      v ≠ w → {v, w} ∈ originalDoubleStrata →
        polarEdgeInteriorLatticeCount v w = 0 := by
  intro v w hvw hedge
  rw [polarEdgeInteriorLatticeCount,
    every_triangulation_edge_is_primitive v w hvw hedge]

/-- In particular every one of the fifteen actual edges of `P` is
primitive. -/
theorem every_polar_edge_is_primitive :
    ∀ v w : GlobalVertex, ArePolarEdgeVertices v w →
      globalRayDifferenceGcd v w = 1 := by
  intro v w hedge
  have hp : {v, w} ∈ polarEdgePairs :=
    (pair_mem_polarEdgePairs_iff v w).2 hedge
  have horiginal : {v, w} ∈ originalDoubleStrata := by
    rw [originalDoubleStrata_eq_polarEdges_union_diagonals]
    exact Finset.mem_union_left polarTriangulationDiagonals hp
  exact every_triangulation_edge_is_primitive v w hedge.1 horiginal

theorem every_polar_edge_interior_lattice_count_zero :
    ∀ v w : GlobalVertex, ArePolarEdgeVertices v w →
      polarEdgeInteriorLatticeCount v w = 0 := by
  intro v w hedge
  rw [polarEdgeInteriorLatticeCount,
    every_polar_edge_is_primitive v w hedge]

theorem hodge11_from_polar_lattice_count : 8 - 5 = (3 : ℕ) := by
  norm_num

theorem hodge21_from_delta_lattice_data : 81 - 5 - 7 = (69 : ℕ) := by
  norm_num

end E11Paper1

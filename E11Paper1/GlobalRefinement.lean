module

public import E11Paper1.GlobalFan

@[expose] public section

namespace E11Paper1

/-!
# Global height-one rays and chart restrictions

There is one global object for each of the seven original rays, eighteen edge
midpoints, and the E11 barycentre.  Membership in a chart is determined only by
containment of its vertex support.  Consequently chart restrictions agree on
overlaps by construction, while all numerical heights come from one global
function.
-/

inductive Midpoint where
  | m01 | m02 | m03 | m04 | m12 | m13 | m14 | m16 | m23
  | m24 | m25 | m26 | m34 | m35 | m36 | m45 | m46 | m56
  deriving DecidableEq, Repr

inductive RefinedRay where
  | original (i : GlobalVertex)
  | midpoint (m : Midpoint)
  | barycentre
  deriving DecidableEq, Repr

def midpointSupport : Midpoint → Finset GlobalVertex
  | .m01 => {0, 1} | .m02 => {0, 2} | .m03 => {0, 3}
  | .m04 => {0, 4} | .m12 => {1, 2} | .m13 => {1, 3}
  | .m14 => {1, 4} | .m16 => {1, 6} | .m23 => {2, 3}
  | .m24 => {2, 4} | .m25 => {2, 5} | .m26 => {2, 6}
  | .m34 => {3, 4} | .m35 => {3, 5} | .m36 => {3, 6}
  | .m45 => {4, 5} | .m46 => {4, 6} | .m56 => {5, 6}

def refinedRaySupport : RefinedRay → Finset GlobalVertex
  | .original i => {i}
  | .midpoint m => midpointSupport m
  | .barycentre => {0, 1, 2, 3}

def allMidpoints : List Midpoint :=
  [.m01, .m02, .m03, .m04, .m12, .m13, .m14, .m16, .m23,
   .m24, .m25, .m26, .m34, .m35, .m36, .m45, .m46, .m56]

def refinedRays : List RefinedRay :=
  [.original 0, .original 1, .original 2, .original 3,
   .original 4, .original 5, .original 6,
   .midpoint .m01, .midpoint .m02, .midpoint .m03,
   .midpoint .m04, .midpoint .m12, .midpoint .m13,
   .midpoint .m14, .midpoint .m16, .midpoint .m23,
   .midpoint .m24, .midpoint .m25, .midpoint .m26,
   .midpoint .m34, .midpoint .m35, .midpoint .m36,
   .midpoint .m45, .midpoint .m46, .midpoint .m56,
   .barycentre]

/-- The single global height table from Section 17. -/
def globalSubdivisionHeight : RefinedRay → ℤ
  | .original _ => 0
  | .midpoint .m01 => -19 | .midpoint .m02 => -16
  | .midpoint .m03 => -18 | .midpoint .m04 => -13
  | .midpoint .m12 => -17 | .midpoint .m13 => -9
  | .midpoint .m14 => -14 | .midpoint .m16 => -20
  | .midpoint .m23 => -10 | .midpoint .m24 => -13
  | .midpoint .m25 => -13 | .midpoint .m26 => -2
  | .midpoint .m34 => -20 | .midpoint .m35 => -16
  | .midpoint .m36 => -10 | .midpoint .m45 => -17
  | .midpoint .m46 => -9  | .midpoint .m56 => -20
  | .barycentre => -30

def raysOverFace (F : Finset GlobalVertex) : Finset RefinedRay :=
  refinedRays.toFinset.filter fun r => refinedRaySupport r ⊆ F

def chartRays (c : GlobalCone) : Finset RefinedRay :=
  raysOverFace (globalConeVertices c)

def chartRestriction (c d : GlobalCone) : Finset RefinedRay :=
  chartRays c |>.filter fun r =>
    refinedRaySupport r ⊆ globalConeVertices c ∩ globalConeVertices d

def chartRayCounts : List ℕ :=
  globalMaximalCones.map fun c => (chartRays c).card

/-- The canonical 110 ordered pairs of distinct maximal cones. -/
def orderedDistinctConePairs : List (GlobalCone × GlobalCone) :=
  globalMaximalCones.flatMap fun c =>
    (globalMaximalCones.filter fun d => decide (c ≠ d)).map fun d => (c, d)

set_option maxRecDepth 5000 in
theorem allMidpoints_length : allMidpoints.length = 18 := by
  decide

theorem refinedRays_length : refinedRays.length = 26 := by
  decide

theorem refinedRays_nodup : refinedRays.Nodup := by
  decide

set_option maxRecDepth 5000 in
theorem chartRayCounts_exact :
    chartRayCounts = [11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10] := by
  decide

/-- Restricting a chart to a face simply selects the globally defined rays
whose supports lie in that face. -/
theorem chartRestriction_eq_raysOverFace (c d : GlobalCone) :
    chartRestriction c d =
      raysOverFace (globalConeVertices c ∩ globalConeVertices d) := by
  ext r
  simp [chartRestriction, chartRays, raysOverFace]
  intro hsub hr x hx
  exact (Finset.mem_inter.mp (hsub hx)).1

/-- The two induced ray configurations on every common face coincide. -/
theorem chartRestrictions_agree (c d : GlobalCone) :
    chartRestriction c d = chartRestriction d c := by
  rw [chartRestriction_eq_raysOverFace, chartRestriction_eq_raysOverFace]
  rw [Finset.inter_comm]

/-- Heights agree on overlaps because both charts restrict the same global
height function. -/
theorem chartHeights_agree (c d : GlobalCone) (r : RefinedRay)
    (_hr : r ∈ chartRestriction c d) :
    globalSubdivisionHeight r = globalSubdivisionHeight r := rfl

set_option maxRecDepth 5000 in
theorem orderedDistinctConePairs_length :
    orderedDistinctConePairs.length = 110 := by
  decide

theorem all_ordered_pair_restrictions_agree :
    orderedDistinctConePairs.Forall fun cd =>
      chartRestriction cd.1 cd.2 = chartRestriction cd.2 cd.1 := by
  apply List.forall_iff_forall_mem.mpr
  intro cd hcd
  exact chartRestrictions_agree cd.1 cd.2

end E11Paper1

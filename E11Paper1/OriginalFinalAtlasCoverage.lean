module

public import E11Paper1.OriginalSmoothAtlasCoverage
public import E11Paper1.OriginalExceptionalAtlasOrigin

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace OriginalFinalAtlasCoverage
open OriginalFinalAtlas (Index inclusion target_from_sector)
open OriginalFinalGlobalGlue (toGlobalQuadratic)
open OriginalSmoothAtlasCoverage (smooth_target_surjective)

/-- At any nonvanishing original doubled coordinate, the full quadratic
target point on the exceptional chart lies in the corresponding adjacent
smooth chart. -/
theorem exceptional_coordinate_in_smooth (z : OriginalPencilGlobalQuadraticFamily)
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0))
    (hp : originalPencilGlobalFamilyChart 0 p = originalPencilGlobalQuadraticProjection z)
    (k : Fin 4) (hk : originalPencilChartCoordinate 0 k ∉ p.asIdeal) :
    ∃ j : Fin 10, ∃ y, originalReducedQuadraticChartι (some j) y = z := by
  obtain ⟨w, hw⟩ := originalExceptionalCoordinate_in_overlap p k hk
  let j := originalExceptionalNeighbor k
  let y := originalPencilSchemeRight 0 j.succ w
  have hy : originalReducedCoverι (some j) y = originalPencilGlobalQuadraticProjection z := by
    rw [← hp, ← hw]
    change (originalPencilSchemeRight 0 j.succ ≫ originalPencilGlobalFamilyChart j.succ) w =
      (originalPencilSchemeLeft 0 j.succ ≫ originalPencilGlobalFamilyChart 0) w
    have hh : originalPencilSchemeLeft 0 j.succ ≫ originalPencilGlobalFamilyChart 0 =
        originalPencilSchemeRight 0 j.succ ≫ originalPencilGlobalFamilyChart j.succ :=
      (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 j.succ).w
    exact congrArg (fun f => f w) hh.symm
  obtain ⟨u, -, hu⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
  exact ⟨j, u, hu⟩

/-- All-point coverage of the original quadratic pencil by the affine atlas
of the actual global model. -/
theorem target_covered (z : OriginalPencilGlobalQuadraticFamily) :
    ∃ a : Index, ∃ y, (inclusion a ≫ toGlobalQuadratic) y = z := by
  obtain ⟨i, y, hy⟩ := originalReducedQuadratic_all_points z
  cases i with
  | some j =>
    simpa only [hy] using target_from_sector (some j) (smooth_target_surjective j) y
  | none =>
    let p : PrimeSpectrum (OriginalPencilChartAlgebra 0) := originalPencilOpenGraphSpec 0
      (pullback.fst (originalReducedCoverι none) originalPencilGlobalQuadraticProjection y)
    have hp : originalPencilGlobalFamilyChart 0 p = originalPencilGlobalQuadraticProjection z := by
      have hp' : originalPencilGlobalFamilyChart 0 p =
          originalPencilGlobalQuadraticProjection (originalReducedQuadraticChartι none y) :=
        congrArg (fun f => f y) (pullback.condition (f := originalReducedCoverι none)
          (g := originalPencilGlobalQuadraticProjection))
      exact hp'.trans (congrArg (fun u => originalPencilGlobalQuadraticProjection u) hy)
    by_cases h : ∀ k, originalPencilChartCoordinate 0 k ∈ p.asIdeal
    · obtain ⟨x, hx⟩ := OriginalExceptionalAtlasOrigin.deepest_covered y h
      obtain ⟨c, w, hw⟩ := OriginalFinalSectors.chart_cover none x
      refine ⟨⟨none, c⟩, w, ?_⟩
      rw [OriginalFinalAtlas.inclusion_over_target, Scheme.Hom.comp_apply, hw]
      change (OriginalExceptionalFinal.toReducedTarget ≫ originalReducedQuadraticChartι none) x = z
      rw [Scheme.Hom.comp_apply, hx, hy]
    · obtain ⟨k, hk⟩ := not_forall.mp h
      obtain ⟨j, w, hw⟩ := exceptional_coordinate_in_smooth z p hp k hk
      simpa only [hw] using target_from_sector (some j) (smooth_target_surjective j) w

theorem surjective : Surjective toGlobalQuadratic := by
  constructor
  intro z
  obtain ⟨a, y, hy⟩ := target_covered z
  exact ⟨inclusion a y, hy⟩

/-- Coverage persists under every change of base, including the literal
central fibre of the quadratic pencil. -/
theorem baseChange_surjective {T : Scheme} (g : T ⟶ OriginalPencilGlobalQuadraticFamily) :
    Surjective (pullback.snd toGlobalQuadratic g) := by
  letI := surjective
  infer_instance

end OriginalFinalAtlasCoverage
end
end E11Paper1

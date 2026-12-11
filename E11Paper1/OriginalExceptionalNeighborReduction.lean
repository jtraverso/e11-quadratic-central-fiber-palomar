module

public import E11Paper1.OriginalExceptionalSparseRestriction

@[expose] public section

/-! The whole exceptional final-source locus above smooth original charts is
already covered by the four actual adjacent sectors 8,6,4,1. This is an exact
equality of opens, not a claim that final overlap transitions have been built. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
namespace OriginalExceptionalNeighborReduction
open OriginalExceptionalSmoothSparse

theorem missing_ray (j : Fin 10) : ∃ k : Fin 4,
    k ∉ originalPencilRayFacePositions 0 (originalPencilCommonRays 0 j.succ) := by
  fin_cases j <;> decide +kernel

theorem original_overlap_neighbor (j : Fin 10) (p : OriginalPencilSchemeChart 0)
    (h : p ∈ Set.range (originalPencilSchemeLeft 0 j.succ)) :
    ∃ k : Fin 4, p ∈ Set.range
      (originalPencilSchemeLeft 0 (originalExceptionalNeighbor k).succ) := by
  obtain ⟨k, hk⟩ := missing_ray j
  rw [originalPencilSchemeLeft_range] at h
  exact ⟨k, originalExceptionalCoordinate_in_overlap p k (h k hk)⟩

def toOriginalChart : OriginalExceptionalFinal.Model ⟶ OriginalPencilSchemeChart 0 :=
  exceptionalCoefficient ≫ originalPencilOpenGraphSpec 0

@[reassoc]
theorem toOriginalChart_global : toOriginalChart ≫ originalPencilGlobalFamilyChart 0 =
    OriginalExceptionalFinal.toOriginal := by
  rw [toOriginalChart, Category.assoc, exceptional_original]
  rfl

def smoothOpen (j : Fin 10) : OriginalExceptionalFinal.Model.Opens :=
  OriginalExceptionalFinal.toOriginal ⁻¹ᵁ (originalPencilGlobalFamilyChart j.succ).opensRange

/-- All scheme points of the final exceptional source over any smooth chart. -/
theorem final_overlap_neighbor (j : Fin 10) (e : OriginalExceptionalFinal.Model)
    (he : e ∈ smoothOpen j) :
    ∃ k : Fin 4, e ∈ smoothOpen (originalExceptionalNeighbor k) := by
  obtain ⟨p, hp⟩ := he
  have h : originalPencilGlobalFamilyChart 0 (toOriginalChart e) =
      originalPencilGlobalFamilyChart j.succ p :=
    (congrArg (fun f => f e) toOriginalChart_global).trans hp.symm
  obtain ⟨u, hu, -⟩ := Scheme.exists_preimage_of_isPullback
    (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 j.succ)
    (toOriginalChart e) p h
  obtain ⟨k, w, hw⟩ := original_overlap_neighbor j (toOriginalChart e) ⟨u, hu⟩
  refine ⟨k, originalPencilSchemeRight 0 (originalExceptionalNeighbor k).succ w, ?_⟩
  have hcomp := congrArg (fun f => f w)
    (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing
      0 (originalExceptionalNeighbor k).succ).w
  exact hcomp.symm.trans ((congrArg (originalPencilGlobalFamilyChart 0) hw).trans
    (congrArg (fun f => f e) toOriginalChart_global))

/-- An equality of the whole opens; it reduces the ten comparisons to four neighbors. -/
theorem smooth_open_eq_four_neighbors :
    (⨆ j : Fin 10, smoothOpen j) =
      ⨆ k : Fin 4, smoothOpen (originalExceptionalNeighbor k) := by
  apply le_antisymm
  · intro e he
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp he
    obtain ⟨k, hk⟩ := final_overlap_neighbor j e hj
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  · intro e he
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp he
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨originalExceptionalNeighbor k, hk⟩

theorem actual_correspondence_neighbor_cover (j : Fin 10) (z : Overlap j) :
    ∃ k : Fin 4, exceptional j z ∈ smoothOpen (originalExceptionalNeighbor k) := by
  apply final_overlap_neighbor j (exceptional j z)
  refine ⟨OriginalSectorGlued.toOriginal j (smooth j z), ?_⟩
  exact (congrArg (fun f => f z) (original_triangle j)).symm

abbrev LiteralZeroOverlap (j : Fin 10) : Scheme :=
  pullback (OriginalExceptionalSparseRestriction.parameter j) (polynomialZeroLocusι ℂ)

/-- The reduction also covers every point of the literal central correspondence. -/
theorem literal_zero_neighbor_cover (j : Fin 10)
    (z : LiteralZeroOverlap j) :
    ∃ k : Fin 4, exceptional j
      (pullback.fst (OriginalExceptionalSparseRestriction.parameter j) (polynomialZeroLocusι ℂ) z) ∈
        smoothOpen (originalExceptionalNeighbor k) :=
  actual_correspondence_neighbor_cover j _

end OriginalExceptionalNeighborReduction
end
end E11Paper1

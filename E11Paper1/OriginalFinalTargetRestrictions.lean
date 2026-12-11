module

public import E11Paper1.OriginalFinalGlobalGlue

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace OriginalFinalTargetRestrictions
open OriginalFinalGlobalGlue (ι)
open OriginalFinalGluePairs (overlap leg)

theorem reduced_range (j : OriginalReducedCoverIndex) :
    Set.range (originalReducedQuadraticChartι j) =
      originalPencilGlobalQuadraticProjection ⁻¹' Set.range (originalReducedCoverι j) :=
  IsOpenImmersion.range_pullbackSnd _ _

private theorem smooth_original (i : Fin 10) :
    OriginalFinalSectors.toOriginal (some i) =
      (OriginalFinalSectorGraphTransport.modelIso i).hom ≫
        (OriginalSectorGlued.toOriginal i ≫ originalPencilGlobalFamilyChart i.succ) := by
  rw [OriginalFinalSectors.toOriginal, ← OriginalFinalSectorGraphTransport.modelIso_quadratic,
    Category.assoc, OriginalSectorOriginalBase.toGlobalQuadratic_projection]

theorem smooth_overlap_iff (i : OriginalReducedCoverIndex) (j : Fin 10)
    (x : OriginalFinalSectors.Model i) :
    x ∈ overlap i (some j) ↔ OriginalFinalSectors.toGlobalQuadratic i x ∈
      Set.range (originalReducedQuadraticChartι (some j)) := by
  rw [reduced_range]
  change _ ↔ OriginalFinalSectors.toOriginal i x ∈
    Set.range (originalPencilGlobalFamilyChart j.succ)
  cases i with
  | none => rfl
  | some i =>
    rw [smooth_original, Scheme.Hom.comp_apply]
    exact OriginalSectorTripleDomains.membership_iff i j _

private theorem sector_square (i : OriginalReducedCoverIndex) :
    ι i ≫ OriginalFinalGlobalGlue.toGlobalQuadratic =
      (OriginalFinalSectors.member i).toTarget ≫ originalReducedQuadraticChartι i :=
  OriginalFinalGlobalGlue.ι_toGlobalQuadratic i

theorem smooth_chart_range (j : Fin 10) :
    Set.range (ι (some j)) = OriginalFinalGlobalGlue.toGlobalQuadratic ⁻¹'
      Set.range (originalReducedQuadraticChartι (some j)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(OriginalFinalSectors.member (some j)).toTarget x, ?_⟩
    exact congrArg (fun f => f x) (sector_square (some j)).symm
  · intro hz
    obtain ⟨i, x, rfl⟩ := OriginalFinalGlobalGlue.cover z
    change OriginalFinalGlobalGlue.toGlobalQuadratic (ι i x) ∈
      Set.range (originalReducedQuadraticChartι (some j)) at hz
    rw [← Scheme.Hom.comp_apply, OriginalFinalGlobalGlue.ι_toGlobalQuadratic] at hz
    let u : OriginalFinalGluePairs.Overlap i (some j) := ⟨x, (smooth_overlap_iff i j x).mpr hz⟩
    refine ⟨leg (some j) i ((OriginalFinalGluePairs.pair i (some j)).hom u), ?_⟩
    exact congrArg (fun f => f u) (OriginalFinalGlobalGlue.glueData.glue_condition i (some j))

/-- The retained smooth source is the restriction of the glued family to the
actual corresponding open of the original quadratic pencil. -/
theorem smooth_chart_isPullback (j : Fin 10) :
    IsPullback (ι (some j)) (OriginalFinalSectors.member (some j)).toTarget
      OriginalFinalGlobalGlue.toGlobalQuadratic (originalReducedQuadraticChartι (some j)) := by
  let f := OriginalFinalGlobalGlue.toGlobalQuadratic
  let g := originalReducedQuadraticChartι (some j)
  have hr : Set.range (ι (some j)) = Set.range (pullback.fst f g) :=
    (smooth_chart_range j).trans (IsOpenImmersion.range_pullbackFst g f).symm
  let e := IsOpenImmersion.isoOfRangeEq (ι (some j)) (pullback.fst f g) hr
  have he : e.hom ≫ pullback.fst f g = ι (some j) :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine IsPullback.of_iso_pullback ⟨sector_square (some j)⟩ e he ?_
  apply (cancel_mono g).mp
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, he]
  exact sector_square (some j)

end OriginalFinalTargetRestrictions
end
end E11Paper1

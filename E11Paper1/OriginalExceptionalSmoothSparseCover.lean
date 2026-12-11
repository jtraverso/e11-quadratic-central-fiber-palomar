module

public import E11Paper1.OriginalExceptionalSmoothUnitOverlap

@[expose] public section

/-! Reduction of the ACTUAL exceptional/smooth modified-source correspondence
(on the original quadratic target) to the eight smooth S charts. The final
exceptional-to-smooth isomorphism is not assumed or claimed here. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalExceptionalSmoothSparse
open OriginalExceptionalSmoothUnit

theorem chart_sparse_value (j : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.rawChartHom j c
      (originalPencilSmoothChartEquiv j (sparseValue j.succ)) =
        OriginalSectorUnitSparse.bValue j c := by
  rw [sparseValue, originalPencilSmoothChartEquiv_coefficient,
    originalPencilSmoothCoefficientEquiv_sparse]
  exact OriginalSectorUnitSparse.original_sparse_value j c

theorem chart_toOriginal (j : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.chart j c ≫ OriginalSectorGlued.toOriginal j =
      Spec.map (CommRingCat.ofHom ((OriginalSectorGlued.rawChartHom j c).comp
        (originalPencilSmoothChartEquiv j).toRingHom)) := by
  rw [OriginalSectorGlued.toOriginal, ← Category.assoc,
    OriginalSectorGlued.chart_toRawOriginal]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom j c)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv j).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem graph_point_in_sparse (j : Fin 10)
    (x : Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0)))
    (z : OriginalSectorGlued.Model j)
    (h : originalPencilGlobalGraphOpen 0 x =
      (OriginalSectorGlued.toOriginal j ≫ originalPencilGlobalFamilyChart j.succ) z) :
    ∃ k : Fin 8, z ∈ Set.range (OriginalSectorGlued.chart j (OriginalSectorSparseLattice.index k)) := by
  obtain ⟨c, a, rfl⟩ := OriginalSectorGlued.chart_cover j z
  have hB := smooth_original_sparse_notMem j x
    (OriginalSectorGlued.toOriginal j (OriginalSectorGlued.chart j c a)) h
  rw [← Scheme.Hom.comp_apply, chart_toOriginal] at hB
  change (OriginalSectorGlued.rawChartHom j c)
    (originalPencilSmoothChartEquiv j (sparseValue j.succ)) ∉ a.asIdeal at hB
  rw [chart_sparse_value] at hB
  exact OriginalSectorUnitSparse.unit_sparse_cover j c a hB

def exceptionalCoefficient : OriginalExceptionalFinal.Model ⟶
    Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0)) :=
  OriginalExceptionalFinal.toQuadraticSpec ≫
    Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0))))

@[reassoc]
theorem exceptional_original : OriginalExceptionalFinal.toOriginal =
    exceptionalCoefficient ≫ originalPencilGlobalGraphOpen 0 := by
  simp only [OriginalExceptionalFinal.toOriginal, OriginalExceptionalFinal.toGlobalQuadratic,
    OriginalExceptionalFinal.toReducedTarget, Category.assoc, exceptionalCoefficient]
  congr 1
  unfold originalReducedExceptionalQuadraticIso originalReducedQuadraticChartι
    originalPencilGlobalQuadraticProjection
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_fst, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst_assoc, Category.comp_id, ← Category.assoc]
  exact congrArg (fun f => f ≫ originalPencilGlobalGraphOpen 0)
    (originalPencilQuadratic_isPullback 0).isoPullback_hom_fst

abbrev Overlap (j : Fin 10) := pullback OriginalExceptionalFinal.toGlobalQuadratic
  (OriginalSectorGlued.toGlobalQuadratic j)

def exceptional (j : Fin 10) : Overlap j ⟶ OriginalExceptionalFinal.Model := pullback.fst _ _
def smooth (j : Fin 10) : Overlap j ⟶ OriginalSectorGlued.Model j := pullback.snd _ _

@[reassoc]
theorem original_triangle (j : Fin 10) :
    exceptional j ≫ OriginalExceptionalFinal.toOriginal =
      smooth j ≫ OriginalSectorGlued.toOriginal j ≫ originalPencilGlobalFamilyChart j.succ := by
  have h := congrArg (fun f => f ≫ originalPencilGlobalQuadraticProjection)
    (pullback.condition (f := OriginalExceptionalFinal.toGlobalQuadratic)
      (g := OriginalSectorGlued.toGlobalQuadratic j))
  simp only [Category.assoc, OriginalSectorOriginalBase.toGlobalQuadratic_projection] at h
  exact h

@[reassoc]
theorem parameter_triangle (j : Fin 10) :
    exceptional j ≫ OriginalExceptionalFinal.parameter =
      smooth j ≫ OriginalSectorGlued.parameter j := by
  have h := congrArg (fun f => f ≫ originalPencilGlobalQuadraticParameter)
    (pullback.condition (f := OriginalExceptionalFinal.toGlobalQuadratic)
      (g := OriginalSectorGlued.toGlobalQuadratic j))
  simp only [Category.assoc, OriginalExceptionalFinal.toGlobalQuadratic_parameter,
    OriginalSectorGlued.toGlobalQuadratic_parameter] at h
  exact h

/-- Every point of the actual modified correspondence, including s=0. -/
theorem overlap_sparse_cover (j : Fin 10) (z : Overlap j) :
    ∃ k : Fin 8, smooth j z ∈
      Set.range (OriginalSectorGlued.chart j (OriginalSectorSparseLattice.index k)) := by
  apply graph_point_in_sparse j (exceptionalCoefficient (exceptional j z)) (smooth j z)
  have h := congrArg (fun f => f z) (original_triangle j)
  rw [exceptional_original] at h
  exact h

end OriginalExceptionalSmoothSparse
end
end E11Paper1

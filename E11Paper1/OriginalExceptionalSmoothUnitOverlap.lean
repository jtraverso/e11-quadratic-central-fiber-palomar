module

public import E11Paper1.OriginalSectorUnitSparseCover
public import E11Paper1.OriginalExceptionalFinalModel
public import E11Paper1.OriginalSectorWholeBaseTriangles

@[expose] public section

/-! Original exceptional/smooth overlaps: B transforms by the actual Cartier
unit. All points above the exceptional B-unit open lie in smooth B-unit loci.
This does not assume an isomorphism between the modified sources. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
namespace OriginalExceptionalSmoothUnit

def sparseValue (i : Fin 11) : OriginalPencilChartAlgebra i :=
  Ideal.Quotient.mk _ (C (originalPencilSparseSection i))

def transitionUnit (i j : Fin 11) : (OriginalPencilOverlapAlgebra i j)ˣ :=
  (originalPencilCommonFaceTransitionUnit i j).map
    ((Ideal.Quotient.mk (Ideal.span {originalPencilCommonFaceLeftPolynomial i j})).comp
      (C : OriginalPencilCommonFaceAlgebra i j →+* Polynomial (OriginalPencilCommonFaceAlgebra i j))).toMonoidHom

theorem sparse_transition (i j : Fin 11) :
    originalPencilOverlapLeftHom i j (sparseValue i) =
      (transitionUnit i j : OriginalPencilOverlapAlgebra i j) *
        originalPencilOverlapRightHom i j (sparseValue j) := by
  rw [sparseValue, originalPencilOverlapLeftHom_mk, sparseValue,
    originalPencilOverlapRightHom_mk, Polynomial.map_C, Polynomial.map_C,
    originalPencilCommonFaceTransition_sparse, map_mul, map_mul]
  rfl

theorem overlap_sparse_notMem (i j : Fin 11)
    (p : PrimeSpectrum (OriginalPencilOverlapAlgebra i j))
    (h : originalPencilOverlapLeftHom i j (sparseValue i) ∉ p.asIdeal) :
    originalPencilOverlapRightHom i j (sparseValue j) ∉ p.asIdeal := by
  intro hj
  apply h
  rw [sparse_transition]
  exact p.asIdeal.mul_mem_left _ hj

theorem original_graph_sparse_notMem (i : Fin 11)
    (x : Spec (CommRingCat.of (OriginalPencilOpenCoefficients i))) :
    sparseValue i ∉ (originalPencilOpenGraphSpec i x).asIdeal := by
  have hx : originalPencilOpenGraphSpec i x ∈ Set.range (originalPencilOpenGraphSpec i) :=
    ⟨x, rfl⟩
  rw [originalPencilOpenGraphSpec_range] at hx
  exact hx

/-- All original scheme points on the overlap with the exceptional B-unit open. -/
theorem smooth_original_sparse_notMem (j : Fin 10)
    (x : Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0)))
    (p : OriginalPencilSchemeChart j.succ)
    (h : originalPencilGlobalGraphOpen 0 x = originalPencilGlobalFamilyChart j.succ p) :
    sparseValue j.succ ∉ p.asIdeal := by
  have he : originalPencilGlobalFamilyChart 0 (originalPencilOpenGraphSpec 0 x) =
      originalPencilGlobalFamilyChart j.succ p := h
  obtain ⟨u, hu, hp⟩ := Scheme.exists_preimage_of_isPullback
    (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 j.succ)
    (originalPencilOpenGraphSpec 0 x) p he
  have hB := original_graph_sparse_notMem 0 x
  rw [← hu] at hB
  have hB' : originalPencilOverlapLeftHom 0 j.succ (sparseValue 0) ∉ u.asIdeal := hB
  have hj := overlap_sparse_notMem 0 j.succ u hB'
  rw [← hp]
  exact hj

end OriginalExceptionalSmoothUnit
end
end E11Paper1

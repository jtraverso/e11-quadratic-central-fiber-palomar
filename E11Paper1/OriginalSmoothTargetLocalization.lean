module

public import E11Paper1.OriginalSmoothTargetDenominator

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace OriginalSmoothTargetLocalization
open OriginalSmoothTargetDenominator

def baseSparse (i : Fin 10) : OriginalPencilChartAlgebra i.succ :=
  Ideal.Quotient.mk _ (C (originalPencilSparseSection i.succ))

def sparse (i : Fin 10) : OriginalFinalNormalizationCharts.ChartRing (some i) :=
  AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ)) (baseSparse i)

private theorem base_equation (i : Fin 10) :
    (∏ k : Fin 4, baseCoordinate i k) + originalPencilChartParameter i.succ * baseSparse i = 0 := by
  apply (originalPencilSmoothChartEquiv i).injective
  simp only [map_add, map_mul, map_prod, map_zero, baseCoordinate, baseSparse,
    originalPencilSmoothChartEquiv_coefficient, AlgEquiv.apply_symm_apply,
    originalPencilSmoothChartEquiv_parameter, originalPencilSmoothCoefficientEquiv_sparse]
  let mk := Ideal.Quotient.mk
    (Ideal.span {(rawAffinePencilPolynomial
      (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
      (originalPencilSmoothSparsePolynomial i))})
  change (∏ k : Fin 4, mk (C (MvPolynomial.X k))) +
    mk X * mk (C (originalPencilSmoothSparsePolynomial i)) = 0
  rw [← map_prod mk, ← map_mul mk, ← map_add mk,
    ← map_prod (C : MvPolynomial (Fin 4) ℂ →+* (MvPolynomial (Fin 4) ℂ)[X])]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem quadratic_equation (i : Fin 10) :
    (∏ k : Fin 4, coordinate i k) + root i ^ 2 * sparse i = 0 := by
  have h := congrArg (AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ))) (base_equation i)
  simp only [map_add, map_mul, map_prod, map_zero] at h
  change (∏ k : Fin 4, coordinate i k) +
    (quadraticRootParameterHom _ (originalPencilChartParameter i.succ) X)^2 * sparse i = 0
  rw [quadraticRootParameterHom_X]
  exact (congrArg (fun r => (∏ k : Fin 4, coordinate i k) + r * sparse i)
    (quadraticEquation_root_sq (originalPencilChartParameter i.succ))).trans h

abbrev Local (i : Fin 10) := Localization.Away (denominator i)

abbrev localMap (i : Fin 10) := algebraMap (OriginalFinalNormalizationCharts.ChartRing (some i)) (Local i)

private theorem mul_unit (i : Fin 10) :
    IsUnit (localMap i (root i) * ∏ k : Fin 4, localMap i (coordinate i k)) := by
  rw [← map_prod, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit (denominator i)

theorem root_unit (i : Fin 10) : IsUnit (localMap i (root i)) :=
  isUnit_of_mul_isUnit_left (mul_unit i)

theorem coordinate_unit (i : Fin 10) (k : Fin 4) : IsUnit (localMap i (coordinate i k)) :=
  IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right (mul_unit i)) k

/-- The sparse coefficient also becomes invertible, by the original quadratic
equation on the same principal localization. -/
theorem sparse_unit (i : Fin 10) : IsUnit (localMap i (sparse i)) := by
  have h := congrArg (localMap i) (quadratic_equation i)
  simp only [map_add, map_mul, map_prod, map_pow, map_zero] at h
  have he : (localMap i (root i)) ^ 2 * localMap i (sparse i) =
      -(∏ k : Fin 4, localMap i (coordinate i k)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    exact h
  exact isUnit_of_mul_isUnit_right (he.symm ▸ (isUnit_of_mul_isUnit_right (mul_unit i)).neg)

end OriginalSmoothTargetLocalization
end
end E11Paper1

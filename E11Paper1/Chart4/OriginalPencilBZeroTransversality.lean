module

public import E11Paper1.Chart4.OriginalPencilBZeroSingularity
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

/-! Transversality at the actual B-zero point. Nonzero Jacobian entry only:
no small modification, etale coordinate isomorphism or global gluing is claimed. -/

theorem bZeroRoot_ne_zero : bZeroRoot ≠ 0 := by
  intro h
  have hp := bZeroRoot_pow_four
  rw [h] at hp
  norm_num at hp

theorem bZeroPoint_coordinate_two_ne_zero : bZeroPoint 2 ≠ 0 := by
  simpa [bZeroPoint] using bZeroRoot_ne_zero

theorem originalPencilBZero_sparse_explicit :
    originalPencilSmoothSparsePolynomial 3 =
      X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 +
        X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 := by
  classical
  unfold originalPencilSmoothSparsePolynomial
  simp only [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  erw [Finset.sum_congr rfl (fun v _ => Finset.prod_congr rfl
    (fun k _ => congrArg ((X k : MvPolynomial (Fin 4) ℂ) ^ ·)
      (bZeroChartExponent_spec v k)))]
  simp [Fin.sum_univ_six, Fin.prod_univ_four, bZeroChartExponent] <;> ring

theorem originalPencilBZero_sparse_derivative :
    MvPolynomial.eval bZeroPoint (pderiv 2 (originalPencilSmoothSparsePolynomial 3)) =
      4 * bZeroRoot ^ 3 := by
  rw [originalPencilBZero_sparse_explicit]
  simp [map_add, bZeroPoint]

theorem originalPencilBZero_sparse_derivative_ne_zero :
    MvPolynomial.eval bZeroPoint (pderiv 2 (originalPencilSmoothSparsePolynomial 3)) ≠ 0 := by
  rw [originalPencilBZero_sparse_derivative]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ bZeroRoot_ne_zero)

theorem originalPencilBZero_sparse_derivative_isUnit :
    IsUnit (MvPolynomial.eval bZeroPoint
      (pderiv 2 (originalPencilSmoothSparsePolynomial 3))) :=
  isUnit_iff_ne_zero.mpr originalPencilBZero_sparse_derivative_ne_zero

/-- The derivative's genuine principal open contains the actual coefficient point. -/
theorem bZeroCoefficientPoint_mem_derivativeOpen :
    (⟨RingHom.ker (MvPolynomial.eval bZeroPoint), RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial (Fin 4) ℂ)) ∈
      PrimeSpectrum.basicOpen (pderiv 2 (originalPencilSmoothSparsePolynomial 3)) := by
  exact originalPencilBZero_sparse_derivative_ne_zero

/-- Both chart and global obstructions use the SAME original sparse B and point. -/
theorem originalPencilBZero_transversality_consumer :
    MvPolynomial.eval bZeroPoint (originalPencilSmoothSparsePolynomial 3) = 0 ∧
      bZeroPoint 2 ≠ 0 ∧
      MvPolynomial.eval bZeroPoint (pderiv 2 (originalPencilSmoothSparsePolynomial 3)) ≠ 0 ∧
      ∀ i : Fin 11, bZeroGlobalPoint ∉ Set.range (originalPencilGlobalGraphOpen i) :=
  ⟨bZeroPoint_sparse_eq_zero, bZeroPoint_coordinate_two_ne_zero,
    originalPencilBZero_sparse_derivative_ne_zero, bZeroGlobalPoint_not_mem_any_graphOpen⟩

end
end E11Paper1.Chart4

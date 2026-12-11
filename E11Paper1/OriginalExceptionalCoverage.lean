module

public import E11Paper1.OriginalPencilGlobalQuadraticFamily
public import E11Paper1.OriginalPencilGlobalFaceRanges

@[expose] public section

/-! The actual exceptional original chart is covered by its B-nonzero graph
and its whole overlaps with smooth original charts. No modified global
family or smoothness of the original quadratic target is asserted. -/

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000

theorem originalExceptionalSparse_decomposition :
    originalPencilSparseSection 0 =
      (1 : OriginalPencilConeAlgebra 0) +
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 0) 1)^2 +
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 1) 1)^2 +
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 2) 1)^2 +
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 3) 1)^2 +
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 0) 1 *
        AddMonoidAlgebra.single (originalPencilDualGenerator 0 1) 1 *
        AddMonoidAlgebra.single (originalPencilDualGenerator 0 2) 1)^2 := by
  have h0 : originalPencilSparseExponent 0 0 = 0 := by decide
  have h1 : originalPencilSparseExponent 0 1 =
      2 • (originalPencilDualGenerator 0 0 + originalPencilDualGenerator 0 1 +
        originalPencilDualGenerator 0 2) := by decide
  have h2 : originalPencilSparseExponent 0 2 = 2 • originalPencilDualGenerator 0 1 := by decide
  have h3 : originalPencilSparseExponent 0 3 = 2 • originalPencilDualGenerator 0 3 := by decide
  have h4 : originalPencilSparseExponent 0 4 = 2 • originalPencilDualGenerator 0 2 := by decide
  have h5 : originalPencilSparseExponent 0 5 = 2 • originalPencilDualGenerator 0 0 := by decide
  simp only [originalPencilSparseSection, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, one_mul,
    AddMonoidAlgebra.one_def]
  abel

def originalExceptionalSparseValue : OriginalPencilChartAlgebra 0 :=
  Ideal.Quotient.mk _ (C (originalPencilSparseSection 0))

theorem originalExceptionalSparseValue_decomposition :
    originalExceptionalSparseValue = 1 + originalPencilChartCoordinate 0 0 ^ 2 +
      originalPencilChartCoordinate 0 1 ^ 2 + originalPencilChartCoordinate 0 2 ^ 2 +
      originalPencilChartCoordinate 0 3 ^ 2 +
      (originalPencilChartCoordinate 0 0 * originalPencilChartCoordinate 0 1 *
        originalPencilChartCoordinate 0 2)^2 := by
  have h := congrArg (fun f => Ideal.Quotient.mk
    (Ideal.span {(rawAffinePencilPolynomial (originalPencilCentralSection 0)
      (originalPencilSparseSection 0))}) (C f)) originalExceptionalSparse_decomposition
  simpa only [originalExceptionalSparseValue, originalPencilChartCoordinate,
    map_add, map_mul, map_pow, map_one] using h

/-- No prime containing B can contain all four doubled dual coordinates. -/
theorem originalExceptionalSparse_mem_prime (p : PrimeSpectrum (OriginalPencilChartAlgebra 0))
    (hB : originalExceptionalSparseValue ∈ p.asIdeal) :
    ∃ k : Fin 4, originalPencilChartCoordinate 0 k ∉ p.asIdeal := by
  by_contra h
  have hc : ∀ k : Fin 4, originalPencilChartCoordinate 0 k ∈ p.asIdeal := by
    simpa using h
  have hsum : originalPencilChartCoordinate 0 0 ^ 2 +
      originalPencilChartCoordinate 0 1 ^ 2 + originalPencilChartCoordinate 0 2 ^ 2 +
      originalPencilChartCoordinate 0 3 ^ 2 +
      (originalPencilChartCoordinate 0 0 * originalPencilChartCoordinate 0 1 *
        originalPencilChartCoordinate 0 2)^2 ∈ p.asIdeal := by
    apply p.asIdeal.add_mem
    · exact p.asIdeal.add_mem
        (p.asIdeal.add_mem (p.asIdeal.add_mem (p.asIdeal.pow_mem_of_mem (hc 0) 2 (by decide))
          (p.asIdeal.pow_mem_of_mem (hc 1) 2 (by decide)))
          (p.asIdeal.pow_mem_of_mem (hc 2) 2 (by decide)))
        (p.asIdeal.pow_mem_of_mem (hc 3) 2 (by decide))
    · exact p.asIdeal.pow_mem_of_mem (p.asIdeal.mul_mem_right _
        (p.asIdeal.mul_mem_right _ (hc 0))) 2 (by decide)
  have hOne : (1 : OriginalPencilChartAlgebra 0) ∈ p.asIdeal := by
    have hsub := p.asIdeal.sub_mem hB hsum
    rw [originalExceptionalSparseValue_decomposition] at hsub
    convert hsub using 1
    ring
  exact p.isPrime.one_notMem hOne

end
end E11Paper1

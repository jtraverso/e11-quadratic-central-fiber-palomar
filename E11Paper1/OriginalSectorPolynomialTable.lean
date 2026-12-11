module

public import E11Paper1.OriginalPencilSmoothCoordinates

@[expose] public section

/-! Literal sparse exponents for every smooth ORIGINAL sector. The table is
checked from the frozen lattice rays and Cartier shifts, without numerical
sampling. Equality of sparse sections is used only when proved below. -/

namespace E11Paper1
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace OriginalSectorTable

def exponents : Fin 10 → Fin 6 → Fin 4 → ℕ :=
  ![![![0,0,0,2], ![4,4,4,0], ![0,4,0,0], ![0,0,0,0], ![0,0,4,0], ![4,0,0,4]],
    ![![0,0,2,2], ![4,4,0,0], ![4,0,0,4], ![0,0,0,0], ![0,4,0,0], ![0,0,4,0]],
    ![![0,2,2,2], ![4,0,0,0], ![0,0,0,4], ![0,0,0,0], ![4,0,4,0], ![0,4,0,0]],
    ![![0,0,0,2], ![4,4,0,0], ![0,4,0,0], ![0,0,4,0], ![0,0,0,0], ![4,0,0,4]],
    ![![0,0,2,2], ![4,0,0,0], ![4,0,0,4], ![0,4,0,0], ![0,0,0,0], ![0,0,4,0]],
    ![![0,0,0,2], ![4,4,0,0], ![0,0,0,0], ![0,0,4,0], ![0,4,0,0], ![4,0,0,4]],
    ![![0,0,2,2], ![4,0,0,0], ![0,0,0,0], ![0,4,0,0], ![4,0,0,4], ![0,0,4,0]],
    ![![0,0,0,2], ![4,4,0,0], ![4,0,0,4], ![0,0,4,0], ![0,4,0,0], ![0,0,0,0]],
    ![![0,0,2,2], ![4,0,0,0], ![0,0,0,4], ![0,4,0,0], ![4,0,4,0], ![0,0,0,0]],
    ![![0,2,2,2], ![0,0,0,0], ![0,0,0,4], ![4,0,0,0], ![0,0,4,0], ![0,4,0,0]]]

theorem exponent_spec (i : Fin 10) (v : DeltaVertex) (k : Fin 4) :
    originalPencilSmoothExponentEquiv i (originalPencilSparseExponent i.succ v) k =
      exponents i v k := by
  apply Int.ofNat_inj.mp
  rw [originalPencilSmoothExponentEquiv_apply]
  revert i v k
  decide

theorem sparse_eq_table (i : Fin 10) : originalPencilSmoothSparsePolynomial i =
    ∑ v : Fin 6, ∏ k : Fin 4, (X k : MvPolynomial (Fin 4) ℂ) ^ exponents i v k := by
  classical
  unfold originalPencilSmoothSparsePolynomial
  simp only [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  erw [Finset.sum_congr rfl (fun v _ => Finset.prod_congr rfl
    (fun k _ => congrArg ((X k : MvPolynomial (Fin 4) ℂ) ^ ·) (exponent_spec i v k)))]

theorem sector6_eq_sector4 :
    originalPencilSmoothSparsePolynomial 5 = originalPencilSmoothSparsePolynomial 3 := by
  rw [sparse_eq_table 5, sparse_eq_table 3]
  simp [Fin.sum_univ_six, Fin.prod_univ_four, exponents]; ring

theorem sector8_eq_sector4 :
    originalPencilSmoothSparsePolynomial 7 = originalPencilSmoothSparsePolynomial 3 := by
  rw [sparse_eq_table 7, sparse_eq_table 3]
  simp [Fin.sum_univ_six, Fin.prod_univ_four, exponents]; ring

def sector : Fin 2 → Fin 10 := ![5, 7]

theorem sector_sparse_eq (k : Fin 2) : originalPencilSmoothSparsePolynomial (sector k) =
    originalPencilSmoothSparsePolynomial 3 := by
  fin_cases k
  · exact sector6_eq_sector4
  · exact sector8_eq_sector4

theorem sector_excludes_existing (k : Fin 2) : sector k ≠ 0 ∧ sector k ≠ 3 := by
  fin_cases k <;> decide

end OriginalSectorTable
end
end E11Paper1

module

public import E11Paper1.Chart4.OriginalPencilBZeroSecondModification

@[expose] public section

/-!
# Smoothness of the final ordered B-zero modification charts (before base change)
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem domain_four_ne_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] :
    (4 : D) ≠ 0 := by
  have : algebraMap ℂ D 4 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ D).injective).mpr (by norm_num)
  rwa [map_ofNat] at this

theorem domain_two_ne_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] :
    (2 : D) ≠ 0 := by
  have : algebraMap ℂ D 2 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ D).injective).mpr (by norm_num)
  rwa [map_ofNat] at this

/-! ## The R54 sparse incidence chart is smooth -/

def bZeroSparseJacobianVars : Fin 2 → Fin 2 → Fin 6 := ![![0, 4], ![5, 4]]

theorem bZeroSparseMinor0 :
    jacobianMinor (bZeroIncidenceRelations .sparse) (bZeroSparseJacobianVars 0) =
      1 - X 5 * (4 * X 0 ^ 3 * (X 1 ^ 4 + X 3 ^ 4)) := by
  rw [jacobianMinor, Matrix.det_fin_two]
  simp [bZeroIncidenceRelations, bZeroSparseJacobianVars,
    BZeroSaturationTask.ambientSparse_explicit, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X]
  ring

theorem bZeroSparseMinor1 :
    jacobianMinor (bZeroIncidenceRelations .sparse) (bZeroSparseJacobianVars 1) =
      -bZeroIncidenceAmbientSparse := by
  rw [jacobianMinor, Matrix.det_fin_two]
  simp [bZeroIncidenceRelations, bZeroSparseJacobianVars,
    BZeroSaturationTask.ambientSparse_explicit, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X]

/-- **The R54 B-side (sparse) incidence chart is smooth over `ℂ`.** -/
theorem bZeroSparseChart_smooth : Algebra.Smooth ℂ (BZeroIncidenceChartRing .sparse) := by
  refine jacobianQuotient_smooth_of_cover (bZeroIncidenceRelations .sparse)
    bZeroSparseJacobianVars (fun i => by fin_cases i <;> decide) ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  have h0 := hall 0
  have h1 := hall 1
  rw [bZeroSparseMinor0] at h0
  rw [bZeroSparseMinor1] at h1
  have r0 := hrel 0
  simp [bZeroIncidenceRelations] at r0
  simp at h0 h1
  rw [h1, zero_mul, sub_zero] at r0
  rw [r0] at h0
  simp at h0

theorem mul_four_eq_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] {a : D}
    (h : 4 * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left domain_four_ne_zero

theorem mul_two_eq_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] {a : D}
    (h : 2 * a = 0) : a = 0 :=
  (mul_eq_zero.mp h).resolve_left domain_two_ne_zero

/-! ## The slope chart of the second centre is smooth -/

def bZeroSecondSlopeVars : Fin 5 → Fin 2 → Fin 6 :=
  ![![0, 4], ![1, 4], ![2, 4], ![3, 4], ![5, 4]]

theorem bZeroSecondSlopeVars_injective (i : Fin 5) :
    Function.Injective (bZeroSecondSlopeVars i) := by
  fin_cases i <;> decide

theorem bZeroSecondSlope_minors :
    jacobianMinor (bZeroSecondRelations .slope) (bZeroSecondSlopeVars 0) =
      4 * X 0 ^ 3 * ((X 5 * X 1) ^ 4 + X 3 ^ 4) - X 5 ∧
    jacobianMinor (bZeroSecondRelations .slope) (bZeroSecondSlopeVars 1) =
      4 * X 5 * (X 5 * X 1) ^ 3 * (X 0 ^ 4 + 1) ∧
    jacobianMinor (bZeroSecondRelations .slope) (bZeroSecondSlopeVars 2) =
      4 * X 2 ^ 3 ∧
    jacobianMinor (bZeroSecondRelations .slope) (bZeroSecondSlopeVars 3) =
      2 * X 3 * (1 + 2 * X 0 ^ 4 * X 3 ^ 2) ∧
    jacobianMinor (bZeroSecondRelations .slope) (bZeroSecondSlopeVars 4) =
      4 * X 1 * (X 5 * X 1) ^ 3 * (X 0 ^ 4 + 1) - X 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [jacobianMinor, Matrix.det_fin_two]
    simp [bZeroSecondRelations, bZeroSecondSlopeVars,
      BZeroSaturationTask.ambientSparse_explicit, BZeroSaturationTask.substVar,
      Function.update, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    try ring

theorem bZeroSecondSlope_relation0 :
    bZeroSecondRelations .slope 0 = X 3 ^ 2 + X 0 ^ 4 * (X 5 * X 1) ^ 4 +
      (X 5 * X 1) ^ 4 + 1 + X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 - X 0 * X 5 := by
  simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update]

/-- **The slope chart (`x1 = h*h₂`) of the second ordered centre is smooth over `ℂ`.** -/
theorem bZeroSecondSlopeChart_smooth : Algebra.Smooth ℂ (BZeroSecondChartRing .slope) := by
  refine jacobianQuotient_smooth_of_cover (bZeroSecondRelations .slope)
    bZeroSecondSlopeVars bZeroSecondSlopeVars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroSecondSlope_minors
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m3 := hall 3
  have m5 := hall 4
  rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e3] at m3; rw [e4] at m5
  have r := hrel 0
  rw [bZeroSecondSlope_relation0] at r
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat, map_one] at m0 m1 m2 m3 m5 r
  have hQ : u 0 * u 5 = 0 := by linear_combination u 1 * m1 - u 5 * m5
  have hu0 : u 0 = 0 := by
    rcases mul_eq_zero.mp hQ with h | h
    · exact h
    · rw [h] at m5; linear_combination -m5
  rw [hu0] at m0 m3 r
  have hu2 : u 2 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
    (mul_four_eq_zero (by linear_combination m2))
  have hu3 : u 3 = 0 := mul_two_eq_zero (by linear_combination m3)
  have hu5 : u 5 = 0 := by linear_combination -m0
  rw [hu2, hu3, hu5] at r
  exact one_ne_zero (by linear_combination r)

/-! ## Chart-4 elimination steps (the sparse section `B₄` of ORIGINAL chart 4) -/

theorem bZero4_ten_ne_zero {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] :
    (10 : D) ≠ 0 := by
  have : algebraMap ℂ D 10 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ D).injective).mpr (by norm_num)
  rwa [map_ofNat] at this

/-- From `x3² + 1 + x0⁴x3⁴ = 0`, `4x0³x3⁴ = 0`, `∂₃ = 0`: impossible. -/
theorem bZero4_base_contradiction {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (x0 x3 : D) (r : x3 ^ 2 + 1 + x0 ^ 4 * x3 ^ 4 = 0) (m0 : 4 * x0 ^ 3 * x3 ^ 4 = 0)
    (m3 : 2 * x3 + 4 * x0 ^ 4 * x3 ^ 3 = 0) : False :=
  domain_four_ne_zero (D := D) (by linear_combination 4 * r - 2 * x3 * m3 + x0 * m0)

/-- **Final chart-4 step.**  No point of a domain on `x2 = 0` satisfies
`B₄ = x3² + x0⁴x1⁴ + x1⁴ + 1 + x0⁴x3⁴ = 0`, `∂₀B₄ = ∂₃B₄ = 0` and `x1⁴(x0⁴+1) = 0`. -/
theorem bZero4_final_contradiction {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (x0 x1 x3 : D) (r : x3 ^ 2 + x0 ^ 4 * x1 ^ 4 + x1 ^ 4 + 1 + x0 ^ 4 * x3 ^ 4 = 0)
    (m0 : 4 * x0 ^ 3 * (x1 ^ 4 + x3 ^ 4) = 0)
    (m3 : 2 * x3 + 4 * x0 ^ 4 * x3 ^ 3 = 0) (h1 : x1 ^ 4 * (x0 ^ 4 + 1) = 0) : False := by
  rcases mul_eq_zero.mp h1 with h | h
  · have hx1 : x1 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h
    subst hx1
    exact bZero4_base_contradiction x0 x3 (by linear_combination r) (by linear_combination m0) m3
  · apply bZero4_ten_ne_zero (D := D)
    linear_combination (10 - 4 * x3 ^ 2) * r - (3 - x3 ^ 2) * x3 * m3 +
      (-(10 - 4 * x3 ^ 2) * (x1 ^ 4 + x3 ^ 4) + 4 * (3 - x3 ^ 2) * x3 ^ 4) * h

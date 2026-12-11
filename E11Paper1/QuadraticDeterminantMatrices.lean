module

public import E11Paper1.QuadraticInvariantSemigroup
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

namespace E11Paper1

/-!
# Determinants of the diagonal quadratic-chart actions

The phase encodings used by the finite character checks are realized here as
actual diagonal matrices.  Their determinants are proved to be one over
`ℤ` for the sign actions and over `ℂ` for the E11 fourth-root action.
-/

def smoothPhaseDiagonalMatrix {r : ℕ} (q : Fin r → Fin 2) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.diagonal fun i => (-1 : ℤ) ^ (q i : ℕ)

theorem smoothPhaseDiagonalMatrix_det {r : ℕ} (q : Fin r → Fin 2) :
    (smoothPhaseDiagonalMatrix q).det =
      (-1 : ℤ) ^ (∑ i, (q i : ℕ)) := by
  rw [smoothPhaseDiagonalMatrix, Matrix.det_diagonal]
  simpa using
    (Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (q i : ℕ)) (-1 : ℤ))

theorem smoothDetOnePhase_matrix_det_one {r : ℕ} (q : Fin r → Fin 2)
    (hq : q ∈ smoothDetOnePhases r) :
    (smoothPhaseDiagonalMatrix q).det = 1 := by
  have hzero := smoothDetOnePhases_have_determinantExponent_zero q hq
  change (∑ i, (q i : ℕ)) % 2 = 0 at hzero
  rw [smoothPhaseDiagonalMatrix_det, neg_one_pow_eq_pow_mod_two, hzero]
  norm_num

/-- Every certified smooth sign phase defines an actual element of the
special linear group over `ℤ`. -/
def smoothDetOnePhaseSL {r : ℕ} (q : Fin r → Fin 2)
    (hq : q ∈ smoothDetOnePhases r) :
    Matrix.SpecialLinearGroup (Fin r) ℤ :=
  ⟨smoothPhaseDiagonalMatrix q, smoothDetOnePhase_matrix_det_one q hq⟩

@[simp]
theorem smoothDetOnePhaseSL_coe {r : ℕ} (q : Fin r → Fin 2)
    (hq : q ∈ smoothDetOnePhases r) :
    (smoothDetOnePhaseSL q hq : Matrix (Fin r) (Fin r) ℤ) =
      smoothPhaseDiagonalMatrix q := rfl

def e11PhaseDiagonalMatrix (q : Fin 4 → Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i => Complex.I ^ (q i : ℕ)

theorem e11PhaseDiagonalMatrix_det (q : Fin 4 → Fin 4) :
    (e11PhaseDiagonalMatrix q).det =
      Complex.I ^ (∑ i, (q i : ℕ)) := by
  rw [e11PhaseDiagonalMatrix, Matrix.det_diagonal]
  simpa using
    (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun i => (q i : ℕ)) Complex.I)

theorem complex_I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
  norm_num

theorem complex_I_pow_eq_one_of_mod_four_eq_zero (n : ℕ)
    (hn : n % 4 = 0) : Complex.I ^ n = 1 := by
  have hdiv : 4 ∣ n := Nat.dvd_of_mod_eq_zero hn
  obtain ⟨k, rfl⟩ := hdiv
  rw [pow_mul, complex_I_pow_four, one_pow]

theorem e11Phase_matrix_det_one (q : Fin 4 → Fin 4)
    (hq : q ∈ e11DiagonalPhases) :
    (e11PhaseDiagonalMatrix q).det = 1 := by
  rw [e11PhaseDiagonalMatrix_det]
  apply complex_I_pow_eq_one_of_mod_four_eq_zero
  exact e11DiagonalPhases_have_determinantExponent_zero q hq

/-- Every certified E11 fourth-root phase defines an actual element of the
complex special linear group. -/
def e11PhaseSL (q : Fin 4 → Fin 4) (hq : q ∈ e11DiagonalPhases) :
    Matrix.SpecialLinearGroup (Fin 4) ℂ :=
  ⟨e11PhaseDiagonalMatrix q, e11Phase_matrix_det_one q hq⟩

@[simp]
theorem e11PhaseSL_coe (q : Fin 4 → Fin 4)
    (hq : q ∈ e11DiagonalPhases) :
    (e11PhaseSL q hq : Matrix (Fin 4) (Fin 4) ℂ) =
      e11PhaseDiagonalMatrix q := rfl

end E11Paper1

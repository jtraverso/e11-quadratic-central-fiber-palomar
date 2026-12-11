module

public import E11Paper1.QuadraticPhaseGroups

@[expose] public section

namespace E11Paper1

/-!
# Special-linear representations of the quadratic phase groups

Addition of phase exponents is proved to coincide with multiplication of the
associated diagonal matrices.  The resulting maps from the multiplicative
versions of the finite phase groups are therefore genuine group
representations in special linear groups.
-/

theorem smoothPhaseDiagonalMatrix_add {r : ℕ}
    (q p : Fin r → Fin 2) :
    smoothPhaseDiagonalMatrix (q + p) =
      smoothPhaseDiagonalMatrix q * smoothPhaseDiagonalMatrix p := by
  rw [smoothPhaseDiagonalMatrix, smoothPhaseDiagonalMatrix,
    smoothPhaseDiagonalMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change (-1 : ℤ) ^ (((q i + p i : Fin 2) : ℕ)) = _
  rw [Fin.val_add, ← pow_add]
  exact (neg_one_pow_eq_pow_mod_two ((q i : ℕ) + (p i : ℕ))).symm

theorem complex_I_pow_mod_four (n : ℕ) :
    Complex.I ^ n = Complex.I ^ (n % 4) :=
  pow_eq_pow_mod n complex_I_pow_four

theorem e11PhaseDiagonalMatrix_add (q p : Fin 4 → Fin 4) :
    e11PhaseDiagonalMatrix (q + p) =
      e11PhaseDiagonalMatrix q * e11PhaseDiagonalMatrix p := by
  rw [e11PhaseDiagonalMatrix, e11PhaseDiagonalMatrix,
    e11PhaseDiagonalMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  change Complex.I ^ (((q i + p i : Fin 4) : ℕ)) = _
  rw [Fin.val_add, ← pow_add]
  exact (complex_I_pow_mod_four ((q i : ℕ) + (p i : ℕ))).symm

theorem smoothPhaseDiagonalMatrix_injective {r : ℕ} :
    Function.Injective
      (smoothPhaseDiagonalMatrix : (Fin r → Fin 2) → Matrix (Fin r) (Fin r) ℤ) := by
  intro q p hqp
  funext i
  have hii := congrArg (fun M => M i i) hqp
  simp [smoothPhaseDiagonalMatrix] at hii
  apply Fin.ext
  have hq0 : 0 ≤ (q i).val := Nat.zero_le _
  have hp0 : 0 ≤ (p i).val := Nat.zero_le _
  have hq2 : (q i).val < 2 := (q i).isLt
  have hp2 : (p i).val < 2 := (p i).isLt
  interval_cases hqi : (q i).val using hq0, hq2 <;>
    interval_cases hpi : (p i).val using hp0, hp2 <;> simp_all

theorem e11PhaseDiagonalMatrix_injective :
    Function.Injective e11PhaseDiagonalMatrix := by
  intro q p hqp
  funext i
  have hii := congrArg (fun M => M i i) hqp
  simp [e11PhaseDiagonalMatrix] at hii
  apply Fin.ext
  have hq0 : 0 ≤ (q i).val := Nat.zero_le _
  have hp0 : 0 ≤ (p i).val := Nat.zero_le _
  have hq4 : (q i).val < 4 := (q i).isLt
  have hp4 : (p i).val < 4 := (p i).isLt
  interval_cases hqi : (q i).val using hq0, hq4 <;>
    interval_cases hpi : (p i).val using hp0, hp4 <;>
    simp_all [pow_succ, Complex.I_mul_I]
  all_goals
    have hparts := congrArg (fun z : ℂ => (z.re, z.im)) hii
    norm_num at hparts

def smoothPhaseGroupOneSLHom :
    Multiplicative smoothDetOnePhaseGroupOne →*
      Matrix.SpecialLinearGroup (Fin 1) ℤ where
  toFun q := smoothPhaseGroupOneSL q.toAdd
  map_one' := by
    apply Subtype.ext
    simp [smoothPhaseGroupOneSL, smoothDetOnePhaseSL,
      smoothPhaseDiagonalMatrix]
  map_mul' q p := by
    apply Subtype.ext
    change smoothPhaseDiagonalMatrix
      ((q.toAdd : Fin 1 → Fin 2) + (p.toAdd : Fin 1 → Fin 2)) = _
    exact smoothPhaseDiagonalMatrix_add (q.toAdd : Fin 1 → Fin 2)
      (p.toAdd : Fin 1 → Fin 2)

def smoothPhaseGroupTwoSLHom :
    Multiplicative smoothDetOnePhaseGroupTwo →*
      Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun q := smoothPhaseGroupTwoSL q.toAdd
  map_one' := by
    apply Subtype.ext
    simp [smoothPhaseGroupTwoSL, smoothDetOnePhaseSL,
      smoothPhaseDiagonalMatrix]
  map_mul' q p := by
    apply Subtype.ext
    change smoothPhaseDiagonalMatrix
      ((q.toAdd : Fin 2 → Fin 2) + (p.toAdd : Fin 2 → Fin 2)) = _
    exact smoothPhaseDiagonalMatrix_add (q.toAdd : Fin 2 → Fin 2)
      (p.toAdd : Fin 2 → Fin 2)

def smoothPhaseGroupThreeSLHom :
    Multiplicative smoothDetOnePhaseGroupThree →*
      Matrix.SpecialLinearGroup (Fin 3) ℤ where
  toFun q := smoothPhaseGroupThreeSL q.toAdd
  map_one' := by
    apply Subtype.ext
    simp [smoothPhaseGroupThreeSL, smoothDetOnePhaseSL,
      smoothPhaseDiagonalMatrix]
  map_mul' q p := by
    apply Subtype.ext
    change smoothPhaseDiagonalMatrix
      ((q.toAdd : Fin 3 → Fin 2) + (p.toAdd : Fin 3 → Fin 2)) = _
    exact smoothPhaseDiagonalMatrix_add (q.toAdd : Fin 3 → Fin 2)
      (p.toAdd : Fin 3 → Fin 2)

def smoothPhaseGroupFourSLHom :
    Multiplicative smoothDetOnePhaseGroupFour →*
      Matrix.SpecialLinearGroup (Fin 4) ℤ where
  toFun q := smoothPhaseGroupFourSL q.toAdd
  map_one' := by
    apply Subtype.ext
    simp [smoothPhaseGroupFourSL, smoothDetOnePhaseSL,
      smoothPhaseDiagonalMatrix]
  map_mul' q p := by
    apply Subtype.ext
    change smoothPhaseDiagonalMatrix
      ((q.toAdd : Fin 4 → Fin 2) + (p.toAdd : Fin 4 → Fin 2)) = _
    exact smoothPhaseDiagonalMatrix_add (q.toAdd : Fin 4 → Fin 2)
      (p.toAdd : Fin 4 → Fin 2)

def e11PhaseGroupSLHom :
    Multiplicative e11DiagonalPhaseGroup →*
      Matrix.SpecialLinearGroup (Fin 4) ℂ where
  toFun q := e11PhaseGroupSL q.toAdd
  map_one' := by
    apply Subtype.ext
    simp [e11PhaseGroupSL, e11PhaseSL, e11PhaseDiagonalMatrix]
  map_mul' q p := by
    apply Subtype.ext
    change e11PhaseDiagonalMatrix
      ((q.toAdd : Fin 4 → Fin 4) + (p.toAdd : Fin 4 → Fin 4)) = _
    exact e11PhaseDiagonalMatrix_add (q.toAdd : Fin 4 → Fin 4)
      (p.toAdd : Fin 4 → Fin 4)

theorem smoothPhaseGroupOneSLHom_injective :
    Function.Injective smoothPhaseGroupOneSLHom := by
  intro q p hqp
  apply Multiplicative.ext
  apply Subtype.ext
  apply smoothPhaseDiagonalMatrix_injective
  exact congrArg Subtype.val hqp

theorem smoothPhaseGroupTwoSLHom_injective :
    Function.Injective smoothPhaseGroupTwoSLHom := by
  intro q p hqp
  apply Multiplicative.ext
  apply Subtype.ext
  apply smoothPhaseDiagonalMatrix_injective
  exact congrArg Subtype.val hqp

theorem smoothPhaseGroupThreeSLHom_injective :
    Function.Injective smoothPhaseGroupThreeSLHom := by
  intro q p hqp
  apply Multiplicative.ext
  apply Subtype.ext
  apply smoothPhaseDiagonalMatrix_injective
  exact congrArg Subtype.val hqp

theorem smoothPhaseGroupFourSLHom_injective :
    Function.Injective smoothPhaseGroupFourSLHom := by
  intro q p hqp
  apply Multiplicative.ext
  apply Subtype.ext
  apply smoothPhaseDiagonalMatrix_injective
  exact congrArg Subtype.val hqp

theorem e11PhaseGroupSLHom_injective :
    Function.Injective e11PhaseGroupSLHom := by
  intro q p hqp
  apply Multiplicative.ext
  apply Subtype.ext
  apply e11PhaseDiagonalMatrix_injective
  exact congrArg Subtype.val hqp

end E11Paper1

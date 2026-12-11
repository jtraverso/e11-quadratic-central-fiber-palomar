module

public import E11Paper1.BZeroEtaleTask

@[expose] public section

/-!
# Proofs of the four B-zero etale coordinate goals (T1-F subgate, revision 49)

All four exact propositions of `E11Paper1.BZeroEtaleTask` are proved from ONE explicit
witness `bZeroCoordinatePresentation`.  Its ring isomorphism `coordinateEquiv` is
`RingEquiv.ofRingHom forward backward _ _`, where

* `forward : pair.Ring →+* OriginalOpen` is the standard-etale lift sending the root `X`
  to the original coordinate `x₂` (base coordinates `(x₀,x₁,x₃,b) ↦ (x₀,x₁,x₃,B)`), and
* `backward : OriginalOpen →+* pair.Ring` is the localization lift of the substitution
  `(x₀,x₁,x₂,x₃) ↦ (x₀,x₁,X,x₃)` on the ACTUAL original coefficient ring.

Both composites are proved to be the identity.  Nothing about smoothness of the singular
original hypersurface `q + tB` is claimed: etaleness is that of `OriginalOpen` over the new
coordinate base `BaseOpen` along `baseMap`.
-/

namespace E11Paper1.BZeroEtaleTask
noncomputable section
open MvPolynomial Polynomial

/-- `B = a * x₂⁴ + (x₃² + x₁⁴ + 1 + x₀⁴ x₃⁴)` with `a = 1 + x₀⁴ x₁⁴`. -/
theorem sparse_split :
    originalPencilSmoothSparsePolynomial 0 =
      originalLeading * MvPolynomial.X 2 ^ 4 +
        (MvPolynomial.X 3 ^ 2 + MvPolynomial.X 1 ^ 4 + 1 +
          MvPolynomial.X 0 ^ 4 * MvPolynomial.X 3 ^ 4) := by
  rw [originalPencilBZero_sparse_explicit, originalLeading]
  ring

/-- `∂B/∂x₂ = a * 4 x₂³`. -/
theorem pderiv_sparse :
    pderiv 2 (originalPencilSmoothSparsePolynomial 0) =
      originalLeading * (4 * MvPolynomial.X 2 ^ 3) := by
  rw [originalPencilBZero_sparse_explicit, originalLeading]
  simp [map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  ring

theorem quartic_derivative : quartic.derivative = 4 * Polynomial.X ^ 3 := by
  rw [quartic, derivative_add, derivative_C, add_zero, derivative_X_pow]
  congr 1

theorem originalOpenElement_eq :
    originalOpenElement =
      originalLeading ^ 2 * (4 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 2) := by
  rw [originalOpenElement, pderiv_sparse]
  ring

theorem coordinateSubstitution_leading :
    coordinateSubstitution leading = originalLeading := by
  simp [coordinateSubstitution, leading, originalLeading]

theorem coordinateSubstitution_residual :
    coordinateSubstitution residual =
      MvPolynomial.X 3 ^ 2 + MvPolynomial.X 1 ^ 4 + 1 +
        MvPolynomial.X 0 ^ 4 * MvPolynomial.X 3 ^ 4 - originalPencilSmoothSparsePolynomial 0 := by
  simp [coordinateSubstitution, residual]

theorem isUnit_open_factors :
    IsUnit (algebraMap OriginalCoefficients OriginalOpen originalLeading) ∧
      IsUnit (algebraMap OriginalCoefficients OriginalOpen
        (4 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 2)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := OriginalOpen) originalOpenElement
  have e := congrArg (algebraMap OriginalCoefficients OriginalOpen) originalOpenElement_eq
  rw [e, map_mul, map_pow] at h
  exact ⟨(isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_left h),
    isUnit_of_mul_isUnit_right h⟩

def baseMap : BaseOpen →+* OriginalOpen :=
  IsLocalization.Away.lift leading (g := coordinateSubstitutionOpen) (by
    simpa [coordinateSubstitutionOpen, coordinateSubstitution_leading] using
      isUnit_open_factors.1)

theorem baseMap_comp : baseMap.comp (algebraMap Base BaseOpen) = coordinateSubstitutionOpen :=
  IsLocalization.lift_comp _

theorem baseMap_algebraMap (r : Base) :
    baseMap (algebraMap Base BaseOpen r) = algebraMap OriginalCoefficients OriginalOpen
      (coordinateSubstitution r) :=
  RingHom.congr_fun baseMap_comp r

theorem baseMap_invSelf :
    baseMap (IsLocalization.Away.invSelf leading) *
      algebraMap OriginalCoefficients OriginalOpen originalLeading = 1 := by
  have := congrArg baseMap (IsLocalization.Away.mul_invSelf (S := BaseOpen) leading)
  rw [map_mul, map_one, baseMap_algebraMap, coordinateSubstitution_leading] at this
  rw [mul_comm]; exact this

def pair : StandardEtalePair BaseOpen where
  f := quartic
  monic_f := Polynomial.monic_X_pow_add_C _ (by norm_num)
  g := quartic.derivative * Polynomial.X
  cond := ⟨Polynomial.X, 0, 1, by ring⟩

abbrev rootO : OriginalOpen := algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2)

theorem hasMap_rootO : @StandardEtalePair.HasMap BaseOpen OriginalOpen _ _ baseMap.toAlgebra
    pair rootO := by
  letI := baseMap.toAlgebra
  constructor
  · have hB := congrArg (algebraMap OriginalCoefficients OriginalOpen) sparse_split
    have hu := baseMap_invSelf
    simp only [pair, quartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one] at hB ⊢
    rw [RingHom.algebraMap_toAlgebra, baseMap_algebraMap, coordinateSubstitution_residual]
    simp only [map_add, map_mul, map_pow, map_sub, map_one] at hB ⊢
    linear_combination (-baseMap (IsLocalization.Away.invSelf leading)) * hB - rootO ^ 4 * hu
  · have h := isUnit_open_factors.2
    show IsUnit (Polynomial.aeval rootO (quartic.derivative * Polynomial.X))
    rw [quartic_derivative]
    simp only [map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h ⊢
    exact h

abbrev baseP (i : Fin 4) : pair.Ring :=
  algebraMap BaseOpen pair.Ring (algebraMap Base BaseOpen (MvPolynomial.X i))

def backwardPoly : OriginalCoefficients →+* pair.Ring :=
  MvPolynomial.eval₂Hom
    ((algebraMap BaseOpen pair.Ring).comp ((algebraMap Base BaseOpen).comp MvPolynomial.C))
    ![baseP 0, baseP 1, pair.X, baseP 2]

theorem backwardPoly_leading :
    backwardPoly originalLeading = algebraMap BaseOpen pair.Ring (algebraMap Base BaseOpen leading) := by
  simp [backwardPoly, originalLeading, leading]

theorem isUnit_backwardPoly_open : IsUnit (backwardPoly originalOpenElement) := by
  rw [originalOpenElement_eq, map_mul, map_pow, backwardPoly_leading]
  refine (IsUnit.pow _ ((IsLocalization.Away.algebraMap_isUnit leading).map _)).mul ?_
  have h := (StandardEtalePair.hasMap_X (P := pair)).2
  have e : backwardPoly (4 * MvPolynomial.X 2 ^ 3 * MvPolynomial.X 2) =
      Polynomial.aeval pair.X pair.g := by
    show _ = Polynomial.aeval pair.X (quartic.derivative * Polynomial.X)
    rw [quartic_derivative]
    simp only [map_mul, map_pow, Polynomial.aeval_X, map_ofNat (Polynomial.aeval pair.X) 4]
    simp [backwardPoly]
  rw [e]; exact h

def backward : OriginalOpen →+* pair.Ring :=
  IsLocalization.Away.lift originalOpenElement isUnit_backwardPoly_open

theorem backward_algebraMap (p : OriginalCoefficients) :
    backward (algebraMap OriginalCoefficients OriginalOpen p) = backwardPoly p :=
  IsLocalization.lift_eq _ _

def forward : pair.Ring →+* OriginalOpen :=
  letI := baseMap.toAlgebra
  (pair.lift rootO hasMap_rootO).toRingHom

theorem forward_algebraMap (r : BaseOpen) :
    forward (algebraMap BaseOpen pair.Ring r) = baseMap r := by
  letI := baseMap.toAlgebra
  exact (pair.lift rootO hasMap_rootO).commutes r

theorem forward_X : forward pair.X = rootO := by
  letI := baseMap.toAlgebra
  exact pair.lift_X rootO hasMap_rootO

theorem forward_comp_backward : forward.comp backward = RingHom.id OriginalOpen := by
  apply IsLocalization.ringHom_ext (Submonoid.powers originalOpenElement)
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [backward_algebraMap, backwardPoly, forward_algebraMap, baseMap_algebraMap,
      coordinateSubstitution]
  · intro i
    fin_cases i <;>
      simp [backward_algebraMap, backwardPoly, forward_algebraMap, baseMap_algebraMap,
        coordinateSubstitution, forward_X]

theorem backward_comp_baseMap : backward.comp baseMap = algebraMap BaseOpen pair.Ring := by
  apply IsLocalization.ringHom_ext (Submonoid.powers leading)
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [backward_algebraMap, backwardPoly, baseMap_algebraMap, coordinateSubstitution]
  · intro i
    fin_cases i
    · simp [backward_algebraMap, backwardPoly, baseMap_algebraMap, coordinateSubstitution]
    · simp [backward_algebraMap, backwardPoly, baseMap_algebraMap, coordinateSubstitution]
    · simp [backward_algebraMap, backwardPoly, baseMap_algebraMap, coordinateSubstitution]
    · simp only [RingHom.comp_apply, baseMap_algebraMap, backward_algebraMap]
      have hroot : Polynomial.aeval pair.X quartic = 0 := (StandardEtalePair.hasMap_X (P := pair)).1
      have hv := congrArg (algebraMap BaseOpen pair.Ring)
        (IsLocalization.Away.mul_invSelf (S := BaseOpen) leading)
      rw [map_mul, map_one] at hv
      have hc : coordinateSubstitution (MvPolynomial.X 3) = originalPencilSmoothSparsePolynomial 0 := by
        simp [coordinateSubstitution]
      rw [show (⟨3, by norm_num⟩ : Fin 4) = 3 from rfl, hc, sparse_split, map_add, map_mul,
        map_pow, backwardPoly_leading]
      simp only [quartic, residual, map_add, map_mul, map_pow, map_sub, map_one,
        Polynomial.aeval_X, Polynomial.aeval_C] at hroot
      simp only [backwardPoly, map_add, map_mul, map_pow, map_one, MvPolynomial.eval₂Hom_X']
      simp only [Matrix.cons_val, baseP] at hroot ⊢
      linear_combination
        (algebraMap BaseOpen pair.Ring (algebraMap Base BaseOpen leading)) * hroot -
        (baseP 2 ^ 2 + baseP 1 ^ 4 + 1 + baseP 0 ^ 4 * baseP 2 ^ 4 - baseP 3) * hv

theorem backward_comp_forward : backward.comp forward = RingHom.id pair.Ring := by
  letI := baseMap.toAlgebra
  let bA : OriginalOpen →ₐ[BaseOpen] pair.Ring :=
    { backward with
      commutes' := fun r => RingHom.congr_fun backward_comp_baseMap r }
  have h : bA.comp (pair.lift rootO hasMap_rootO) = AlgHom.id BaseOpen pair.Ring := by
    apply StandardEtalePair.hom_ext
    simp only [AlgHom.comp_apply, StandardEtalePair.lift_X, AlgHom.id_apply]
    show backward rootO = pair.X
    simp [rootO, backward_algebraMap, backwardPoly]
  exact congrArg AlgHom.toRingHom h

def coordinateEquiv : pair.Ring ≃+* OriginalOpen :=
  RingEquiv.ofRingHom forward backward forward_comp_backward backward_comp_forward

def bZeroCoordinatePresentation : CoordinatePresentation where
  baseMap := baseMap
  baseMap_on_coefficients := baseMap_comp
  pair := pair
  pair_f := rfl
  pair_g := rfl
  equiv := coordinateEquiv
  equiv_on_base := forward_algebraMap
  equiv_on_root := forward_X

theorem presentation_etale (p : CoordinatePresentation) :
    @Algebra.Etale BaseOpen OriginalOpen _ _ p.baseMap.toAlgebra := by
  letI := p.baseMap.toAlgebra
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := p.equiv) p.equiv_on_base)

/-! ### The four goals -/

theorem coordinateGoal : CoordinateGoal := ⟨bZeroCoordinatePresentation⟩

theorem pointGoal : PointGoal := by
  unfold PointGoal
  rw [originalOpenElement, map_mul, map_mul, originalPencilBZero_sparse_derivative]
  have h0 := bZeroRoot_ne_zero
  simp [originalLeading, bZeroPoint, h0]

theorem etaleGoal : EtaleGoal :=
  ⟨bZeroCoordinatePresentation, presentation_etale _⟩

theorem bZeroCoordinatePresentation_b :
    bZeroCoordinatePresentation.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
      algebraMap OriginalCoefficients OriginalOpen (originalPencilSmoothSparsePolynomial 0) := by
  show baseMap _ = _
  rw [baseMap_algebraMap]
  simp [coordinateSubstitution]

theorem bZeroCoordinatePresentation_equation (t : OriginalOpen) :
    (∏ k : Fin 4, algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X k)) +
        t * bZeroCoordinatePresentation.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
      algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 0) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 1) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2) *
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 3) +
          t * algebraMap OriginalCoefficients OriginalOpen
            (originalPencilSmoothSparsePolynomial 0) := by
  rw [bZeroCoordinatePresentation_b, Fin.prod_univ_four]

theorem equationGoal : EquationGoal :=
  ⟨bZeroCoordinatePresentation, bZeroCoordinatePresentation_b,
    bZeroCoordinatePresentation_equation⟩

/-- Combined consumer: ONE shared witness `p` simultaneously satisfies the etale property,
preserves the original sparse section and the whole literal `q + tB` equation for every `t`
(in particular `t = s²`), and the actual B-zero point lies in the original open. -/
theorem bZeroEtale_sharedWitness_consumer :
    ∃ p : CoordinatePresentation,
      @Algebra.Etale BaseOpen OriginalOpen _ _ p.baseMap.toAlgebra ∧
      p.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
        algebraMap OriginalCoefficients OriginalOpen (originalPencilSmoothSparsePolynomial 0) ∧
      (∀ t : OriginalOpen,
        (∏ k : Fin 4, algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X k)) +
          t * p.baseMap (algebraMap Base BaseOpen (MvPolynomial.X 3)) =
        algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 0) *
          algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 1) *
          algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2) *
          algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 3) +
            t * algebraMap OriginalCoefficients OriginalOpen
              (originalPencilSmoothSparsePolynomial 0)) ∧
      p.equiv p.pair.X = algebraMap OriginalCoefficients OriginalOpen (MvPolynomial.X 2) ∧
      MvPolynomial.eval bZeroPoint originalOpenElement ≠ 0 :=
  ⟨bZeroCoordinatePresentation, presentation_etale _, bZeroCoordinatePresentation_b,
    bZeroCoordinatePresentation_equation, forward_X, pointGoal⟩

/-- The four exact goals together. -/
theorem bZeroEtale_four_goals : CoordinateGoal ∧ PointGoal ∧ EtaleGoal ∧ EquationGoal :=
  ⟨coordinateGoal, pointGoal, etaleGoal, equationGoal⟩

end
end E11Paper1.BZeroEtaleTask

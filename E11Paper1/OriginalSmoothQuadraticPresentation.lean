module

public import E11Paper1.OriginalSmoothSparseJacobian
public import E11Paper1.OriginalSmoothTargetRootExtension
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000

namespace OriginalSmoothQuadraticPresentation

variable {R : Type} [CommRing R]

abbrev double (a b : R) : R[X] := C a + X ^ 2 * C b
abbrev t (a b : R) : AdjoinRoot (rawAffinePencilPolynomial a b) :=
  AdjoinRoot.root (rawAffinePencilPolynomial a b)
abbrev s (a b : R) : QuadraticEquationAlgebra (t a b) := AdjoinRoot.root _
abbrev S (a b : R) := AdjoinRoot (double a b)
abbrev ofS (a b : R) := AdjoinRoot.of (double a b)
abbrev rootS (a b : R) : S a b := AdjoinRoot.root (double a b)
abbrev ofT (a b : R) := AdjoinRoot.of (rawAffinePencilPolynomial a b)
abbrev ofQ (a b : R) := AdjoinRoot.of (X ^ 2 - C (t a b))

private theorem double_rel (a b : R) : ofS a b a + rootS a b ^ 2 * ofS a b b = 0 := by
  change AdjoinRoot.mk (double a b) (C a) +
    AdjoinRoot.mk (double a b) X ^ 2 * AdjoinRoot.mk (double a b) (C b) = 0
  rw [← map_pow, ← map_mul, ← map_add]
  exact AdjoinRoot.mk_self

private theorem raw_rel (a b : R) : ofT a b a + t a b * ofT a b b = 0 := by
  change AdjoinRoot.mk (rawAffinePencilPolynomial a b) (C a) +
    AdjoinRoot.mk (rawAffinePencilPolynomial a b) X *
      AdjoinRoot.mk (rawAffinePencilPolynomial a b) (C b) = 0
  rw [← map_mul, ← map_add]
  exact AdjoinRoot.mk_self

def coeff (a b : R) : AdjoinRoot (rawAffinePencilPolynomial a b) →+* S a b :=
  AdjoinRoot.lift (ofS a b) (rootS a b ^ 2) (by
    simpa only [rawAffinePencilPolynomial, eval₂_add, eval₂_C, eval₂_mul, eval₂_X] using double_rel a b)

def forward (a b : R) : QuadraticEquationAlgebra (t a b) →+* S a b :=
  AdjoinRoot.lift (coeff a b) (rootS a b) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X]
    have he : (C (t a b)).eval₂ (coeff a b) (rootS a b) = coeff a b (t a b) :=
      Polynomial.eval₂_C _ _
    change rootS a b ^ 2 - (C (t a b)).eval₂ (coeff a b) (rootS a b) = 0
    have h : coeff a b (t a b) = rootS a b ^ 2 := AdjoinRoot.lift_root _
    rw [he, h, sub_self])

def backward (a b : R) : S a b →+* QuadraticEquationAlgebra (t a b) :=
  AdjoinRoot.lift ((ofQ a b).comp (ofT a b)) (s a b) (by
    simp only [double, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [show s a b ^ 2 = ofQ a b (t a b) from quadraticEquation_root_sq _,
      ← map_mul, ← map_add, raw_rel, map_zero])

@[simp] private theorem coeff_of (a b c : R) : coeff a b (ofT a b c) = ofS a b c :=
  AdjoinRoot.lift_of _
@[simp] private theorem coeff_root (a b : R) : coeff a b (t a b) = rootS a b ^ 2 :=
  AdjoinRoot.lift_root _
@[simp] private theorem forward_of (a b : R) (x : AdjoinRoot (rawAffinePencilPolynomial a b)) :
    forward a b (ofQ a b x) = coeff a b x :=
  AdjoinRoot.lift_of _
@[simp] private theorem forward_root (a b : R) : forward a b (s a b) = rootS a b :=
  AdjoinRoot.lift_root _
@[simp] private theorem backward_of (a b x : R) :
    backward a b (ofS a b x) = ofQ a b (ofT a b x) :=
  AdjoinRoot.lift_of _
@[simp] private theorem backward_root (a b : R) : backward a b (rootS a b) = s a b :=
  AdjoinRoot.lift_root _

theorem right_inv (a b : R) : (forward a b).comp (backward a b) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · ext c
    simp
  · simp

theorem left_inv (a b : R) : (backward a b).comp (forward a b) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · have h : (forward a b).comp (ofQ a b) = coeff a b := RingHom.ext (forward_of a b)
    rw [RingHom.comp_assoc, h, RingHom.id_comp]
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro c
      change backward a b (coeff a b (ofT a b c)) = ofQ a b (ofT a b c)
      rw [coeff_of, backward_of]
    · change backward a b (coeff a b (t a b)) = ofQ a b (t a b)
      rw [coeff_root, map_pow, backward_root]
      exact quadraticEquation_root_sq _
  · simp

def rawEquiv (a b : R) : QuadraticEquationAlgebra (t a b) ≃+* S a b :=
  RingEquiv.ofRingHom (forward a b) (backward a b) (right_inv a b) (left_inv a b)

abbrev P := MvPolynomial (Fin 4) ℂ
abbrev central : P := ∏ j : Fin 4, MvPolynomial.X j

/-- The literal equation of the original smooth quadratic chart in its four
original coordinates and the original square root parameter. -/
def equation (i : Fin 10) : P[X] := double central (originalPencilSmoothSparsePolynomial i)

theorem shift_associated (i : Fin 10) :
    Associated ((X ^ 2 - C (originalPencilChartParameter i.succ)).map
      (originalPencilSmoothChartEquiv i).toRingEquiv.toRingHom)
      (X ^ 2 - C (t central (originalPencilSmoothSparsePolynomial i))) := by
  apply Associated.of_eq
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  exact congrArg (fun x : OriginalPencilSmoothChartAlgebra i =>
    (X ^ 2 : (OriginalPencilSmoothChartAlgebra i)[X]) - C x)
    (originalPencilSmoothChartEquiv_parameter i)

def shift (i : Fin 10) :
    OriginalFinalNormalizationCharts.ChartRing (some i) ≃+*
      QuadraticEquationAlgebra (t central (originalPencilSmoothSparsePolynomial i)) :=
  AdjoinRoot.mapRingEquiv (originalPencilSmoothChartEquiv i).toRingEquiv
    (X ^ 2 - C (originalPencilChartParameter i.succ))
    (X ^ 2 - C (t central (originalPencilSmoothSparsePolynomial i))) (shift_associated i)

def equiv (i : Fin 10) :
    OriginalFinalNormalizationCharts.ChartRing (some i) ≃+* AdjoinRoot (equation i) :=
  (shift i).trans (rawEquiv central (originalPencilSmoothSparsePolynomial i))

theorem equiv_root (i : Fin 10) :
    equiv i (OriginalSmoothTargetDenominator.root i) = AdjoinRoot.root (equation i) := by
  have h : OriginalSmoothTargetDenominator.root i =
      AdjoinRoot.root (X ^ 2 - C (originalPencilChartParameter i.succ)) := by
    change quadraticRootParameterHom _ (originalPencilChartParameter i.succ) X = _
    exact quadraticRootParameterHom_X _ _
  rw [h]
  change forward central (originalPencilSmoothSparsePolynomial i) (shift i (AdjoinRoot.root _)) = _
  have hr : shift i (AdjoinRoot.root (X ^ 2 - C (originalPencilChartParameter i.succ))) =
      s central (originalPencilSmoothSparsePolynomial i) := by
    exact AdjoinRoot.map_root (originalPencilSmoothChartEquiv i).toRingEquiv.toRingHom
      (X ^ 2 - C (originalPencilChartParameter i.succ))
      (X ^ 2 - C (t central (originalPencilSmoothSparsePolynomial i))) (shift_associated i).symm.dvd
  rw [hr]
  exact forward_root _ _

abbrev Ambient := MvPolynomial (Option (Fin 4)) ℂ

private theorem coeff_to_ambient (p : P) :
    (MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm (C p) = MvPolynomial.rename some p := by
  have h : (MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm.toAlgHom.comp
      (Polynomial.CAlgHom : P →ₐ[ℂ] P[X]) = MvPolynomial.rename some := by
    apply MvPolynomial.algHom_ext
    intro j
    change (MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm (C (MvPolynomial.X j)) =
      MvPolynomial.rename some (MvPolynomial.X j)
    rw [MvPolynomial.optionEquivLeft_symm_C_X, MvPolynomial.rename_X]
  exact congrArg (fun f : P →ₐ[ℂ] Ambient => f p) h

/-- The product and sparse terms in the polynomial presentation of the
actual original target, with the root in the extra coordinate. -/
def multivariateEquation (i : Fin 10) : Ambient :=
  MvPolynomial.rename some central +
    MvPolynomial.X none ^ 2 * MvPolynomial.rename some (originalPencilSmoothSparsePolynomial i)

private theorem equation_to_ambient (i : Fin 10) :
    (MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm (equation i) = multivariateEquation i := by
  rw [equation, double, multivariateEquation, map_add, map_mul, map_pow,
    MvPolynomial.optionEquivLeft_symm_X, coeff_to_ambient, coeff_to_ambient]

abbrev Multivariate (i : Fin 10) := Ambient ⧸ Ideal.span {multivariateEquation i}

def ambientEquiv (i : Fin 10) : AdjoinRoot (equation i) ≃+* Multivariate i :=
  Ideal.quotientEquiv _ _ (MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm.toRingEquiv (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    exact congrArg (fun p : Ambient => ({p} : Set Ambient)) (equation_to_ambient i).symm)

def multivariateEquiv (i : Fin 10) :
    OriginalFinalNormalizationCharts.ChartRing (some i) ≃+* Multivariate i :=
  (equiv i).trans (ambientEquiv i)

theorem multivariateEquiv_root (i : Fin 10) :
    multivariateEquiv i (OriginalSmoothTargetDenominator.root i) =
      Ideal.Quotient.mk _ (MvPolynomial.X none) := by
  change ambientEquiv i (equiv i (OriginalSmoothTargetDenominator.root i)) = _
  rw [equiv_root]
  change Ideal.quotientEquiv _ _ _ _ (Ideal.Quotient.mk _ X) = _
  rw [Ideal.quotientEquiv_mk]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.optionEquivLeft_symm_X ℂ (Fin 4))

end OriginalSmoothQuadraticPresentation
end
end E11Paper1


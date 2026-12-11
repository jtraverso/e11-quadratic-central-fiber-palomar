module

public import E11Paper1.SmoothOriginalSpectatorConsumer
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1
noncomputable section

variable (B : Type) [CommRing B] (u : Bˣ)

/- The one-active-variable equation needs NO root extension or resolution:
   its actual unit coefficient lets us eliminate x = u⁻¹ s². -/
def smoothOneUnitEvaluation :
    MvPolynomial (Option (Fin 1)) B →ₐ[B] Polynomial B :=
  MvPolynomial.aeval (fun
    | none => Polynomial.X
    | some _ => Polynomial.C (↑u⁻¹ : B) * Polynomial.X ^ 2)

theorem smoothOneUnitEvaluation_equation :
    smoothOneUnitEvaluation B u (smoothUnitChartEquationPolynomial B 1 u) = 0 := by
  simp only [smoothOneUnitEvaluation, smoothUnitChartEquationPolynomial,
    map_sub, map_pow, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Fin.prod_univ_one, Polynomial.algebraMap_apply]
  rw [← mul_assoc, ← Polynomial.C_mul]
  simp

def smoothOneUnitForward : SmoothUnitEquationRing B 1 u →ₐ[B] Polynomial B :=
  Ideal.Quotient.liftₐ _ (smoothOneUnitEvaluation B u) (by
    have hI : smoothUnitChartEquationIdeal B 1 u ≤
        RingHom.ker (smoothOneUnitEvaluation B u).toRingHom := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact smoothOneUnitEvaluation_equation B u
    exact fun a ha => hI ha)

def smoothOneUnitBackward : Polynomial B →ₐ[B] SmoothUnitEquationRing B 1 u :=
  Polynomial.aeval (smoothUnitEquationS B 1 u)

theorem smoothOneUnitForward_s :
    smoothOneUnitForward B u (smoothUnitEquationS B 1 u) = Polynomial.X := by
  change smoothOneUnitEvaluation B u (MvPolynomial.X none) = _
  simp [smoothOneUnitEvaluation]

theorem smoothOneUnitForward_x (i : Fin 1) :
    smoothOneUnitForward B u (smoothUnitEquationX B 1 u i) =
      Polynomial.C (↑u⁻¹ : B) * Polynomial.X ^ 2 := by
  change smoothOneUnitEvaluation B u (MvPolynomial.X (some i)) = _
  simp [smoothOneUnitEvaluation]

theorem smoothOneUnit_relation :
    smoothUnitEquationS B 1 u ^ 2 =
      algebraMap B (SmoothUnitEquationRing B 1 u) (u : B) *
        smoothUnitEquationX B 1 u 0 := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk _ (MvPolynomial.X none) ^ 2 -
      Ideal.Quotient.mk _ (MvPolynomial.C (u : B)) *
        Ideal.Quotient.mk _ (MvPolynomial.X (some 0)) = 0
  rw [← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  simpa only [smoothUnitChartEquationIdeal, smoothUnitChartEquationPolynomial,
    Fin.prod_univ_one] using
    (Ideal.mem_span_singleton_self (smoothUnitChartEquationPolynomial B 1 u))

theorem smoothOneUnitBackward_forward :
    (smoothOneUnitBackward B u).comp (smoothOneUnitForward B u) =
      AlgHom.id B (SmoothUnitEquationRing B 1 u) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | none =>
    change smoothOneUnitBackward B u
      (smoothOneUnitForward B u (smoothUnitEquationS B 1 u)) = _
    rw [smoothOneUnitForward_s]
    exact Polynomial.aeval_X _
  | some i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change smoothOneUnitBackward B u
      (smoothOneUnitForward B u (smoothUnitEquationX B 1 u 0)) = _
    rw [smoothOneUnitForward_x]
    simp only [smoothOneUnitBackward, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, smoothOneUnit_relation]
    rw [← mul_assoc, ← map_mul]
    simp [smoothUnitEquationX]

theorem smoothOneUnitForward_backward :
    (smoothOneUnitForward B u).comp (smoothOneUnitBackward B u) =
      AlgHom.id B (Polynomial B) := by
  apply Polynomial.algHom_ext
  change smoothOneUnitForward B u
    (smoothOneUnitBackward B u Polynomial.X) = Polynomial.X
  rw [smoothOneUnitBackward, Polynomial.aeval_X, smoothOneUnitForward_s]

def smoothOneUnitPolynomialEquiv :
    SmoothUnitEquationRing B 1 u ≃ₐ[B] Polynomial B :=
  AlgEquiv.ofAlgHom (smoothOneUnitForward B u) (smoothOneUnitBackward B u)
    (smoothOneUnitForward_backward B u) (smoothOneUnitBackward_forward B u)

theorem smoothOneUnitPolynomialEquiv_s :
    smoothOneUnitPolynomialEquiv B u (smoothUnitEquationS B 1 u) = Polynomial.X :=
  smoothOneUnitForward_s B u

theorem smoothOneUnitPolynomialEquiv_x (i : Fin 1) :
    smoothOneUnitPolynomialEquiv B u (smoothUnitEquationX B 1 u i) =
      Polynomial.C (↑u⁻¹ : B) * Polynomial.X ^ 2 :=
  smoothOneUnitForward_x B u i

end
end E11Paper1


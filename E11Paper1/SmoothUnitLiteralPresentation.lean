module

public import E11Paper1.QuadraticChartEquations
public import E11Paper1.QuadraticUnitFamilyBaseChange
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Literal unit-bearing smooth equations and their coefficient root cover

The equation is s² = u times the active coordinate product, with an actual
unit in the coefficient ring. Its polynomial quotient is identified with the
existing quadratic equation algebra, preserving every coordinate and s.
The root-cover map records s = w times sigma, rather than silently renaming
the original parameter. Identifying these coefficient rings with manuscript
spectator localizations and transporting a glued subdivision remain separate.
-/

def smoothActiveMonomial (R : Type) [CommRing R] (r : ℕ) :
    MvPolynomial (Fin r) R :=
  ∏ i : Fin r, MvPolynomial.X i

def smoothUnitChartEquationPolynomial (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) : MvPolynomial (Option (Fin r)) R :=
  MvPolynomial.X none ^ 2 -
    MvPolynomial.C (u : R) * ∏ i : Fin r, MvPolynomial.X (some i)

def smoothUnitChartEquationIdeal (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) : Ideal (MvPolynomial (Option (Fin r)) R) :=
  Ideal.span {smoothUnitChartEquationPolynomial R r u}

abbrev SmoothUnitEquationRing (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :=
  MvPolynomial (Option (Fin r)) R ⧸ smoothUnitChartEquationIdeal R r u

def smoothUnitEquationS (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    SmoothUnitEquationRing R r u :=
  Ideal.Quotient.mk _ (MvPolynomial.X none)

def smoothUnitEquationX (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) (i : Fin r) :
    SmoothUnitEquationRing R r u :=
  Ideal.Quotient.mk _ (MvPolynomial.X (some i))

theorem smoothUnitEquation_optionEquiv (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) :
    MvPolynomial.optionEquivLeft R (Fin r) (smoothUnitChartEquationPolynomial R r u) =
      Polynomial.X ^ 2 -
        Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r) := by
  simp [smoothUnitChartEquationPolynomial, smoothActiveMonomial]

theorem smoothUnitEquation_ideal_map (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) :
    Ideal.span {Polynomial.X ^ 2 -
      Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r)} =
      (smoothUnitChartEquationIdeal R r u).map
        (MvPolynomial.optionEquivLeft R (Fin r)).toRingHom := by
  rw [smoothUnitChartEquationIdeal, Ideal.map_span]
  simp only [Set.image_singleton]
  change Ideal.span (Set.singleton (Polynomial.X ^ 2 -
    Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r))) =
    Ideal.span (Set.singleton ((MvPolynomial.optionEquivLeft R (Fin r))
      (smoothUnitChartEquationPolynomial R r u)))
  rw [smoothUnitEquation_optionEquiv]

def smoothUnitLiteralQuadraticEquiv (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) :
    SmoothUnitEquationRing R r u ≃ₐ[R]
      QuadraticEquationAlgebra (MvPolynomial.C (u : R) * smoothActiveMonomial R r) :=
  Ideal.quotientEquivAlg _ _ (MvPolynomial.optionEquivLeft R (Fin r))
    (smoothUnitEquation_ideal_map R r u)

theorem smoothUnitLiteralQuadraticEquiv_s (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) :
    smoothUnitLiteralQuadraticEquiv R r u (smoothUnitEquationS R r u) =
      AdjoinRoot.root (Polynomial.X ^ 2 -
        Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r)) := by
  change Ideal.Quotient.mk _ ((MvPolynomial.optionEquivLeft R (Fin r))
    (MvPolynomial.X none)) = _
  rw [MvPolynomial.optionEquivLeft_X_none]
  rfl

theorem smoothUnitLiteralQuadraticEquiv_x (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) (i : Fin r) :
    smoothUnitLiteralQuadraticEquiv R r u (smoothUnitEquationX R r u i) =
      AdjoinRoot.of (Polynomial.X ^ 2 -
        Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r))
          (MvPolynomial.X i) := by
  change Ideal.Quotient.mk _ ((MvPolynomial.optionEquivLeft R (Fin r))
    (MvPolynomial.X (some i))) = _
  rw [MvPolynomial.optionEquivLeft_X_some]
  rfl

theorem smoothUnitLiteralQuadraticEquiv_coeff (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) (a : R) :
    smoothUnitLiteralQuadraticEquiv R r u
        (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
      AdjoinRoot.of (Polynomial.X ^ 2 -
        Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r))
          (MvPolynomial.C a) := by
  change Ideal.Quotient.mk _ ((MvPolynomial.optionEquivLeft R (Fin r))
    (MvPolynomial.C a)) = _
  rw [MvPolynomial.optionEquivLeft_C]
  rfl

theorem smoothUnitChartEquationIdeal_one (R : Type) [CommRing R] (r : ℕ) :
    smoothUnitChartEquationIdeal R r 1 = smoothChartEquationIdeal R r := by
  simp [smoothUnitChartEquationIdeal, smoothUnitChartEquationPolynomial,
    smoothChartEquationIdeal, smoothChartEquationPolynomial]

def smoothActiveCoefficientUnit (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    (MvPolynomial (Fin r) R)ˣ :=
  Units.map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) u

abbrev SmoothUnitActiveRootCover (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :=
  QuadraticUnitCover (smoothActiveCoefficientUnit R r u)

abbrev SmoothUnitNormalizedRootEquation (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :=
  QuadraticEquationAlgebra (algebraMap (MvPolynomial (Fin r) R)
    (SmoothUnitActiveRootCover R r u) (smoothActiveMonomial R r))

/-- Actual morphism of rings to the normalized equation after coefficient
base change and extraction of the unit root. -/
def smoothUnitLiteralToNormalizedRootCover (R : Type) [CommRing R] (r : ℕ)
    (u : Rˣ) :
    SmoothUnitEquationRing R r u →+* SmoothUnitNormalizedRootEquation R r u :=
  (quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)).toRingHom.comp
      ((quadraticEquationBaseChangeHom
        (algebraMap (MvPolynomial (Fin r) R) (SmoothUnitActiveRootCover R r u))
        (MvPolynomial.C (u : R) * smoothActiveMonomial R r)).comp
          (smoothUnitLiteralQuadraticEquiv R r u).toRingHom)

theorem smoothUnitLiteralToNormalizedRootCover_s
    (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    smoothUnitLiteralToNormalizedRootCover R r u (smoothUnitEquationS R r u) =
      algebraMap (SmoothUnitActiveRootCover R r u)
        (SmoothUnitNormalizedRootEquation R r u)
        (quadraticUnitCoverRootUnit (smoothActiveCoefficientUnit R r u) :
          SmoothUnitActiveRootCover R r u) *
      AdjoinRoot.root (Polynomial.X ^ 2 -
        Polynomial.C (algebraMap (MvPolynomial (Fin r) R)
          (SmoothUnitActiveRootCover R r u) (smoothActiveMonomial R r))) := by
  change quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
      (smoothActiveMonomial R r)
      (quadraticEquationBaseChangeHom _ _
        (smoothUnitLiteralQuadraticEquiv R r u (smoothUnitEquationS R r u))) = _
  rw [smoothUnitLiteralQuadraticEquiv_s]
  exact quadraticUnitBaseChangeEquiv_parameter
    (smoothActiveCoefficientUnit R r u) (smoothActiveMonomial R r)

theorem smoothUnitLiteralToNormalizedRootCover_x
    (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) (i : Fin r) :
    smoothUnitLiteralToNormalizedRootCover R r u (smoothUnitEquationX R r u i) =
      algebraMap (SmoothUnitActiveRootCover R r u)
        (SmoothUnitNormalizedRootEquation R r u)
        (algebraMap (MvPolynomial (Fin r) R) (SmoothUnitActiveRootCover R r u)
          (MvPolynomial.X i)) := by
  change quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
      (smoothActiveMonomial R r)
      (quadraticEquationBaseChangeHom _ _
        (smoothUnitLiteralQuadraticEquiv R r u (smoothUnitEquationX R r u i))) = _
  rw [smoothUnitLiteralQuadraticEquiv_x]
  change quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)
    (quadraticEquationBaseChangeHom _
      ((smoothActiveCoefficientUnit R r u : MvPolynomial (Fin r) R) *
        smoothActiveMonomial R r)
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C
        ((smoothActiveCoefficientUnit R r u : MvPolynomial (Fin r) R) *
          smoothActiveMonomial R r)) (MvPolynomial.X i))) = _
  rw [quadraticEquationBaseChangeHom_of]
  exact (quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)).commutes _

/-- The coefficient-polynomial map into the literal presentation. -/
def smoothUnitLiteralCoefficientHom (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    MvPolynomial (Fin r) R →+* SmoothUnitEquationRing R r u :=
  (Ideal.Quotient.mk (smoothUnitChartEquationIdeal R r u)).comp
    (MvPolynomial.rename (some : Fin r → Option (Fin r))).toRingHom

theorem smoothUnitLiteralQuadraticEquiv_comp_coefficients
    (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    (smoothUnitLiteralQuadraticEquiv R r u).toRingHom.comp
        (smoothUnitLiteralCoefficientHom R r u) =
      AdjoinRoot.of (Polynomial.X ^ 2 -
        Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change smoothUnitLiteralQuadraticEquiv R r u
        (Ideal.Quotient.mk _ ((MvPolynomial.rename some) (MvPolynomial.C a))) = _
    rw [MvPolynomial.rename_C]
    exact smoothUnitLiteralQuadraticEquiv_coeff R r u a
  · intro i
    change smoothUnitLiteralQuadraticEquiv R r u
        (Ideal.Quotient.mk _ ((MvPolynomial.rename some) (MvPolynomial.X i))) = _
    rw [MvPolynomial.rename_X]
    exact smoothUnitLiteralQuadraticEquiv_x R r u i

/-- All coefficient polynomials are preserved, including spectator units
in the coefficient ring; this is equality of complete ring maps. -/
theorem smoothUnitLiteralToNormalizedRootCover_comp_coefficients
    (R : Type) [CommRing R] (r : ℕ) (u : Rˣ) :
    (smoothUnitLiteralToNormalizedRootCover R r u).comp
        (smoothUnitLiteralCoefficientHom R r u) =
      (algebraMap (SmoothUnitActiveRootCover R r u)
        (SmoothUnitNormalizedRootEquation R r u)).comp
          (algebraMap (MvPolynomial (Fin r) R) (SmoothUnitActiveRootCover R r u)) := by
  apply RingHom.ext
  intro p
  change quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)
    (quadraticEquationBaseChangeHom _ _
      (smoothUnitLiteralQuadraticEquiv R r u
        (smoothUnitLiteralCoefficientHom R r u p))) = _
  rw [show smoothUnitLiteralQuadraticEquiv R r u
      (smoothUnitLiteralCoefficientHom R r u p) =
    AdjoinRoot.of (Polynomial.X ^ 2 -
      Polynomial.C (MvPolynomial.C (u : R) * smoothActiveMonomial R r)) p
    from RingHom.congr_fun
      (smoothUnitLiteralQuadraticEquiv_comp_coefficients R r u) p]
  change quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)
    (quadraticEquationBaseChangeHom _
      ((smoothActiveCoefficientUnit R r u : MvPolynomial (Fin r) R) *
        smoothActiveMonomial R r)
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C
        ((smoothActiveCoefficientUnit R r u : MvPolynomial (Fin r) R) *
          smoothActiveMonomial R r)) p)) = _
  rw [quadraticEquationBaseChangeHom_of]
  exact (quadraticUnitBaseChangeEquiv (smoothActiveCoefficientUnit R r u)
    (smoothActiveMonomial R r)).commutes _

theorem smoothUnitActiveRootCover_etale
    (R : Type) [CommRing R] [Invertible (2 : R)] (r : ℕ) (u : Rˣ) :
    Algebra.Etale (MvPolynomial (Fin r) R) (SmoothUnitActiveRootCover R r u) := by
  have htwo : IsUnit (2 : MvPolynomial (Fin r) R) := by
    have h := (isUnit_of_invertible (2 : R)).map
      (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)
    rw [map_ofNat] at h
    exact h
  letI := htwo.invertible
  exact quadraticUnitCover_etale (smoothActiveCoefficientUnit R r u)

theorem smoothUnitActiveRootCover_surjective
    (R : Type) [CommRing R] [IsDomain R] (r : ℕ) (u : Rˣ) :
    AlgebraicGeometry.Surjective (quadraticUnitCoverMap
      (smoothActiveCoefficientUnit R r u)) :=
  quadraticUnitCoverMap_surjective (smoothActiveCoefficientUnit R r u)

/-- Concrete simultaneous consumer for the three remaining active-variable
counts; each equivalence is of the literal quotient, not a numerical model. -/
theorem smoothUnitLiteral_one_two_three
    (R : Type) [CommRing R] (u : Rˣ) :
    Nonempty (SmoothUnitEquationRing R 1 u ≃ₐ[R]
      QuadraticEquationAlgebra (MvPolynomial.C (u : R) * smoothActiveMonomial R 1)) ∧
    Nonempty (SmoothUnitEquationRing R 2 u ≃ₐ[R]
      QuadraticEquationAlgebra (MvPolynomial.C (u : R) * smoothActiveMonomial R 2)) ∧
    Nonempty (SmoothUnitEquationRing R 3 u ≃ₐ[R]
      QuadraticEquationAlgebra (MvPolynomial.C (u : R) * smoothActiveMonomial R 3)) :=
  ⟨⟨smoothUnitLiteralQuadraticEquiv R 1 u⟩,
    ⟨smoothUnitLiteralQuadraticEquiv R 2 u⟩,
    ⟨smoothUnitLiteralQuadraticEquiv R 3 u⟩⟩

end

end E11Paper1

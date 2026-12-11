module

public import E11Paper1.SmoothUnitLiteralPresentation
public import Mathlib.RingTheory.MvPolynomial.Localization

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Literal spectator localization

The variables are split into the original parameter, active coordinates,
and spectator coordinates. Only the product of spectators is inverted.
The resulting coefficient unit is that actual product, not a supplied unit.
This identifies the localized ambient equation with the unit-bearing
presentation; identification with manuscript charts remains separate.
-/

def smoothSpectatorProduct (R : Type) [CommRing R] (q : ℕ) :
    MvPolynomial (Fin q) R := ∏ j : Fin q, MvPolynomial.X j

abbrev SmoothSpectatorCoefficients (R : Type) [CommRing R] (q : ℕ) :=
  Localization.Away (smoothSpectatorProduct R q)

def smoothSpectatorUnit (R : Type) [CommRing R] (q : ℕ) :
    (SmoothSpectatorCoefficients R q)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := SmoothSpectatorCoefficients R q) (smoothSpectatorProduct R q)).unit

theorem smoothSpectatorUnit_val (R : Type) [CommRing R] (q : ℕ) :
    (smoothSpectatorUnit R q : SmoothSpectatorCoefficients R q) =
      algebraMap (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)
        (smoothSpectatorProduct R q) := IsUnit.unit_spec _

theorem smoothSpectatorCoordinate_isUnit (R : Type) [CommRing R] (q : ℕ)
    (j : Fin q) :
    IsUnit (algebraMap (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)
      (MvPolynomial.X j)) :=
  IsLocalization.Away.isUnit_of_dvd (smoothSpectatorProduct R q)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

def smoothSplitSpectatorProduct (R : Type) [CommRing R] (r q : ℕ) :
    MvPolynomial (Option (Fin r) ⊕ Fin q) R :=
  ∏ j : Fin q, MvPolynomial.X (Sum.inr j)

def smoothSplitEquationPolynomial (R : Type) [CommRing R] (r q : ℕ) :
    MvPolynomial (Option (Fin r) ⊕ Fin q) R :=
  MvPolynomial.X (Sum.inl none) ^ 2 -
    (∏ i : Fin r, MvPolynomial.X (Sum.inl (some i))) *
      smoothSplitSpectatorProduct R r q

abbrev SmoothSpectatorAmbient (R : Type) [CommRing R] (r q : ℕ) :=
  Localization.Away (smoothSplitSpectatorProduct R r q)

attribute [local instance] MvPolynomial.algebraMvPolynomial

local instance smoothSpectatorPolynomialLocalization (R : Type) [CommRing R] (r q : ℕ) :
    IsLocalization.Away
      (MvPolynomial.C (σ := Option (Fin r)) (smoothSpectatorProduct R q))
      (MvPolynomial (Option (Fin r)) (SmoothSpectatorCoefficients R q)) := by
  simpa only [Submonoid.map_powers] using
    (inferInstance : IsLocalization
      ((Submonoid.powers (smoothSpectatorProduct R q)).map
        (MvPolynomial.C (σ := Option (Fin r))))
      (MvPolynomial (Option (Fin r)) (SmoothSpectatorCoefficients R q)))

local instance smoothSpectatorPolynomialTower (R : Type) [CommRing R] (r q : ℕ) :
    IsScalarTower R (MvPolynomial (Option (Fin r)) (MvPolynomial (Fin q) R))
      (MvPolynomial (Option (Fin r)) (SmoothSpectatorCoefficients R q)) := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change MvPolynomial.C (algebraMap R (SmoothSpectatorCoefficients R q) a) =
    MvPolynomial.map (algebraMap (MvPolynomial (Fin q) R)
      (SmoothSpectatorCoefficients R q)) (MvPolynomial.C (MvPolynomial.C a))
  rw [MvPolynomial.map_C]
  congr 1

/-- An isomorphism of actual localized ambient rings, keeping the active
variables as variables and the spectators as localized coefficients. -/
def smoothSpectatorAmbientEquiv (R : Type) [CommRing R] (r q : ℕ) :
    SmoothSpectatorAmbient R r q ≃ₐ[R]
      MvPolynomial (Option (Fin r)) (SmoothSpectatorCoefficients R q) := by
  exact IsLocalization.algEquivOfAlgEquiv
    (M := Submonoid.powers (smoothSplitSpectatorProduct R r q))
    (T := Submonoid.powers
      (MvPolynomial.C (σ := Option (Fin r)) (smoothSpectatorProduct R q)))
    (SmoothSpectatorAmbient R r q)
    (MvPolynomial (Option (Fin r)) (SmoothSpectatorCoefficients R q))
    (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)) (by
      rw [Submonoid.map_powers]
      apply congrArg Submonoid.powers
      change MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)
        (smoothSplitSpectatorProduct R r q) =
        MvPolynomial.C (smoothSpectatorProduct R q)
      simp only [smoothSplitSpectatorProduct, smoothSpectatorProduct,
        map_prod, MvPolynomial.sumAlgEquiv_X_inr])

theorem smoothSpectatorAmbientEquiv_map (R : Type) [CommRing R] (r q : ℕ)
    (p : MvPolynomial (Option (Fin r) ⊕ Fin q) R) :
    smoothSpectatorAmbientEquiv R r q
        (algebraMap _ (SmoothSpectatorAmbient R r q) p) =
      MvPolynomial.map (algebraMap _ (SmoothSpectatorCoefficients R q))
        (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q) p) := by
  unfold smoothSpectatorAmbientEquiv
  apply IsLocalization.algEquivOfAlgEquiv_eq

theorem smoothSpectatorAmbientEquiv_equation (R : Type) [CommRing R] (r q : ℕ) :
    smoothSpectatorAmbientEquiv R r q
        (algebraMap _ (SmoothSpectatorAmbient R r q)
          (smoothSplitEquationPolynomial R r q)) =
      smoothUnitChartEquationPolynomial (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) := by
  rw [smoothSpectatorAmbientEquiv_map]
  change MvPolynomial.map (algebraMap _ (SmoothSpectatorCoefficients R q))
    (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)
      (smoothSplitEquationPolynomial R r q)) = _
  simp [smoothSplitEquationPolynomial, smoothSplitSpectatorProduct,
    smoothUnitChartEquationPolynomial, smoothSpectatorUnit_val,
    smoothSpectatorProduct, map_prod, mul_comm]

def smoothSpectatorLocalizedEquationIdeal (R : Type) [CommRing R] (r q : ℕ) :
    Ideal (SmoothSpectatorAmbient R r q) :=
  Ideal.span (Set.singleton (algebraMap _ (SmoothSpectatorAmbient R r q)
    (smoothSplitEquationPolynomial R r q)))

abbrev SmoothSpectatorLocalizedEquation (R : Type) [CommRing R] (r q : ℕ) :=
  SmoothSpectatorAmbient R r q ⧸ smoothSpectatorLocalizedEquationIdeal R r q

theorem smoothSpectatorLocalizedEquationIdeal_map
    (R : Type) [CommRing R] (r q : ℕ) :
    smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) =
      (smoothSpectatorLocalizedEquationIdeal R r q).map
        (smoothSpectatorAmbientEquiv R r q).toRingHom := by
  rw [smoothSpectatorLocalizedEquationIdeal, Ideal.map_span, smoothUnitChartEquationIdeal,
    ← smoothSpectatorAmbientEquiv_equation]
  exact congrArg Ideal.span Set.image_singleton.symm

def smoothSpectatorLocalizedEquationEquiv (R : Type) [CommRing R] (r q : ℕ) :
    SmoothSpectatorLocalizedEquation R r q ≃ₐ[R]
      SmoothUnitEquationRing (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) :=
  Ideal.quotientEquivAlg _ _ (smoothSpectatorAmbientEquiv R r q)
    (smoothSpectatorLocalizedEquationIdeal_map R r q)

set_option backward.isDefEq.respectTransparency false in
/-- The whole quotient map is retained, not just the equation or its degree. -/
theorem smoothSpectatorLocalizedEquationEquiv_mk
    (R : Type) [CommRing R] (r q : ℕ)
    (p : MvPolynomial (Option (Fin r) ⊕ Fin q) R) :
    smoothSpectatorLocalizedEquationEquiv R r q
      (Ideal.Quotient.mk (smoothSpectatorLocalizedEquationIdeal R r q) (algebraMap _ (SmoothSpectatorAmbient R r q) p)) =
    Ideal.Quotient.mk (smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q))
      (MvPolynomial.map (algebraMap _ (SmoothSpectatorCoefficients R q))
        (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q) p)) := by
  unfold smoothSpectatorLocalizedEquationEquiv
  rw [Ideal.quotientEquivAlg_mk, smoothSpectatorAmbientEquiv_map]

theorem smoothSpectatorLocalizedEquationEquiv_s
    (R : Type) [CommRing R] (r q : ℕ) :
    smoothSpectatorLocalizedEquationEquiv R r q
      (Ideal.Quotient.mk (smoothSpectatorLocalizedEquationIdeal R r q) (algebraMap
        (MvPolynomial (Option (Fin r) ⊕ Fin q) R) (SmoothSpectatorAmbient R r q)
        (MvPolynomial.X (Sum.inl none)))) =
      smoothUnitEquationS (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) := by
  rw [smoothSpectatorLocalizedEquationEquiv_mk]
  change Ideal.Quotient.mk (smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q))
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin q) R)
      (SmoothSpectatorCoefficients R q))
      (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)
        (MvPolynomial.X (Sum.inl none)))) = _
  rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
  rfl

theorem smoothSpectatorLocalizedEquationEquiv_active
    (R : Type) [CommRing R] (r q : ℕ) (i : Fin r) :
    smoothSpectatorLocalizedEquationEquiv R r q
      (Ideal.Quotient.mk (smoothSpectatorLocalizedEquationIdeal R r q) (algebraMap
        (MvPolynomial (Option (Fin r) ⊕ Fin q) R) (SmoothSpectatorAmbient R r q)
        (MvPolynomial.X (Sum.inl (some i))))) =
      smoothUnitEquationX (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) i := by
  rw [smoothSpectatorLocalizedEquationEquiv_mk]
  change Ideal.Quotient.mk (smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q))
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin q) R)
      (SmoothSpectatorCoefficients R q))
      (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)
        (MvPolynomial.X (Sum.inl (some i))))) = _
  rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X]
  rfl

theorem smoothSpectatorLocalizedEquationEquiv_spectator
    (R : Type) [CommRing R] (r q : ℕ) (j : Fin q) :
    smoothSpectatorLocalizedEquationEquiv R r q
      (Ideal.Quotient.mk (smoothSpectatorLocalizedEquationIdeal R r q) (algebraMap
        (MvPolynomial (Option (Fin r) ⊕ Fin q) R) (SmoothSpectatorAmbient R r q)
        (MvPolynomial.X (Sum.inr j)))) =
      Ideal.Quotient.mk (smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q)) (MvPolynomial.C (σ := Option (Fin r))
        (algebraMap (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)
          (MvPolynomial.X j))) := by
  rw [smoothSpectatorLocalizedEquationEquiv_mk]
  change Ideal.Quotient.mk (smoothUnitChartEquationIdeal (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q))
    (MvPolynomial.map (algebraMap (MvPolynomial (Fin q) R)
      (SmoothSpectatorCoefficients R q))
      (MvPolynomial.sumAlgEquiv R (Option (Fin r)) (Fin q)
        (MvPolynomial.X (Sum.inr j)))) = _
  rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C]

end

end E11Paper1

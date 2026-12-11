module

public import E11Paper1.SmoothOriginalSpectatorIdentification

@[expose] public section

namespace E11Paper1

noncomputable section

/-! Complete LOCAL literal-identification consumer. This is not the global
T1-F gate: cross-sector gluing and geometric root-cover descent are separate.
All maps below start at the localization of the original four-coordinate ring.
-/

variable (R : Type) [CommRing R] {r q : ℕ} (e : Fin 4 ≃ Fin r ⊕ Fin q)

def smoothOriginalLocalizedParameterHom :
    Polynomial R →ₐ[R] SmoothOriginalSpectatorOpenRing R e :=
  Polynomial.aeval (algebraMap (SmoothFourEquationRing R)
    (SmoothOriginalSpectatorOpenRing R e) (smoothFourEquationS R))

def smoothSpectatorLiteralParameterHom (r q : ℕ) :
    Polynomial R →ₐ[R]
      SmoothUnitEquationRing (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) :=
  Polynomial.aeval (smoothUnitEquationS (SmoothSpectatorCoefficients R q) r
    (smoothSpectatorUnit R q))

theorem smoothOriginalSpectatorAlgEquiv_comp_parameter :
    (smoothOriginalSpectatorAlgEquiv R e).toAlgHom.comp
      (smoothOriginalLocalizedParameterHom R e) =
      smoothSpectatorLiteralParameterHom R r q := by
  apply Polynomial.algHom_ext
  simpa only [AlgHom.comp_apply, smoothOriginalLocalizedParameterHom,
    smoothSpectatorLiteralParameterHom, Polynomial.aeval_X] using!
    smoothOriginalSpectatorAlgEquiv_s R e

def smoothOriginalSpectatorToNormalizedRootCover :
    SmoothOriginalSpectatorOpenRing R e →+*
      SmoothUnitNormalizedRootEquation (SmoothSpectatorCoefficients R q) r
        (smoothSpectatorUnit R q) :=
  (smoothUnitLiteralToNormalizedRootCover (SmoothSpectatorCoefficients R q) r
    (smoothSpectatorUnit R q)).comp (smoothOriginalSpectatorAlgEquiv R e).toRingHom

/-- The original s is w*sigma for the root of the ACTUAL spectator product.
This composes an existing algebraic normalization; it does not duplicate the
global deck/descent task assigned to Aristotle. -/
theorem smoothOriginalSpectatorToNormalizedRootCover_s :
    smoothOriginalSpectatorToNormalizedRootCover R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationS R)) =
      algebraMap
        (SmoothUnitActiveRootCover (SmoothSpectatorCoefficients R q) r
          (smoothSpectatorUnit R q))
        (SmoothUnitNormalizedRootEquation (SmoothSpectatorCoefficients R q) r
          (smoothSpectatorUnit R q))
        (quadraticUnitCoverRootUnit
          (smoothActiveCoefficientUnit (SmoothSpectatorCoefficients R q) r
            (smoothSpectatorUnit R q))) *
      AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C
        (algebraMap (MvPolynomial (Fin r) (SmoothSpectatorCoefficients R q))
          (SmoothUnitActiveRootCover (SmoothSpectatorCoefficients R q) r
            (smoothSpectatorUnit R q))
          (smoothActiveMonomial (SmoothSpectatorCoefficients R q) r))) := by
  unfold smoothOriginalSpectatorToNormalizedRootCover
  rw [RingHom.comp_apply]
  change smoothUnitLiteralToNormalizedRootCover (SmoothSpectatorCoefficients R q) r
    (smoothSpectatorUnit R q)
    (smoothOriginalSpectatorAlgEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationS R))) = _
  rw [smoothOriginalSpectatorAlgEquiv_s]
  exact smoothUnitLiteralToNormalizedRootCover_s (SmoothSpectatorCoefficients R q) r
    (smoothSpectatorUnit R q)

structure SmoothOriginalSpectatorLiteralGate where
  equiv : SmoothOriginalSpectatorOpenRing R e ≃ₐ[R]
    SmoothUnitEquationRing (SmoothSpectatorCoefficients R q) r
      (smoothSpectatorUnit R q)
  original_parameter : equiv
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (smoothFourEquationS R)) =
    smoothUnitEquationS (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q)
  active_coordinates : ∀ i : Fin r, equiv
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (smoothFourEquationX R (e.symm (Sum.inl i)))) =
    smoothUnitEquationX (SmoothSpectatorCoefficients R q) r (smoothSpectatorUnit R q) i
  spectator_coordinates : ∀ j : Fin q, equiv
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
      (smoothFourEquationX R (e.symm (Sum.inr j)))) =
    Ideal.Quotient.mk _ (MvPolynomial.C (σ := Option (Fin r))
      (algebraMap (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)
        (MvPolynomial.X j)))
  full_parameter_map : equiv.toAlgHom.comp (smoothOriginalLocalizedParameterHom R e) =
    smoothSpectatorLiteralParameterHom R r q
  exactly_original_product : smoothOriginalSpectatorElement R e =
    ∏ j : Fin q, smoothFourEquationX R (e.symm (Sum.inr j))

/-- Complete witness, with no supplied geometric outcome or weaker source. -/
def smoothOriginalSpectatorLiteralGate : SmoothOriginalSpectatorLiteralGate R e where
  equiv := smoothOriginalSpectatorAlgEquiv R e
  original_parameter := smoothOriginalSpectatorAlgEquiv_s R e
  active_coordinates := smoothOriginalSpectatorAlgEquiv_active R e
  spectator_coordinates := smoothOriginalSpectatorAlgEquiv_spectator R e
  full_parameter_map := smoothOriginalSpectatorAlgEquiv_comp_parameter R e
  exactly_original_product := smoothOriginalSpectatorElement_product R e

def smoothOriginalSplitOne : Fin 4 ≃ Fin 1 ⊕ Fin 3 :=
  (finSumFinEquiv (m := 1) (n := 3)).symm
def smoothOriginalSplitTwo : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm
def smoothOriginalSplitThree : Fin 4 ≃ Fin 3 ⊕ Fin 1 :=
  (finSumFinEquiv (m := 3) (n := 1)).symm

/-- All three requested literal cases consumed together; r+q is always four.
Any permutation of the original coordinates is covered by the general e. -/
theorem smoothOriginalSpectator_literal_one_two_three :
    Nonempty (SmoothOriginalSpectatorLiteralGate R smoothOriginalSplitOne) ∧
    Nonempty (SmoothOriginalSpectatorLiteralGate R smoothOriginalSplitTwo) ∧
    Nonempty (SmoothOriginalSpectatorLiteralGate R smoothOriginalSplitThree) :=
  ⟨⟨smoothOriginalSpectatorLiteralGate R smoothOriginalSplitOne⟩,
    ⟨smoothOriginalSpectatorLiteralGate R smoothOriginalSplitTwo⟩,
    ⟨smoothOriginalSpectatorLiteralGate R smoothOriginalSplitThree⟩⟩

end
end E11Paper1

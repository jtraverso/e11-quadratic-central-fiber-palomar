module

public import E11Paper1.E11CoveredCoordinateComponentAction
public import E11Paper1.QuadraticAffineInvariantIdealDescent
public import E11Paper1.QuadraticAffineFixedIdealContraction

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- Literal contraction of one labelled covered divisor to the actual
fixed-section coordinate ring used by the descended chart. -/
def e11UnitDescendedExceptionalCoordinateComponentIdeal (i : Fin 16) (k : Fin 4) :
    Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) :=
  Ideal.comap (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
    (e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k)

def e11UnitDescendedExceptionalCoordinateStratumIdeal (i : Fin 16) (T : Finset (Fin 4)) :
    Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) :=
  Ideal.comap (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)

variable [Invertible (2 : B)]

theorem e11UnitDescendedExceptionalCoordinateComponentIdeal_effective (i : Fin 16) (k : Fin 4) :
    Ideal.map (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (e11UnitDescendedExceptionalCoordinateComponentIdeal K u φ i k) =
        e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k := by
  apply quadraticAffineSchemeStableIdeal_effectiveDescent u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
  intro a ha
  have h := Ideal.mem_map_of_mem
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)).toRingHom ha
  rw [e11UnitTwistedExceptionalChartDeck_componentIdeal] at h
  exact h

theorem e11UnitDescendedExceptionalCoordinateStratumIdeal_effective
    (i : Fin 16) (T : Finset (Fin 4)) :
    Ideal.map (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T) =
        e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T := by
  apply quadraticAffineSchemeStableIdeal_effectiveDescent u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
  intro a ha
  have h := Ideal.mem_map_of_mem
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)).toRingHom ha
  rw [e11UnitTwistedExceptionalChartDeck_stratumIdeal] at h
  exact h

/-- Scheme-theoretic intersections are retained downstairs: contraction of
the covered intersection equals the sum of the descended component ideals.
This is not a presumed preservation of sums by an arbitrary contraction. -/
theorem e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_sum
    (i : Fin 16) (T : Finset (Fin 4)) :
    e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T =
      ⨆ k ∈ T, e11UnitDescendedExceptionalCoordinateComponentIdeal K u φ i k := by
  apply quadraticAffineSchemeFixedIdeal_extension_injective u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
  simp only [Ideal.map_iSup, e11UnitDescendedExceptionalCoordinateStratumIdeal_effective,
    e11UnitDescendedExceptionalCoordinateComponentIdeal_effective,
    e11UnitCoveredExceptionalCoordinateStratumIdeal]

end
end E11Paper1

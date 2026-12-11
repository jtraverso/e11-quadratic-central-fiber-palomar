module

public import E11Paper1.E11AffineCoordinateRegularity
public import E11Paper1.E11DescendedCoordinateComponentIdeals

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

theorem e11UnitCoveredExceptionalCoordinateCharacterUnit_eq_negOnePower
    (i : Fin 16) (k : Fin 4) :
    e11UnitCoveredExceptionalCoordinateCharacterUnit K u φ i k =
      (-1 : Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤)ˣ) ^
        e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i) (Finsupp.single k 1) := by
  unfold e11UnitCoveredExceptionalCoordinateCharacterUnit e11AffineChartCoordinateCharacterUnit
  rw [map_zpow, map_zpow]
  congr 1
  apply Units.ext
  simp

theorem e11UnitCoveredExceptionalChartCoordinate_eigen (i : Fin 16) (k : Fin 4) :
    quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)
      (e11UnitCoveredExceptionalChartCoordinate K u φ i k) =
    (((-1 : Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤)ˣ) ^
      e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i) (Finsupp.single k 1) :
        Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤)ˣ) : _) *
      e11UnitCoveredExceptionalChartCoordinate K u φ i k := by
  rw [e11UnitTwistedExceptionalChartDeck_coordinate,
    e11UnitCoveredExceptionalCoordinateCharacterUnit_eq_negOnePower]

/-- Literal fixed generator: multiply the actual covered coordinate by the
inverse degree power of the actual cover root unit. No root is adjoined anew. -/
def e11UnitDescendedExceptionalCoordinateGenerator (i : Fin 16) (k : Fin 4) :
    quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)) :=
  quadraticEigenFixedGenerator
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))
    (quadraticSchemeRootUnit u (e11UnitTwistedExceptionalChartCoverProjection u K φ i))
    (quadraticSchemeRootUnit_neg u _ _ (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i))
    (e11UnitCoveredExceptionalChartCoordinate K u φ i k)
    (e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i) (Finsupp.single k 1))
    (e11UnitCoveredExceptionalChartCoordinate_eigen K u φ i k)

theorem e11UnitDescendedExceptionalCoordinateComponentIdeal_span
    [Invertible (2 : B)] (i : Fin 16) (k : Fin 4) :
    e11UnitDescendedExceptionalCoordinateComponentIdeal K u φ i k =
      Ideal.span {e11UnitDescendedExceptionalCoordinateGenerator K u φ i k} := by
  exact quadraticAffineSchemeEigenPrincipalIdeal_span u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i) _ _
    (e11UnitCoveredExceptionalChartCoordinate_eigen K u φ i k)

theorem e11UnitDescendedExceptionalCoordinateGenerator_regular
    [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]
    (i : Fin 16) (k : Fin 4) :
    IsRegular (e11UnitDescendedExceptionalCoordinateGenerator K u φ i k) := by
  exact quadraticEigenFixedGenerator_regular _ _ _ _ _ _
    (e11UnitCoveredExceptionalChartCoordinate_regular K u φ i k)

end
end E11Paper1

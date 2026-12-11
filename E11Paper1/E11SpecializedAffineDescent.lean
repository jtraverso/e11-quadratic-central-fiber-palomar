module

public import E11Paper1.E11SpecializedAffineCharts
public import E11Paper1.QuadraticAffineSchemeDescent
public import E11Paper1.QuadraticInvariantSchemeMaps

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)
variable (K : Type) [CommRing K] (φ : E11EvenBaseAlgebra K →+* B) (i : Fin 16)

/-- The descended chart is constructed from the fixed sections of the actual
specialized affine chart. No existence of a descended chart is assumed. -/
def e11UnitDescendedExceptionalChart : Scheme :=
  Spec (CommRingCat.of (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))

def e11UnitExceptionalChartDescentMap :
    e11UnitTwistedExceptionalChart u K φ i ⟶ e11UnitDescendedExceptionalChart u K φ i :=
  quadraticAffineSchemeDescentMap (e11UnitTwistedExceptionalChartDeckIso u K φ i)

def e11UnitDescendedExceptionalChartBaseMap :
    e11UnitDescendedExceptionalChart u K φ i ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)))

/-- Effective descent of every specialized E11 chart, along the original
unit-root cover, with the actual cover projection on the upper left. -/
theorem e11UnitExceptionalChartDescent_isPullback [Invertible (2 : B)] :
    IsPullback (e11UnitExceptionalChartDescentMap u K φ i)
      (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
      (e11UnitDescendedExceptionalChartBaseMap u K φ i)
      (quadraticUnitCoverMap u) :=
  quadraticAffineSchemeEffectiveDescent_isPullback u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)

/-- The descended chart already has its own map to the twisted equation. -/
def e11UnitDescendedExceptionalChartFamilyMap :
    e11UnitDescendedExceptionalChart u K φ i ⟶
      Spec (CommRingCat.of (QuadraticEquationAlgebra
        ((u : B) * φ (e11BaseQuarticMonomial K)))) :=
  quadraticInvariantSchemeDescendedMap (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartInclusion u K φ i ≫ e11UnitTwistedExceptionalMap K φ u)
    (e11UnitTwistedExceptionalChartDeck_over_twisted u K φ i)

theorem e11UnitDescendedExceptionalChartFamilyMap_factor :
    e11UnitExceptionalChartDescentMap u K φ i ≫
        e11UnitDescendedExceptionalChartFamilyMap u K φ i =
      e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalMap K φ u :=
  quadraticInvariantSchemeDescendedMap_factor
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartInclusion u K φ i ≫ e11UnitTwistedExceptionalMap K φ u)
    (e11UnitTwistedExceptionalChartDeck_over_twisted u K φ i)

end
end E11Paper1

module

public import E11Paper1.E11CoveredCoordinateStratumSmoothness
public import E11Paper1.QuadraticUnitCartesianSmoothDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

theorem e11UnitCoveredExceptionalChartToricMap_over_ground (i : Fin 16) :
    e11UnitCoveredExceptionalChartToricMap K u φ i ≫
      e11AffineChartStructureMap K (e11ExceptionalChartIndex i) =
    e11UnitTwistedExceptionalChartCoverProjection u K φ i ≫
      quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ := by
  rw [← e11AffineChartParameterMap_structureMap, ← Category.assoc,
    ← e11UnitCoveredExceptionalChartToricMap_over_normalizedParameter,
    Category.assoc]
  change e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    e11UnitTwistedExceptionalStructureMap K φ u = _
  rw [← e11UnitTwistedExceptionalCoverProjection_over_ground,
    ← Category.assoc, e11UnitTwistedExceptionalChartInclusion_over_cover]

/-- Every labelled intersection on the actual descended chart is smooth over
the literal original coefficient map. This includes singleton components;
global component gluing is a separate theorem. -/
theorem e11UnitDescendedExceptionalCoordinateStratum_smooth
    [IsNoetherianRing K] [Invertible (2 : K)] [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))] (i : Fin 16) (T : Finset (Fin 4)) :
    Smooth (e11UnitDescendedExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ) := by
  let κ := (Ideal.Quotient.mk (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)).comp
    (quadraticAffineSchemeDescendedBaseHom u
      (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
      (e11UnitTwistedExceptionalChartDeckIso u K φ i)
      (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i))
  let β := κ.comp (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
  have hp := (e11UnitExceptionalCoordinateStratumDescent_isPullback K u φ i T).flip.paste_vert
    (e11UnitExceptionalChartDescent_isPullback u K φ i)
  have hb : e11UnitDescendedExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitDescendedExceptionalChartBaseMap u K φ i = Spec.map (CommRingCat.ofHom κ) := by
    exact (Spec.map_comp (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u
      (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
      (e11UnitTwistedExceptionalChartDeckIso u K φ i)
      (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)))
      (CommRingCat.ofHom (Ideal.Quotient.mk
        (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)))).symm
  rw [hb] at hp
  have hβ : e11UnitDescendedExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ =
        Spec.map (CommRingCat.ofHom β) := by
    rw [← Category.assoc, hb]
    change Spec.map (CommRingCat.ofHom κ) ≫
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))) = _
    exact (Spec.map_comp (CommRingCat.ofHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K))))
      (CommRingCat.ofHom κ)).symm
  rw [hβ]
  apply quadraticUnitCartesian_smooth_descend u κ β
    (e11UnitExceptionalCoordinateStratumDescentMap K u φ i T)
    (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitTwistedExceptionalChartCoverProjection u K φ i) hp
  rw [← hβ, ← Category.assoc,
    ← (e11UnitExceptionalCoordinateStratumDescent_isPullback K u φ i T).w,
    Category.assoc]
  rw [← Category.assoc (e11UnitExceptionalChartDescentMap u K φ i),
    (e11UnitExceptionalChartDescent_isPullback u K φ i).w,
    Category.assoc, ← e11UnitCoveredExceptionalChartToricMap_over_ground]
  exact e11UnitCoveredExceptionalCoordinateStratum_smooth K u φ i T

end
end E11Paper1

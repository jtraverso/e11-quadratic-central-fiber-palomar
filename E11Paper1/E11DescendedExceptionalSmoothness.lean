module

public import E11Paper1.E11DescendedExceptionalStructure
public import E11Paper1.QuadraticAffineSchemeSmoothDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] [IsNoetherianRing K] [Invertible (2 : K)]
  {B : Type} [CommRing B] [Invertible (2 : B)] (u : Bˣ)
  (φ : E11EvenBaseAlgebra K →+* B) [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- Each actual fixed-section chart is smooth over the original ground base.
The coefficient map is etale; arbitrary specialization is not claimed smooth. -/
theorem e11UnitDescendedExceptionalChartGroundMap_smooth (i : Fin 16) :
    Smooth (e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ) := by
  let β := φ.comp (algebraMap K (E11EvenBaseAlgebra K))
  let κ := quadraticAffineSchemeDescendedBaseHom u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
  change Smooth (Spec.map (CommRingCat.ofHom κ) ≫ Spec.map (CommRingCat.ofHom β))
  rw [← Spec.map_comp (CommRingCat.ofHom β) (CommRingCat.ofHom κ)]
  apply quadraticAffineSchemeDescendedGroundMap_smooth u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
    (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
  change Smooth (e11UnitTwistedExceptionalChartCoverProjection u K φ i ≫
    quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ)
  rw [← e11UnitTwistedExceptionalChartInclusion_over_cover u K φ i, Category.assoc,
    e11UnitTwistedExceptionalCoverProjection_over_ground]
  letI := e11UnitTwistedExceptionalModel_smooth K φ u
  infer_instance

/-- Smoothness of the actual glued descended model, over its literal ground
structural map. This is not identification with the manuscript modification. -/
theorem e11UnitDescendedExceptionalModel_smooth :
    Smooth (e11UnitDescendedExceptionalStructureMap K u φ) := by
  apply smooth_of_smooth_chart_restrictions (e11UnitDescendedExceptionalSchemeGlueData K u φ)
  intro i
  exact (e11UnitDescendedExceptionalStructureMap_chart K u φ i).symm ▸
    e11UnitDescendedExceptionalChartGroundMap_smooth K u φ i

end
end E11Paper1

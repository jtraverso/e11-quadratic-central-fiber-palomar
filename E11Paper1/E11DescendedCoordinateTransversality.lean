module

public import E11Paper1.E11DescendedCoordinateGenerators
public import E11Paper1.E11CoordinateQuotientRegularity
public import E11Paper1.RegularSequenceQuotientCriterion

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

/-- The ideal of the ACTUAL descended coordinate intersection is generated
by the corresponding fixed generators, not only by their covered images. -/
theorem e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_generatorSup
    (i : Fin 16) (T : Finset (Fin 4)) :
    e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T =
      T.sup (fun k => Ideal.span {e11UnitDescendedExceptionalCoordinateGenerator K u φ i k}) := by
  rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_sum]
  simp only [e11UnitDescendedExceptionalCoordinateComponentIdeal_span, Finset.sup_eq_iSup]

theorem e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList
    (i : Fin 16) (ks : List (Fin 4)) :
    e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i ks.toFinset =
      Ideal.ofList (ks.map (e11UnitDescendedExceptionalCoordinateGenerator K u φ i)) := by
  rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_generatorSup,
    ideal_ofList_map_eq_finset_sup]

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- Transversality survives descent in the literal quotient by ANY earlier
coordinate stratum. Injectivity of its map upstairs and a root UNIT suffice;
no primeness, nonemptiness, or irreducibility hypothesis is supplied. -/
theorem e11UnitDescendedExceptionalCoordinateGenerator_regular_mod_stratum
    (i : Fin 16) (T : Finset (Fin 4)) (k : Fin 4) (hk : k ∉ T) :
    IsRegular (Ideal.Quotient.mk (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)
      (e11UnitDescendedExceptionalCoordinateGenerator K u φ i k)) := by
  let f := idealQuotientBaseChangeHom
    (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
    (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T) le_rfl
  have hf : Function.Injective f := by
    change Function.Injective (Ideal.quotientMap
      (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)
      (quadraticFixedSubring
        (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      le_rfl)
    exact Ideal.quotientMap_injective
  apply isRegular_of_injective_ringHom f hf
  change IsRegular (Ideal.Quotient.mk _
    (e11UnitCoveredExceptionalChartCoordinate K u φ i k *
      ((quadraticSchemeRootUnit u (e11UnitTwistedExceptionalChartCoverProjection u K φ i) ^
        (-e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i) (Finsupp.single k 1)) :
          Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤)ˣ) : _)))
  rw [map_mul]
  exact (e11UnitCoveredExceptionalCoordinateStratumQuotient_coordinate_regular
    K u φ i T k hk).mul
      ((quadraticSchemeRootUnit u (e11UnitTwistedExceptionalChartCoverProjection u K φ i) ^
        (-e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i) (Finsupp.single k 1))).isUnit.map
          (Ideal.Quotient.mk (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T))).isRegular

end
end E11Paper1

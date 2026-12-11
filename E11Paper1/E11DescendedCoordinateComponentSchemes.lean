module

public import E11Paper1.E11DescendedCoordinateComponentIdeals
public import E11Paper1.AffineIdealBaseChange

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- A labelled coordinate intersection as a closed subscheme of the actual
covered chart, via its canonical global-section isomorphism. -/
def e11UnitCoveredExceptionalCoordinateStratumι (i : Fin 16) (T : Finset (Fin 4)) :
    Spec (CommRingCat.of (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
        e11UnitTwistedExceptionalChart u K φ i :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T))) ≫
      (e11UnitTwistedExceptionalChart u K φ i).isoSpec.inv

def e11UnitDescendedExceptionalCoordinateStratumι (i : Fin 16) (T : Finset (Fin 4)) :
    Spec (CommRingCat.of ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
      e11UnitDescendedExceptionalChart u K φ i :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)))

def e11UnitExceptionalCoordinateStratumDescentMap (i : Fin 16) (T : Finset (Fin 4)) :
    Spec (CommRingCat.of (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
    Spec (CommRingCat.of ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)) :=
  Spec.map (CommRingCat.ofHom (idealQuotientBaseChangeHom (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)
      (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T) le_rfl))

instance e11UnitCoveredExceptionalCoordinateStratumι_isClosedImmersion
    (i : Fin 16) (T : Finset (Fin 4)) :
    IsClosedImmersion (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T) := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  unfold e11UnitCoveredExceptionalCoordinateStratumι
  infer_instance

instance e11UnitDescendedExceptionalCoordinateStratumι_isClosedImmersion
    (i : Fin 16) (T : Finset (Fin 4)) :
    IsClosedImmersion (e11UnitDescendedExceptionalCoordinateStratumι K u φ i T) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable [Invertible (2 : B)]

/-- Effective descent of the actual closed subschemes of all labelled
coordinate intersections, including singleton divisors. -/
theorem e11UnitExceptionalCoordinateStratumDescent_isPullback
    (i : Fin 16) (T : Finset (Fin 4)) :
    CategoryTheory.IsPullback (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T)
      (e11UnitExceptionalCoordinateStratumDescentMap K u φ i T)
      (e11UnitExceptionalChartDescentMap u K φ i)
      (e11UnitDescendedExceptionalCoordinateStratumι K u φ i T) := by
  have h := idealQuotientBaseChange_isPullback (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
    (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T) le_rfl
    (e11UnitDescendedExceptionalCoordinateStratumIdeal_effective K u φ i T)
  apply h.of_iso' (Iso.refl _) (e11UnitTwistedExceptionalChart u K φ i).isoSpec
    (Iso.refl _) (Iso.refl _)
  · simp [e11UnitCoveredExceptionalCoordinateStratumι]
  · simp [e11UnitExceptionalCoordinateStratumDescentMap]
  · simp [e11UnitExceptionalChartDescentMap, quadraticAffineSchemeDescentMap]
  · simp [e11UnitDescendedExceptionalCoordinateStratumι]

theorem e11UnitExceptionalCoordinateStratumDescentMap_etale
    (i : Fin 16) (T : Finset (Fin 4)) :
    Etale (e11UnitExceptionalCoordinateStratumDescentMap K u φ i T) :=
  MorphismProperty.of_isPullback (e11UnitExceptionalCoordinateStratumDescent_isPullback K u φ i T)
    (MorphismProperty.of_isPullback (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
      (quadraticUnitCoverMap_etale u))

theorem e11UnitExceptionalCoordinateStratumDescentMap_fpqc
    (i : Fin 16) (T : Finset (Fin 4)) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (e11UnitExceptionalCoordinateStratumDescentMap K u φ i T) := by
  have h := e11UnitExceptionalCoordinateStratumDescent_isPullback K u φ i T
  have hc := (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
  have hu := quadraticUnitCoverMap_fpqc u
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h
      (MorphismProperty.of_isPullback (P := @Surjective) hc hu.1.1),
    MorphismProperty.of_isPullback (P := @Flat) h
      (MorphismProperty.of_isPullback (P := @Flat) hc hu.1.2)⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h
      (MorphismProperty.of_isPullback (P := @QuasiCompact) hc hu.2)⟩

end
end E11Paper1

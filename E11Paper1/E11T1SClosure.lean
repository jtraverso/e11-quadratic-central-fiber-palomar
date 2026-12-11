module

public import E11Paper1.E11GenericStratumRegularity
public import E11Paper1.E11GlobalCentralFiberComponentDecomposition
public import E11Paper1.E11GlobalRayStratumSmoothness
public import E11Paper1.SmoothQuotientLocalization

@[expose] public section

/-!
# T1-S obligations 1 and 2 on the ACTUAL sixteen-chart descended model

Over a field `K` with `2` invertible (e.g. `ℂ`):
* every local ring of every actual descended chart, at EVERY prime, is regular;
* every localized actual ray stratum (any finite label set, any prime containing
  it) is a regular local ring and a domain.
No regularity, domain or minimality hypotheses are added: regularity is derived
from the kernel-checked smoothness of the actual charts and strata over `K`.
-/

namespace E11Paper1

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

variable (K : Type) [Field K] [Invertible (2 : K)]
  {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- The literal ground structure ring map `K → Γ(chart)` of an actual descended chart. -/
abbrev e11UnitDescendedChartGroundHom (i : Fin 16) :
    K →+* quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)) :=
  (quadraticAffineSchemeDescendedBaseHom u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)).comp
      (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))

theorem e11UnitDescendedChartGroundHom_smooth (i : Fin 16) :
    (e11UnitDescendedChartGroundHom K u φ i).Smooth := by
  have h := e11UnitDescendedExceptionalChartGroundMap_smooth K u φ i
  unfold e11UnitDescendedExceptionalChartBaseMap e11UnitCoefficientGroundMap at h
  erw [← Spec.map_comp] at h
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h

/-- Every actual coordinate stratum quotient is smooth over `K` as a ring map. -/
theorem e11UnitDescendedCoordinateStratumGroundHom_smooth (i : Fin 16) (T : Finset (Fin 4)) :
    ((Ideal.Quotient.mk (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)).comp
      (e11UnitDescendedChartGroundHom K u φ i)).Smooth := by
  have h := e11UnitDescendedExceptionalCoordinateStratum_smooth K u φ i T
  have hβ : e11UnitDescendedExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ =
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T)).comp
            (e11UnitDescendedChartGroundHom K u φ i))) := by
    unfold e11UnitDescendedExceptionalCoordinateStratumι
      e11UnitDescendedExceptionalChartBaseMap e11UnitCoefficientGroundMap
    erw [← Spec.map_comp, ← Spec.map_comp] <;> rfl
  rw [hβ] at h
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h

/-- OBLIGATION 1 (all points). The regular-local equality at EVERY prime of every
actual descended chart. -/
theorem e11UnitDescendedChart_atPrime_regular
    (i : Fin 16)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] :
    ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  letI := (e11UnitDescendedChartGroundHom K u φ i).toAlgebra
  haveI : Algebra.Smooth K _ := e11UnitDescendedChartGroundHom_smooth K u φ i
  exact smooth_localization_regular K _ p

theorem e11UnitDescendedChart_atPrime_regularLocal_equality'
    (i : Fin 16)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) =
      (Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
        (IsLocalRing.CotangentSpace (Localization.AtPrime p)) : WithBot ℕ∞) := by
  letI := (e11UnitDescendedChartGroundHom K u φ i).toAlgebra
  haveI : Algebra.Smooth K _ := e11UnitDescendedChartGroundHom_smooth K u φ i
  exact smooth_localization_regular_cotangent K _ p

/-- Every actual chart local ring is a domain, at every prime. -/
theorem e11UnitDescendedChart_atPrime_isDomain
    (i : Fin 16)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  letI := (e11UnitDescendedChartGroundHom K u φ i).toAlgebra
  haveI : Algebra.Smooth K _ := e11UnitDescendedChartGroundHom_smooth K u φ i
  exact smooth_localization_isDomain K _ p

/-- Smoothness of the actual ray stratum quotient at any prime containing it. -/
theorem e11UnitDescendedChartRayStratumGroundHom_smooth_of_le
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    ((Ideal.Quotient.mk (e11UnitDescendedChartRayStratumIdeal K u φ i S)).comp
      (e11UnitDescendedChartGroundHom K u φ i)).Smooth := by
  have hS := e11UnitDescendedChartRayStratum_labels_present_atPrime K u φ i S p hp
  rw [e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS]
  exact e11UnitDescendedCoordinateStratumGroundHom_smooth K u φ i _

/-- OBLIGATION 1/2 (strata). Every localized actual stratum is a domain, at every
prime containing it, with no minimality input. -/
theorem e11UnitDescendedChartRayStratum_atPrime_quotient_isDomain'
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    IsDomain ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedChartRayStratumIdeal K u φ i S)) :=
  localization_quotient_isDomain_of_smooth _ _
    (e11UnitDescendedChartRayStratumGroundHom_smooth_of_le K u φ i S p hp) p hp

end
end E11Paper1

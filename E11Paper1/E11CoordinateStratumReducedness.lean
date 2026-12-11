module

public import E11Paper1.EtaleDomainReduced
public import E11Paper1.E11CoveredCoordinateStratumSmoothness
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] [IsDomain K]

theorem e11AffineChartCoordinateStratumQuotient_domain
    (i : E11AffineChartIndex) (T : Finset (Fin 4)) :
    IsDomain (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) ⧸ e11AffineChartCoordinateStratumIdeal K i T) := by
  exact (coordinateStratumQuotientEquiv K
    (unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) T).toRingEquiv.toMulEquiv.isDomain _

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- All literal covered coordinate intersections are reduced over a domain,
including the empty set of vanishing coordinates. Etale does not mean domain. -/
theorem e11UnitCoveredExceptionalCoordinateStratumQuotient_reduced
    (i : Fin 16) (T : Finset (Fin 4)) :
    _root_.IsReduced (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T) := by
  letI := e11AffineChartCoordinateStratumQuotient_domain K (e11ExceptionalChartIndex i) T
  have h := e11UnitCoveredExceptionalCoordinateStratumToricMap_etale K u φ i T
  exact ringHomEtale_reduced_over_domain _
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h)

theorem e11UnitCoveredExceptionalCoordinateStratumIdeal_radical
    (i : Fin 16) (T : Finset (Fin 4)) :
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T).IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced _).mpr
    (e11UnitCoveredExceptionalCoordinateStratumQuotient_reduced K u φ i T)

theorem e11UnitDescendedExceptionalCoordinateStratumIdeal_radical
    (i : Fin 16) (T : Finset (Fin 4)) :
    (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T).IsRadical :=
  Ideal.IsRadical.comap _ (e11UnitCoveredExceptionalCoordinateStratumIdeal_radical K u φ i T)

theorem e11UnitDescendedExceptionalCoordinateStratumQuotient_reduced
    (i : Fin 16) (T : Finset (Fin 4)) :
    _root_.IsReduced ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (e11UnitDescendedExceptionalCoordinateStratumIdeal_radical K u φ i T)

theorem e11UnitDescendedExceptionalCoordinateStratum_reduced
    (i : Fin 16) (T : Finset (Fin 4)) :
    AlgebraicGeometry.IsReduced (Spec (CommRingCat.of ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T))) :=
  (affine_isReduced_iff _).mpr
    (e11UnitDescendedExceptionalCoordinateStratumQuotient_reduced K u φ i T)

end
end E11Paper1

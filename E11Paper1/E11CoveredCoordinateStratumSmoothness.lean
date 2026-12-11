module

public import E11Paper1.E11DescendedCoordinateComponentSchemes
public import E11Paper1.CoordinateStratumPolynomialQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem affineSchemePullbackSectionHom_spec {A : Type} [CommRing A]
    {X : Scheme} [IsAffine X] (p : X ⟶ Spec (CommRingCat.of A)) :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (affineSchemePullbackSectionHom p)) = p := by
  change X.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ p.appTop) = p
  rw [Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality]
  simp

variable (K : Type) [CommRing K]

def e11AffineChartCoordinateStratumι (i : E11AffineChartIndex) (T : Finset (Fin 4)) :
    Spec (CommRingCat.of (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) ⧸ e11AffineChartCoordinateStratumIdeal K i T)) ⟶
        e11AffineChart K i :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (e11AffineChartCoordinateStratumIdeal K i T)))

theorem e11AffineChartCoordinateStratum_smooth (i : E11AffineChartIndex) (T : Finset (Fin 4)) :
    Smooth (e11AffineChartCoordinateStratumι K i T ≫ e11AffineChartStructureMap K i) := by
  have h := coordinateStratumQuotient_smooth K
    (unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) T
  change Algebra.Smooth K (_ ⧸ e11AffineChartCoordinateStratumIdeal K i T) at h
  letI := h
  change Smooth (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K _)))
  rw [← Spec.map_comp]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K
    (_ ⧸ e11AffineChartCoordinateStratumIdeal K i T))))
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr h)

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

theorem e11UnitCoveredExceptionalCoordinateStratumIdeal_map
    (i : Fin 16) (T : Finset (Fin 4)) :
    Ideal.map (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
      (e11AffineChartCoordinateStratumIdeal K (e11ExceptionalChartIndex i) T) =
        e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T := by
  simp only [e11AffineChartCoordinateStratumIdeal, e11AffineChartCoordinateComponentIdeal,
    Ideal.map_iSup, Ideal.map_span, Set.image_singleton,
    e11UnitCoveredExceptionalCoordinateStratumIdeal,
    e11UnitCoveredExceptionalCoordinateComponentIdeal,
    e11UnitCoveredExceptionalChartCoordinate]

def e11UnitCoveredExceptionalCoordinateStratumToricMap (i : Fin 16) (T : Finset (Fin 4)) :
    Spec (CommRingCat.of (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
    Spec (CommRingCat.of (UnimodularAffineToricCoordinateRing K
      (e11AffineChartMatrix (e11ExceptionalChartIndex i))
      (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i)) ⧸
        e11AffineChartCoordinateStratumIdeal K (e11ExceptionalChartIndex i) T)) :=
  Spec.map (CommRingCat.ofHom (idealQuotientBaseChangeHom
    (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11AffineChartCoordinateStratumIdeal K (e11ExceptionalChartIndex i) T)
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      (e11UnitCoveredExceptionalCoordinateStratumIdeal_map K u φ i T)))))

/-- The actual covered stratum is the base change of the polynomial coordinate
stratum, not merely a ring abstractly isomorphic to some smooth ring. -/
theorem e11UnitCoveredExceptionalCoordinateStratumToric_isPullback
    (i : Fin 16) (T : Finset (Fin 4)) :
    IsPullback (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T)
      (e11UnitCoveredExceptionalCoordinateStratumToricMap K u φ i T)
      (e11UnitCoveredExceptionalChartToricMap K u φ i)
      (e11AffineChartCoordinateStratumι K (e11ExceptionalChartIndex i) T) := by
  have h := idealQuotientBaseChange_isPullback
    (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11AffineChartCoordinateStratumIdeal K (e11ExceptionalChartIndex i) T)
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      (e11UnitCoveredExceptionalCoordinateStratumIdeal_map K u φ i T)))
    (e11UnitCoveredExceptionalCoordinateStratumIdeal_map K u φ i T)
  apply h.of_iso' (Iso.refl _) (e11UnitTwistedExceptionalChart u K φ i).isoSpec
    (Iso.refl _) (Iso.refl _)
  · simp [e11UnitCoveredExceptionalCoordinateStratumι]
  · simp [e11UnitCoveredExceptionalCoordinateStratumToricMap]
  · simpa using (affineSchemePullbackSectionHom_spec
      (e11UnitCoveredExceptionalChartToricMap K u φ i))
  · simp [e11AffineChartCoordinateStratumι]

theorem e11UnitCoveredExceptionalCoordinateStratumToricMap_etale
    (i : Fin 16) (T : Finset (Fin 4)) [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Etale (e11UnitCoveredExceptionalCoordinateStratumToricMap K u φ i T) :=
  MorphismProperty.of_isPullback
    (e11UnitCoveredExceptionalCoordinateStratumToric_isPullback K u φ i T)
    (e11UnitCoveredExceptionalChartToricMap_etale K u φ i)

theorem e11UnitCoveredExceptionalCoordinateStratum_smooth
    (i : Fin 16) (T : Finset (Fin 4)) [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Smooth (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitCoveredExceptionalChartToricMap K u φ i ≫
        e11AffineChartStructureMap K (e11ExceptionalChartIndex i)) := by
  rw [← Category.assoc,
    (e11UnitCoveredExceptionalCoordinateStratumToric_isPullback K u φ i T).w,
    Category.assoc]
  letI := e11UnitCoveredExceptionalCoordinateStratumToricMap_etale K u φ i T
  letI := e11AffineChartCoordinateStratum_smooth K (e11ExceptionalChartIndex i) T
  infer_instance

end
end E11Paper1

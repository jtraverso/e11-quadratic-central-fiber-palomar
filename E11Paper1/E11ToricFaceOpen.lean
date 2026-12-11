module

public import E11Paper1.E11ToricSNCBoundary
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/-!
# Coordinate face opens of the E11 toric charts

For a regular four-dimensional cone, the affine open corresponding to a
coordinate face is obtained by inverting the coordinates not belonging to
that face.  This file constructs that open as an explicit localization of the
certified semigroup algebra.  These are the overlap objects needed for the
eventual `Scheme.GlueData`.
-/

/-- Generic spectrum of a localization away from one element.  Keeping this
helper independent of the dependent E11 matrix proofs makes the open-
immersion instance inexpensive to elaborate. -/
abbrev LocalizationAwaySpec (A : Type u) [CommRing A] (f : A) : Scheme :=
  Spec (CommRingCat.of (Localization.Away f))

/-- Canonical morphism from a localization-away spectrum. -/
def localizationAwaySpecι
    (A : Type u) [CommRing A] (f : A) :
    LocalizationAwaySpec A f ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))

set_option maxHeartbeats 800000 in
/-- The generic localization-away morphism is an open immersion. -/
theorem localizationAwaySpecι_isOpenImmersion
    (A : Type u) [CommRing A] (f : A) :
    IsOpenImmersion (localizationAwaySpecι A f) := by
  simpa only [localizationAwaySpecι] using
    (Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of A) f)

/-- One polynomial coordinate transported back to the certified semigroup
coordinate ring of a global chart occurrence. -/
def e11AffineChartCoordinate
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) (k : Fin 4) :
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) :=
  (unimodularAffineToricCoordinateRingEquiv R
    (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)).symm
      (MvPolynomial.X k)

/-- Product of the coordinates complementary to a face.  Localizing at this
element makes exactly those complementary coordinates invertible. -/
def e11AffineChartFaceElement
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) :=
  ∏ k ∈ faceᶜ, e11AffineChartCoordinate R i k

/-- In polynomial coordinates, the face-localizing element is literally the
product of the complementary variables. -/
theorem e11AffineChartFaceElement_equiv
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    (unimodularAffineToricCoordinateRingEquiv R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
        (e11AffineChartFaceElement R i face) =
      ∏ k ∈ faceᶜ, MvPolynomial.X k := by
  simp [e11AffineChartFaceElement, e11AffineChartCoordinate]

/-- Coordinate ring of the open chart attached to a face. -/
abbrev E11AffineChartFaceLocalizationRing
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :=
  Localization.Away (e11AffineChartFaceElement R i face)

/-- Affine scheme representing the coordinate face open. -/
abbrev E11AffineChartFaceOpen
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) : Scheme :=
  LocalizationAwaySpec
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))
    (e11AffineChartFaceElement R i face)

/-- Canonical localization morphism from a coordinate face open into its
ambient affine toric chart. -/
def e11AffineChartFaceOpenι
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceOpen R i face ⟶ e11AffineChart R i :=
  localizationAwaySpecι
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))
    (e11AffineChartFaceElement R i face)

/-- A coordinate face localization is an actual open immersion. -/
theorem e11AffineChartFaceOpen_isOpenImmersion
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    IsOpenImmersion (e11AffineChartFaceOpenι R i face) := by
  unfold e11AffineChartFaceOpenι
  exact localizationAwaySpecι_isOpenImmersion _ _

/-- Structure morphism of a coordinate face open, defined by restriction of
the ambient chart structure morphism. -/
def e11AffineChartFaceStructureMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceOpen R i face ⟶ Spec (CommRingCat.of R) :=
  e11AffineChartFaceOpenι R i face ≫ e11AffineChartStructureMap R i

/-- Every coordinate face open remains smooth over the coefficient ring. -/
theorem e11AffineChartFaceStructureMap_smooth
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    Smooth (e11AffineChartFaceStructureMap R i face) := by
  letI : IsOpenImmersion (e11AffineChartFaceOpenι R i face) :=
    e11AffineChartFaceOpen_isOpenImmersion R i face
  letI : Smooth (e11AffineChartFaceOpenι R i face) := by infer_instance
  letI : Smooth (e11AffineChartStructureMap R i) :=
    e11AffineChart_structureMap_smooth R i
  unfold e11AffineChartFaceStructureMap
  infer_instance

/-- Restriction of the canonical coordinate boundary to a coordinate face
open.  It is defined scheme-theoretically as the relevant pullback. -/
abbrev E11AffineChartFaceBoundary
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) : Scheme :=
  pullback (e11AffineChartBoundaryι R i)
    (e11AffineChartFaceOpenι R i face)

/-- Inclusion of the restricted boundary into the coordinate face open. -/
def e11AffineChartFaceBoundaryι
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceBoundary R i face ⟶
      E11AffineChartFaceOpen R i face :=
  pullback.snd (e11AffineChartBoundaryι R i)
    (e11AffineChartFaceOpenι R i face)

/-- Ideal sheaf of the coordinate boundary restricted to a face open. -/
def e11AffineChartFaceBoundaryIdealSheaf
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    (E11AffineChartFaceOpen R i face).IdealSheafData :=
  (e11AffineChartFaceBoundaryι R i face).ker

/-- Restricting the chart boundary ideal sheaf to a face open gives exactly
the ideal sheaf of the pulled-back boundary. -/
theorem e11AffineChartFaceBoundaryIdealSheaf_eq_comap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    e11AffineChartFaceBoundaryIdealSheaf R i face =
      (e11AffineChartBoundaryIdealSheaf R i).comap
        (e11AffineChartFaceOpenι R i face) := by
  let boundary := e11AffineChartBoundaryι R i
  let openι := e11AffineChartFaceOpenι R i face
  letI : IsClosedImmersion boundary := by
    dsimp [boundary, e11AffineChartBoundaryι]
    exact unimodularAffineToricBoundary_isClosedImmersion R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  change (pullback.snd boundary openι).ker = boundary.ker.comap openι
  rw [← pullbackSymmetry_hom_comp_fst boundary openι]
  rw [Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion boundary openι

/-- The subscheme attached to the restricted ideal sheaf recovers the
scheme-theoretic boundary on the face open. -/
theorem e11AffineChartFaceBoundaryIdealSheaf_toBoundary
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    Nonempty
      (Arrow.mk (e11AffineChartFaceBoundaryIdealSheaf R i face).subschemeι ≅
        Arrow.mk (e11AffineChartFaceBoundaryι R i face)) := by
  let f := e11AffineChartFaceBoundaryι R i face
  letI : IsClosedImmersion (e11AffineChartBoundaryι R i) := by
    unfold e11AffineChartBoundaryι
    exact unimodularAffineToricBoundary_isClosedImmersion R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  letI : IsClosedImmersion f := by
    dsimp [f, e11AffineChartFaceBoundaryι]
    infer_instance
  change Nonempty (Arrow.mk f.imageι ≅ Arrow.mk f)
  exact ⟨Arrow.isoMk (asIso f.toImage).symm (Iso.refl _) (by
    change inv f.toImage ≫ f = f.imageι
    apply (cancel_epi f.toImage).mp
    simp)⟩

/-- The boundary restricted to every coordinate face open is still a closed
subscheme. -/
theorem e11AffineChartFaceBoundary_isClosedImmersion
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    IsClosedImmersion (e11AffineChartFaceBoundaryι R i face) := by
  letI : IsClosedImmersion (e11AffineChartBoundaryι R i) := by
    unfold e11AffineChartBoundaryι
    exact unimodularAffineToricBoundary_isClosedImmersion R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  unfold e11AffineChartFaceBoundaryι
  infer_instance

/-- The restricted boundary square commutes with the ambient boundary and
face-open inclusions. -/
theorem e11AffineChartFaceBoundary_commutes
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    pullback.fst (e11AffineChartBoundaryι R i)
          (e11AffineChartFaceOpenι R i face) ≫
        e11AffineChartBoundaryι R i =
      e11AffineChartFaceBoundaryι R i face ≫
        e11AffineChartFaceOpenι R i face := by
  exact pullback.condition

end

end E11Paper1

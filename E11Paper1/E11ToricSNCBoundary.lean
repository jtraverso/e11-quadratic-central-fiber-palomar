module

public import E11Paper1.E11ToricAtlasGluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/-!
# The global SNC boundary interface

Mathlib does not currently expose a standard scheme-theoretic predicate for
simple normal-crossings divisors.  We therefore state exactly the local model
needed in Paper 1: a global closed subscheme whose pullback to every chart of
the 96-chart E11 atlas is isomorphic, as a morphism, to the certified
squarefree coordinate boundary.
-/

/-- Canonical coordinate boundary in one occurrence of the global E11
atlas. -/
def e11AffineChartBoundaryι
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    UnimodularAffineToricBoundaryScheme R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i) ⟶
      e11AffineChart R i :=
  unimodularAffineToricBoundaryι R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)

/-- Canonical ideal sheaf of the coordinate boundary on one affine chart.
It is defined as the kernel of the already certified closed immersion, so it
contains no additional geometric premise. -/
def e11AffineChartBoundaryIdealSheaf
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    (e11AffineChart R i).IdealSheafData :=
  (e11AffineChartBoundaryι R i).ker

/-- The closed subscheme associated to the canonical chart ideal sheaf is
the previously constructed coordinate boundary, as an arrow into the chart. -/
theorem e11AffineChartBoundaryIdealSheaf_toBoundary
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    Nonempty
      (Arrow.mk (e11AffineChartBoundaryIdealSheaf R i).subschemeι ≅
        Arrow.mk (e11AffineChartBoundaryι R i)) := by
  let f := e11AffineChartBoundaryι R i
  letI : IsClosedImmersion f := by
    dsimp [f, e11AffineChartBoundaryι]
    exact unimodularAffineToricBoundary_isClosedImmersion R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  change Nonempty (Arrow.mk f.imageι ≅ Arrow.mk f)
  exact ⟨Arrow.isoMk (asIso f.toImage).symm (Iso.refl _) (by
    change inv f.toImage ≫ f = f.imageι
    apply (cancel_epi f.toImage).mp
    simp)⟩

/-- Pulling back the closed subscheme of an ideal sheaf is the same arrow as
the closed subscheme attached to the pulled-back ideal.  The source pullback
is written in the order used by the E11 SNC interface. -/
def pullbackSndSubschemeIsoComap
    {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) :
    Arrow.mk (pullback.snd I.subschemeι f) ≅
      Arrow.mk (I.comap f).subschemeι :=
  Arrow.isoMk
    (pullbackSymmetry I.subschemeι f ≪≫ (I.comapIso f).symm)
    (Iso.refl _) (by simp)

/-- Transporting an ideal sheaf through an isomorphism transports its closed
subscheme as an arrow. -/
def comapSubschemeArrowIsoOfIso
    {X Y : Scheme.{u}} (I : Y.IdealSheafData) (e : X ≅ Y) :
    Arrow.mk (I.comap e.hom).subschemeι ≅ Arrow.mk I.subschemeι :=
  Arrow.isoMk
    (I.comapIso e.hom ≪≫ asIso (pullback.snd e.hom I.subschemeι))
    e (by simp)

/-- A boundary on the glued E11 scheme has simple coordinate normal
crossings when it is closed and, on each canonical open chart, its pullback
is isomorphic as an arrow to the squarefree coordinate boundary. -/
def IsE11CoordinateSNCBoundary
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    {B : Scheme.{u}} (boundary : B ⟶ G.data.glued) : Prop :=
  IsClosedImmersion boundary ∧
    ∀ j, Nonempty
      (Arrow.mk (pullback.snd boundary (G.data.ι j)) ≅
        Arrow.mk (e11AffineChartBoundaryι R (G.indexEquiv j)))

/-- Ideal-sheaf form of the E11 SNC condition.  It is the natural input for
constructing the global central fibre: Mathlib constructs the corresponding
closed subscheme and its inclusion from the ideal sheaf. -/
def IsE11CoordinateSNCIdealSheaf
    {R : Type u} [CommRing R] (G : E11ToricAtlasGlueData R)
    (I : G.data.glued.IdealSheafData) : Prop :=
  ∀ j, Nonempty
    (Arrow.mk (pullback.snd I.subschemeι (G.data.ι j)) ≅
      Arrow.mk (e11AffineChartBoundaryι R (G.indexEquiv j)))

/-- A compatible global ideal sheaf with the coordinate local models defines
an actual closed E11 coordinate-SNC boundary. -/
theorem IsE11CoordinateSNCIdealSheaf.toBoundary
    {R : Type u} [CommRing R] {G : E11ToricAtlasGlueData R}
    {I : G.data.glued.IdealSheafData}
    (h : IsE11CoordinateSNCIdealSheaf G I) :
    IsE11CoordinateSNCBoundary G I.subschemeι := by
  exact ⟨inferInstance, h⟩

/-- The restriction of a global E11 coordinate-SNC boundary to every atlas
chart remains a closed immersion. -/
theorem IsE11CoordinateSNCBoundary.chartRestriction_isClosedImmersion
    {R : Type u} [CommRing R] {G : E11ToricAtlasGlueData R}
    {B : Scheme.{u}} {boundary : B ⟶ G.data.glued}
    (h : IsE11CoordinateSNCBoundary G boundary) (j : G.data.J) :
    IsClosedImmersion (pullback.snd boundary (G.data.ι j)) := by
  letI : IsClosedImmersion boundary := h.1
  infer_instance

/-- The canonical local equation appearing in every chart of the global
atlas is a squarefree product of distinct coordinates. -/
theorem e11AffineChartBoundary_coordinateNormalCrossings
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    CoordinateNormalCrossingsEquation R
      ((unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
        (unimodularAffineToricBoundaryElement R
          (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))) :=
  (unimodularAffineToricChart_localGeometry R
    (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)).2

/-- The scheme-theoretic and equation-theoretic local consequences of an E11
coordinate-SNC boundary, packaged together for downstream use. -/
theorem IsE11CoordinateSNCBoundary.localModel
    {R : Type u} [CommRing R] {G : E11ToricAtlasGlueData R}
    {B : Scheme.{u}} {boundary : B ⟶ G.data.glued}
    (h : IsE11CoordinateSNCBoundary G boundary) (j : G.data.J) :
    IsClosedImmersion (pullback.snd boundary (G.data.ι j)) ∧
      Nonempty
        (Arrow.mk (pullback.snd boundary (G.data.ι j)) ≅
          Arrow.mk (e11AffineChartBoundaryι R (G.indexEquiv j))) ∧
      CoordinateNormalCrossingsEquation R
        ((unimodularAffineToricCoordinateRingEquiv R
            (e11AffineChartMatrix (G.indexEquiv j))
            (e11AffineChartMatrix_det_isUnit (G.indexEquiv j)))
          (unimodularAffineToricBoundaryElement R
            (e11AffineChartMatrix (G.indexEquiv j))
            (e11AffineChartMatrix_det_isUnit (G.indexEquiv j)))) := by
  exact ⟨h.chartRestriction_isClosedImmersion j, h.2 j,
    e11AffineChartBoundary_coordinateNormalCrossings R (G.indexEquiv j)⟩

end

end E11Paper1

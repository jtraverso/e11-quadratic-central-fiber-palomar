module

public import E11Paper1.E11ToricOverlapCombinatorics

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

/-!
# Face-localized overlap data for the E11 atlas

This structure strengthens the abstract E11 atlas glue data by requiring every
pairwise overlap to be one of the explicit coordinate-face localizations and
every transition to be an isomorphism over the coefficient base.  Since the
underlying object is genuine `Scheme.GlueData`, its identity, inverse and
cocycle laws are already part of the data.  The main theorem below derives
compatibility of all chart structure maps rather than assuming it separately.
-/

/-- Scheme glue data for the E11 atlas with every overlap realized as an
explicit coordinate-face localization on both sides. -/
structure E11ToricFaceOverlapGlueData
    (R : Type u) [CommRing R]
    extends E11ToricAtlasGlueData R where
  overlapFace : data.J → data.J → Finset (Fin 4)
  overlapFace_eq : ∀ i j,
    overlapFace i j =
      e11AffineChartOverlapFace (indexEquiv i) (indexEquiv j)
  overlapIso : ∀ i j,
    data.V (i, j) ≅
      E11AffineChartFaceOpen R (indexEquiv i) (overlapFace i j)
  overlapIso_hom_faceOpenι : ∀ i j,
    (overlapIso i j).hom ≫
        e11AffineChartFaceOpenι R (indexEquiv i) (overlapFace i j) =
      data.f i j ≫ (chartIso i).hom
  faceTransition : ∀ i j,
    E11AffineChartFaceOpen R (indexEquiv i) (overlapFace i j) ≅
      E11AffineChartFaceOpen R (indexEquiv j) (overlapFace j i)
  transition_compatible : ∀ i j,
    data.t i j ≫ (overlapIso j i).hom =
      (overlapIso i j).hom ≫ (faceTransition i j).hom
  transition_over_base : ∀ i j,
    (faceTransition i j).hom ≫
        e11AffineChartFaceStructureMap R (indexEquiv j) (overlapFace j i) =
      e11AffineChartFaceStructureMap R (indexEquiv i) (overlapFace i j)

/-- Global descent datum for the coordinate boundary.  Instead of supplying
96 unrelated arrow isomorphisms, one supplies one ideal sheaf on the glued
scheme and proves that its restriction is the canonical boundary ideal on
every chart. -/
structure E11ToricBoundaryDescentData
    (R : Type u) [CommRing R] where
  glue : E11ToricFaceOverlapGlueData R
  ideal : glue.data.glued.IdealSheafData
  chartIdeal_eq : ∀ j,
    ideal.comap (glue.data.ι j) =
      (e11AffineChartBoundaryIdealSheaf R (glue.indexEquiv j)).comap
        (glue.chartIso j).hom

namespace E11ToricFaceOverlapGlueData

/-- The pairwise face-transition equations imply compatibility of every local
structure morphism.  Consequently no separate compatibility premise is
needed to construct the global morphism. -/
theorem structureMapsCompatible
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R) :
    G.toE11ToricAtlasGlueData.StructureMapsCompatible := by
  intro i j
  change
    G.data.f i j ≫
        ((G.chartIso i).hom ≫
          e11AffineChartStructureMap R (G.indexEquiv i)) =
      (G.data.t i j ≫ G.data.f j i) ≫
        ((G.chartIso j).hom ≫
          e11AffineChartStructureMap R (G.indexEquiv j))
  calc
    G.data.f i j ≫
          ((G.chartIso i).hom ≫
            e11AffineChartStructureMap R (G.indexEquiv i)) =
        (G.overlapIso i j).hom ≫
          e11AffineChartFaceStructureMap R
            (G.indexEquiv i) (G.overlapFace i j) := by
              simpa only [e11AffineChartFaceStructureMap,
                Category.assoc] using
                congrArg
                  (fun q => q ≫
                    e11AffineChartStructureMap R (G.indexEquiv i))
                  (G.overlapIso_hom_faceOpenι i j).symm
    _ = (G.overlapIso i j).hom ≫
          (G.faceTransition i j).hom ≫
            e11AffineChartFaceStructureMap R
              (G.indexEquiv j) (G.overlapFace j i) := by
              simpa only [Category.assoc] using
                congrArg (fun q => (G.overlapIso i j).hom ≫ q)
                  (G.transition_over_base i j).symm
    _ = G.data.t i j ≫ (G.overlapIso j i).hom ≫
          e11AffineChartFaceStructureMap R
            (G.indexEquiv j) (G.overlapFace j i) := by
              simpa only [Category.assoc] using
                congrArg
                  (fun q => q ≫
                    e11AffineChartFaceStructureMap R
                      (G.indexEquiv j) (G.overlapFace j i))
                  (G.transition_compatible i j).symm
    _ = (G.data.t i j ≫ G.data.f j i) ≫
          ((G.chartIso j).hom ≫
            e11AffineChartStructureMap R (G.indexEquiv j)) := by
              simpa only [e11AffineChartFaceStructureMap,
                Category.assoc] using
                congrArg
                  (fun q => G.data.t i j ≫ q ≫
                    e11AffineChartStructureMap R (G.indexEquiv j))
                  (G.overlapIso_hom_faceOpenι j i)

/-- Global structure morphism attached to face-localized E11 glue data. -/
def globalStructureMap
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R) :
    G.data.glued ⟶ Spec (CommRingCat.of R) :=
  G.toE11ToricAtlasGlueData.globalStructureMap G.structureMapsCompatible

/-- The global morphism obtained from face-localized overlaps is smooth. -/
theorem globalStructureMap_smooth
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R) :
    Smooth G.globalStructureMap :=
  G.toE11ToricAtlasGlueData.globalStructureMap_smooth
    G.structureMapsCompatible

end E11ToricFaceOverlapGlueData

namespace E11ToricBoundaryDescentData

/-- A descended global ideal with the certified chart restrictions satisfies
the exact ideal-sheaf SNC interface used by T1. -/
theorem toSNCIdealSheaf
    {R : Type u} [CommRing R] (D : E11ToricBoundaryDescentData R) :
    IsE11CoordinateSNCIdealSheaf
      D.glue.toE11ToricAtlasGlueData D.ideal := by
  intro j
  let chartIdeal :=
    e11AffineChartBoundaryIdealSheaf R (D.glue.indexEquiv j)
  refine ⟨pullbackSndSubschemeIsoComap D.ideal (D.glue.data.ι j) ≪≫ ?_⟩
  rw [D.chartIdeal_eq j]
  exact comapSubschemeArrowIsoOfIso chartIdeal (D.glue.chartIso j) ≪≫
    Classical.choice
      (e11AffineChartBoundaryIdealSheaf_toBoundary R (D.glue.indexEquiv j))

/-- The descended ideal therefore defines an actual global closed boundary
with the certified coordinate normal-crossings model on every chart. -/
theorem toBoundary
    {R : Type u} [CommRing R] (D : E11ToricBoundaryDescentData R) :
    IsE11CoordinateSNCBoundary
      D.glue.toE11ToricAtlasGlueData D.ideal.subschemeι :=
  D.toSNCIdealSheaf.toBoundary

end E11ToricBoundaryDescentData

end

end E11Paper1

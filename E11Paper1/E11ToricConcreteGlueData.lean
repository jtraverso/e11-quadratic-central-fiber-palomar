module

public import E11Paper1.E11ToricTripleOverlap
public import E11Paper1.E11ToricFaceOverlapGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-!
# Concrete E11 scheme glue data

This module packages the canonical 96 affine charts, their face-localized
pair overlaps, and the literal triple-pullback transitions.  We first use
`CategoryTheory.GlueData'`, whose diagonal overlaps are inserted
automatically, and then promote it to scheme glue data using the certified
open immersions.
-/

/-- The localization attached to the diagonal overlap is canonically the
original affine-chart ring: the complementary coordinate product is `1`. -/
def e11AffineChartSelfFaceRingEquiv
    (R : Type) [CommRing R] (i : E11AffineChartIndex) :
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i) ≃+*
      E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i i) := by
  let A := UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)
  have hunit : IsUnit (e11AffineChartFaceElement R i
      (e11AffineChartOverlapFace i i)) := by
    rw [e11AffineChartOverlapFace_self]
    simp [e11AffineChartFaceElement]
  exact (IsLocalization.atUnit A
    (E11AffineChartFaceLocalizationRing R i (e11AffineChartOverlapFace i i))
    (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i i))
    hunit).toRingEquiv

/-- The diagonal localization equivalence is the canonical localization map
on elements of the affine-chart ring. -/
theorem e11AffineChartSelfFaceRingEquiv_apply
    (R : Type) [CommRing R] (i : E11AffineChartIndex)
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    e11AffineChartSelfFaceRingEquiv R i x =
      algebraMap
        (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i))
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i i)) x := by
  simp [e11AffineChartSelfFaceRingEquiv, IsLocalization.atUnit,
    IsLocalization.atUnits]
  rfl

/-- Scheme isomorphism identifying a chart with its diagonal face open. -/
def e11AffineChartSelfFaceSchemeIso
    (R : Type) [CommRing R] (i : E11AffineChartIndex) :
    e11AffineChart R i ≅
      E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i i) :=
  specIsoOfRingEquiv (e11AffineChartSelfFaceRingEquiv R i)

/-- The diagonal face identification followed by its open immersion is the
identity of the ambient affine chart. -/
theorem e11AffineChartSelfFaceSchemeIso_hom_faceOpenι
    (R : Type) [CommRing R] (i : E11AffineChartIndex) :
    (e11AffineChartSelfFaceSchemeIso R i).hom ≫
        e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i i) =
      𝟙 (e11AffineChart R i) := by
  unfold e11AffineChartSelfFaceSchemeIso specIsoOfRingEquiv
    e11AffineChartFaceOpenι localizationAwaySpecι
  change AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (e11AffineChartSelfFaceRingEquiv R i).symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (algebraMap
            (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
              (e11AffineChartMatrix_det_isUnit i))
            (E11AffineChartFaceLocalizationRing R i
              (e11AffineChartOverlapFace i i)))) =
      𝟙 (e11AffineChart R i)
  rw [← AlgebraicGeometry.Spec.map_comp]
  have hcomp :
      CommRingCat.ofHom
          (algebraMap
            (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
              (e11AffineChartMatrix_det_isUnit i))
            (E11AffineChartFaceLocalizationRing R i
              (e11AffineChartOverlapFace i i))) ≫
        CommRingCat.ofHom
          (e11AffineChartSelfFaceRingEquiv R i).symm.toRingHom =
      𝟙 (CommRingCat.of
        (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i))) := by
    apply ConcreteCategory.hom_ext
    intro x
    change (e11AffineChartSelfFaceRingEquiv R i).symm
        (algebraMap
          (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
            (e11AffineChartMatrix_det_isUnit i))
          (E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i i)) x) = x
    rw [← e11AffineChartSelfFaceRingEquiv_apply R i x]
    exact (e11AffineChartSelfFaceRingEquiv R i).symm_apply_apply x
  rw [hcomp]
  simp

/-- Off-diagonal glue data for the canonical E11 atlas. -/
def e11ToricCategoryGlueData'
    (R : Type) [CommRing R] : CategoryTheory.GlueData' Scheme where
  J := E11AffineChartIndex
  U i := e11AffineChart R i
  V i j _ :=
    E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i j)
  f i j _ :=
    e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j)
  f_mono i j _ := by
    letI := e11AffineChartFaceOpen_isOpenImmersion R i
      (e11AffineChartOverlapFace i j)
    infer_instance
  f_hasPullback i j k _ _ := by infer_instance
  t i j _ := (e11AffineChartOverlapSchemeIso R i j).hom
  t' i j k _ _ _ := e11AffineChartTriplePullbackTransition R i j k
  t_fac i j k _ _ _ :=
    e11AffineChartTriplePullbackTransition_fac R i j k
  t_inv i j _ := e11AffineChartOverlapSchemeIso_hom_comp_swap R i j
  cocycle i j k _ _ _ :=
    e11AffineChartTriplePullbackTransition_cocycle R i j k

/-- Genuine scheme glue data obtained from the off-diagonal E11 atlas. -/
def e11ToricSchemeGlueData
    (R : Type) [CommRing R] : Scheme.GlueData where
  toGlueData :=
    CategoryTheory.GlueData.ofGlueData' (e11ToricCategoryGlueData' R)
  f_open i j := by
    classical
    change IsOpenImmersion ((e11ToricCategoryGlueData' R).f' i j)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs with h
    · subst j
      infer_instance
    · haveI : IsOpenImmersion
          ((e11ToricCategoryGlueData' R).f i j h) := by
        dsimp only [e11ToricCategoryGlueData']
        exact e11AffineChartFaceOpen_isOpenImmersion R i
          (e11AffineChartOverlapFace i j)
      exact IsOpenImmersion.comp _ _

/-- The concrete scheme glue data, with its chart indexing and chart
identifications recorded in the E11 atlas interface. -/
def e11ToricAtlasGlueData
    (R : Type) [CommRing R] : E11ToricAtlasGlueData R where
  data := e11ToricSchemeGlueData R
  indexEquiv := Equiv.refl E11AffineChartIndex
  chartIso := fun _ => Iso.refl _

/-- Identification of every overlap object in the concrete glue data with
its prescribed coordinate-face localization. -/
def e11ToricOverlapIso
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11ToricSchemeGlueData R).V (i, j) ≅
      E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i j) := by
  classical
  dsimp only [e11ToricSchemeGlueData,
    CategoryTheory.GlueData.ofGlueData', e11ToricCategoryGlueData']
  by_cases h : i = j
  · subst j
    exact eqToIso (dif_pos rfl) ≪≫ e11AffineChartSelfFaceSchemeIso R i
  · exact eqToIso (dif_neg h)

/-- Face transition used by the concrete interface: identity on the
diagonal and the canonical toric transition off the diagonal. -/
def e11ToricFaceTransition
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i j) ≅
      E11AffineChartFaceOpen R j (e11AffineChartOverlapFace j i) := by
  classical
  by_cases h : i = j
  · subst j
    exact Iso.refl _
  · exact e11AffineChartOverlapSchemeIso R i j

/-- The concrete overlap identification respects the open immersion into
the corresponding chart. -/
theorem e11ToricOverlapIso_hom_faceOpenι
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11ToricOverlapIso R i j).hom ≫
        e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j) =
      (e11ToricSchemeGlueData R).f i j := by
  classical
  by_cases h : i = j
  · subst j
    simp [e11ToricOverlapIso, e11ToricSchemeGlueData,
      CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      e11ToricCategoryGlueData', Category.assoc,
      e11AffineChartSelfFaceSchemeIso_hom_faceOpenι]
  · simp [e11ToricOverlapIso, e11ToricSchemeGlueData,
      CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      e11ToricCategoryGlueData', h]

/-- The chosen face transition agrees with the transition already contained
in the concrete scheme glue data. -/
theorem e11ToricFaceTransition_compatible
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11ToricSchemeGlueData R).t i j ≫
        (e11ToricOverlapIso R j i).hom =
      (e11ToricOverlapIso R i j).hom ≫
        (e11ToricFaceTransition R i j).hom := by
  classical
  by_cases h : i = j
  · subst j
    simp [e11ToricSchemeGlueData, CategoryTheory.GlueData.ofGlueData',
      e11ToricFaceTransition]
    split
    · exact Category.id_comp _
    · contradiction
  · simp [e11ToricSchemeGlueData, CategoryTheory.GlueData.ofGlueData',
      e11ToricCategoryGlueData', e11ToricOverlapIso,
      e11ToricFaceTransition, h, Ne.symm h]

/-- Every chosen face transition is a morphism over the coefficient base. -/
theorem e11ToricFaceTransition_over_base
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11ToricFaceTransition R i j).hom ≫
        e11AffineChartFaceStructureMap R j
          (e11AffineChartOverlapFace j i) =
      e11AffineChartFaceStructureMap R i
        (e11AffineChartOverlapFace i j) := by
  classical
  by_cases h : i = j
  · subst j
    simp [e11ToricFaceTransition]
  · simpa [e11ToricFaceTransition, h] using
      e11AffineChartOverlapSchemeIso_hom_structureMap R i j

/-- Fully concrete face-localized glue data for the canonical 96-chart E11
atlas. -/
def e11ToricFaceOverlapGlueData
    (R : Type) [CommRing R] : E11ToricFaceOverlapGlueData R where
  toE11ToricAtlasGlueData := e11ToricAtlasGlueData R
  overlapFace i j := e11AffineChartOverlapFace i j
  overlapFace_eq _ _ := rfl
  overlapIso i j := e11ToricOverlapIso R i j
  overlapIso_hom_faceOpenι i j := by
    exact (e11ToricOverlapIso_hom_faceOpenι R i j).trans (Category.comp_id _).symm
  faceTransition i j := e11ToricFaceTransition R i j
  transition_compatible i j := by
    simpa [e11ToricAtlasGlueData] using!
      e11ToricFaceTransition_compatible R i j
  transition_over_base i j := by
    simpa [e11ToricAtlasGlueData] using!
      e11ToricFaceTransition_over_base R i j

end

end E11Paper1

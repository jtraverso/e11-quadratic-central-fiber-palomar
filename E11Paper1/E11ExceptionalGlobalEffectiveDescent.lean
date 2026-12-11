module

public import E11Paper1.E11ExceptionalBaseChangeCharts

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

theorem e11UnitExceptionalBaseChangeMap_glueCondition (i j : Fin 16) :
    pullback.fst (e11UnitTwistedExceptionalChartInclusion u K φ i)
        (e11UnitTwistedExceptionalChartInclusion u K φ j) ≫
        e11UnitExceptionalChartBaseChangeMap K u φ i =
      pullback.snd _ _ ≫ e11UnitExceptionalChartBaseChangeMap K u φ j := by
  apply (cancel_epi (e11UnitTwistedExceptionalOverlap_isPullback K u φ i j).isoPullback.hom).mp
  simpa only [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc] using
    e11UnitExceptionalChartBaseChangeMap_compatible K u φ i j

def e11UnitExceptionalGlobalBaseChangeMap :
    e11UnitTwistedExceptionalModel K φ u ⟶ e11UnitDescendedExceptionalBaseChange K u φ :=
  (e11UnitTwistedExceptionalOpenCover K u φ).glueMorphisms
    (e11UnitExceptionalChartBaseChangeMap K u φ)
    (e11UnitExceptionalBaseChangeMap_glueCondition K u φ)

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalBaseChangeMap_chart (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitExceptionalGlobalBaseChangeMap K u φ =
      e11UnitExceptionalChartBaseChangeMap K u φ i :=
  Scheme.Cover.ι_glueMorphisms (e11UnitTwistedExceptionalOpenCover K u φ)
    (e11UnitExceptionalChartBaseChangeMap K u φ)
    (e11UnitExceptionalBaseChangeMap_glueCondition K u φ) i

theorem e11UnitExceptionalBaseChangeInverse_glueCondition (i j : Fin 16) :
    pullback.fst (e11UnitExceptionalChartBaseChangeMap K u φ i)
        (e11UnitExceptionalChartBaseChangeMap K u φ j) ≫
        e11UnitTwistedExceptionalChartInclusion u K φ i =
      pullback.snd _ _ ≫ e11UnitTwistedExceptionalChartInclusion u K φ j := by
  apply (cancel_epi (e11UnitExceptionalBaseChangeOverlap_isPullback K u φ i j).isoPullback.hom).mp
  simp only [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  exact (e11UnitTwistedExceptionalOverlapOtherChart_global K u φ i j).symm

def e11UnitExceptionalGlobalBaseChangeInverse :
    e11UnitDescendedExceptionalBaseChange K u φ ⟶ e11UnitTwistedExceptionalModel K φ u :=
  (e11UnitDescendedExceptionalBaseChangeOpenCover K u φ).glueMorphisms
    (e11UnitTwistedExceptionalChartInclusion u K φ)
    (e11UnitExceptionalBaseChangeInverse_glueCondition K u φ)

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalBaseChangeInverse_chart (i : Fin 16) :
    e11UnitExceptionalChartBaseChangeMap K u φ i ≫
        e11UnitExceptionalGlobalBaseChangeInverse K u φ =
      e11UnitTwistedExceptionalChartInclusion u K φ i :=
  Scheme.Cover.ι_glueMorphisms (e11UnitDescendedExceptionalBaseChangeOpenCover K u φ)
    (e11UnitTwistedExceptionalChartInclusion u K φ)
    (e11UnitExceptionalBaseChangeInverse_glueCondition K u φ) i

theorem e11UnitExceptionalGlobalBaseChangeMap_inverse :
    e11UnitExceptionalGlobalBaseChangeMap K u φ ≫
      e11UnitExceptionalGlobalBaseChangeInverse K u φ = 𝟙 _ := by
  apply (e11UnitTwistedExceptionalOpenCover K u φ).hom_ext
  intro i
  change Fin 16 at i
  change e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    (e11UnitExceptionalGlobalBaseChangeMap K u φ ≫
      e11UnitExceptionalGlobalBaseChangeInverse K u φ) =
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫ 𝟙 _
  erw [← Category.assoc, e11UnitExceptionalGlobalBaseChangeMap_chart K u φ i,
    e11UnitExceptionalGlobalBaseChangeInverse_chart K u φ i, Category.comp_id]

theorem e11UnitExceptionalGlobalBaseChangeInverse_map :
    e11UnitExceptionalGlobalBaseChangeInverse K u φ ≫
      e11UnitExceptionalGlobalBaseChangeMap K u φ = 𝟙 _ := by
  apply (e11UnitDescendedExceptionalBaseChangeOpenCover K u φ).hom_ext
  intro i
  change Fin 16 at i
  change e11UnitExceptionalChartBaseChangeMap K u φ i ≫
    (e11UnitExceptionalGlobalBaseChangeInverse K u φ ≫
      e11UnitExceptionalGlobalBaseChangeMap K u φ) =
    e11UnitExceptionalChartBaseChangeMap K u φ i ≫ 𝟙 _
  erw [← Category.assoc, e11UnitExceptionalGlobalBaseChangeInverse_chart K u φ i,
    e11UnitExceptionalGlobalBaseChangeMap_chart K u φ i, Category.comp_id]

/-- Global effective descent of the actual constructed covered model. -/
def e11UnitExceptionalGlobalBaseChangeIso :
    e11UnitTwistedExceptionalModel K φ u ≅ e11UnitDescendedExceptionalBaseChange K u φ where
  hom := e11UnitExceptionalGlobalBaseChangeMap K u φ
  inv := e11UnitExceptionalGlobalBaseChangeInverse K u φ
  hom_inv_id := e11UnitExceptionalGlobalBaseChangeMap_inverse K u φ
  inv_hom_id := e11UnitExceptionalGlobalBaseChangeInverse_map K u φ

def e11UnitExceptionalGlobalDescentMap :
    e11UnitTwistedExceptionalModel K φ u ⟶ e11UnitDescendedExceptionalModel K u φ :=
  e11UnitExceptionalGlobalBaseChangeMap K u φ ≫ pullback.fst _ _

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalDescentMap_chart (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitExceptionalGlobalDescentMap K u φ =
      e11UnitExceptionalChartDescentMap u K φ i ≫
        (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i := by
  unfold e11UnitExceptionalGlobalDescentMap
  erw [← Category.assoc, e11UnitExceptionalGlobalBaseChangeMap_chart K u φ i,
    e11UnitExceptionalChartBaseChangeMap_fst K u φ i]

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalBaseChangeMap_over_cover :
    e11UnitExceptionalGlobalBaseChangeMap K u φ ≫ pullback.snd _ _ =
      e11UnitTwistedExceptionalCoverProjection u K φ := by
  apply (e11UnitTwistedExceptionalOpenCover K u φ).hom_ext
  intro i
  change Fin 16 at i
  change e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    (e11UnitExceptionalGlobalBaseChangeMap K u φ ≫ pullback.snd _ _) =
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫
      e11UnitTwistedExceptionalCoverProjection u K φ
  erw [← Category.assoc, e11UnitExceptionalGlobalBaseChangeMap_chart K u φ i,
    e11UnitExceptionalChartBaseChangeMap_snd K u φ i,
    e11UnitTwistedExceptionalChartInclusion_over_cover u K φ i]

theorem e11UnitExceptionalGlobalDescent_isPullback :
    IsPullback (e11UnitExceptionalGlobalDescentMap K u φ)
      (e11UnitTwistedExceptionalCoverProjection u K φ)
      (e11UnitDescendedExceptionalBaseMap K u φ) (quadraticUnitCoverMap u) := by
  apply (IsPullback.of_hasPullback (e11UnitDescendedExceptionalBaseMap K u φ)
    (quadraticUnitCoverMap u)).of_iso'
    (e11UnitExceptionalGlobalBaseChangeIso K u φ) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · exact (Category.comp_id (e11UnitExceptionalGlobalDescentMap K u φ)).symm
  · exact (e11UnitExceptionalGlobalBaseChangeMap_over_cover K u φ).trans
      (Category.comp_id _).symm
  · simp
  · simp

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalDescentMap_over_family :
    e11UnitExceptionalGlobalDescentMap K u φ ≫ e11UnitDescendedExceptionalFamilyMap K u φ =
      e11UnitTwistedExceptionalMap K φ u := by
  apply (e11UnitTwistedExceptionalOpenCover K u φ).hom_ext
  intro i
  change Fin 16 at i
  change e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    (e11UnitExceptionalGlobalDescentMap K u φ ≫ e11UnitDescendedExceptionalFamilyMap K u φ) =
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫ e11UnitTwistedExceptionalMap K φ u
  erw [← Category.assoc, e11UnitExceptionalGlobalDescentMap_chart K u φ i, Category.assoc,
    e11UnitDescendedExceptionalFamilyMap_chart K u φ i,
    e11UnitDescendedExceptionalChartFamilyMap_factor u K φ i]

end
end E11Paper1

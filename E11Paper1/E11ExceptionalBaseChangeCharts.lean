module

public import E11Paper1.E11DescendedExceptionalGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- An open cover by the actual specialized charts, retaining their inclusions. -/
def e11UnitTwistedExceptionalOpenCover :
    (e11UnitTwistedExceptionalModel K φ u).OpenCover :=
  Scheme.Cover.copy ((e11ExceptionalSchemeGlueData K).openCover.pullback₂
    (e11UnitTwistedExceptionalProjection K φ u)) (Fin 16)
    (e11UnitTwistedExceptionalChart u K φ)
    (e11UnitTwistedExceptionalChartInclusion u K φ) (Equiv.refl _)
    (fun i => (e11UnitTwistedExceptionalChartInclusion_isPullback u K φ i).flip.isoPullback)
    (fun i => (e11UnitTwistedExceptionalChartInclusion_isPullback u K φ i).flip.isoPullback_hom_snd.symm)

variable [Invertible (2 : B)]

/-- The actual change of coefficient base of the constructed descended model. -/
def e11UnitDescendedExceptionalBaseChange : Scheme :=
  pullback (e11UnitDescendedExceptionalBaseMap K u φ) (quadraticUnitCoverMap u)

def e11UnitExceptionalChartBaseChangeMap (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶
      e11UnitDescendedExceptionalBaseChange K u φ :=
  pullback.lift
    (e11UnitExceptionalChartDescentMap u K φ i ≫
      (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (by
      erw [Category.assoc, e11UnitDescendedExceptionalBaseMap_chart K u φ i]
      exact (e11UnitExceptionalChartDescent_isPullback u K φ i).w)

@[reassoc (attr := simp)]
theorem e11UnitExceptionalChartBaseChangeMap_fst (i : Fin 16) :
    e11UnitExceptionalChartBaseChangeMap K u φ i ≫ pullback.fst _ _ =
      e11UnitExceptionalChartDescentMap u K φ i ≫
        (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitExceptionalChartBaseChangeMap_snd (i : Fin 16) :
    e11UnitExceptionalChartBaseChangeMap K u φ i ≫ pullback.snd _ _ =
      e11UnitTwistedExceptionalChartCoverProjection u K φ i :=
  pullback.lift_snd _ _ _

theorem e11UnitExceptionalChartBaseChangeMap_isPullback (i : Fin 16) :
    IsPullback (e11UnitExceptionalChartBaseChangeMap K u φ i)
      (e11UnitExceptionalChartDescentMap u K φ i)
      (pullback.fst (e11UnitDescendedExceptionalBaseMap K u φ) (quadraticUnitCoverMap u))
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) := by
  have whole : IsPullback
      (e11UnitExceptionalChartBaseChangeMap K u φ i ≫ pullback.snd _ _)
      (e11UnitExceptionalChartDescentMap u K φ i) (quadraticUnitCoverMap u)
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
        e11UnitDescendedExceptionalBaseMap K u φ) := by
    erw [e11UnitExceptionalChartBaseChangeMap_snd K u φ i,
      e11UnitDescendedExceptionalBaseMap_chart K u φ i]
    exact (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
  exact whole.of_right (e11UnitExceptionalChartBaseChangeMap_fst K u φ i)
    (IsPullback.of_hasPullback (e11UnitDescendedExceptionalBaseMap K u φ)
      (quadraticUnitCoverMap u)).flip

instance e11UnitExceptionalChartBaseChangeMap_isOpenImmersion (i : Fin 16) :
    IsOpenImmersion (e11UnitExceptionalChartBaseChangeMap K u φ i) :=
  MorphismProperty.of_isPullback
    (e11UnitExceptionalChartBaseChangeMap_isPullback K u φ i).flip
    ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι_isOpenImmersion i)

/-- The base-changed descended atlas is covered by the original specialized charts. -/
def e11UnitDescendedExceptionalBaseChangeOpenCover :
    (e11UnitDescendedExceptionalBaseChange K u φ).OpenCover :=
  Scheme.Cover.copy ((e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover.pullback₂
    (pullback.fst (e11UnitDescendedExceptionalBaseMap K u φ) (quadraticUnitCoverMap u)))
    (Fin 16) (e11UnitTwistedExceptionalChart u K φ)
    (e11UnitExceptionalChartBaseChangeMap K u φ) (Equiv.refl _)
    (fun i => (e11UnitExceptionalChartBaseChangeMap_isPullback K u φ i).flip.isoPullback)
    (fun i => (e11UnitExceptionalChartBaseChangeMap_isPullback K u φ i).flip.isoPullback_hom_snd.symm)

theorem e11UnitExceptionalChartBaseChangeMap_compatible (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitExceptionalChartBaseChangeMap K u φ i =
      e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫
        e11UnitExceptionalChartBaseChangeMap K u φ j := by
  apply pullback.hom_ext
  · erw [Category.assoc, e11UnitExceptionalChartBaseChangeMap_fst K u φ i,
      Category.assoc (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j),
      e11UnitExceptionalChartBaseChangeMap_fst K u φ j]
    let D := e11UnitDescendedExceptionalSchemeGlueData K u φ
    let p := e11UnitExceptionalOverlapDescentMap K u φ i j
    let f := e11UnitDescendedExceptionalOverlapInclusion K u φ i j
    let g := e11UnitDescendedExceptionalOverlapOtherChart K u φ i j
    have hglue : f ≫ D.ι i = g ≫ D.ι j := by
      change D.f i j ≫ D.ι i = (D.t i j ≫ D.f j i) ≫ D.ι j
      exact (D.glue_condition i j).symm.trans (Category.assoc _ _ _).symm
    exact (Category.assoc (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitExceptionalChartDescentMap u K φ i) (D.ι i)).symm.trans <|
      (congrArg (fun a => a ≫ D.ι i)
        (e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i j)).symm.trans <|
      (Category.assoc p f (D.ι i)).trans <|
      (congrArg (fun a => p ≫ a) hglue).trans <|
      (Category.assoc p g (D.ι j)).symm.trans <|
      (congrArg (fun a => a ≫ D.ι j)
        (e11UnitDescendedExceptionalOverlapOtherChart_factor K u φ i j)).trans <|
      Category.assoc (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j)
        (e11UnitExceptionalChartDescentMap u K φ j) (D.ι j)
  · erw [Category.assoc, e11UnitExceptionalChartBaseChangeMap_snd K u φ i,
      Category.assoc (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j),
      e11UnitExceptionalChartBaseChangeMap_snd K u φ j]
    change e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j = _
    erw [← e11UnitTwistedExceptionalOverlapSwap_inclusion_assoc K u φ i j]
    exact (e11UnitTwistedExceptionalOverlapSwap_over_cover K u φ i j).symm

/-- These are also the literal pair intersections in the base-changed descended model. -/
theorem e11UnitExceptionalBaseChangeOverlap_isPullback (i j : Fin 16) :
    IsPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j)
      (e11UnitExceptionalChartBaseChangeMap K u φ i)
      (e11UnitExceptionalChartBaseChangeMap K u φ j) := by
  have descended : IsPullback (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
      (e11UnitDescendedExceptionalOverlapOtherChart K u φ i j)
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι j) :=
    IsPullback.of_isLimit
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).vPullbackConeIsLimit i j)
  have whole := (e11UnitDescendedExceptionalOverlapInclusion_isPullback K u φ i j).paste_vert descended
  have whole' : IsPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫
        e11UnitExceptionalChartDescentMap u K φ j)
      (e11UnitExceptionalChartBaseChangeMap K u φ i ≫ pullback.fst _ _)
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι j) := by
    simpa only [e11UnitDescendedExceptionalOverlapOtherChart_factor,
      e11UnitExceptionalChartBaseChangeMap_fst] using! whole
  exact whole'.of_bot (e11UnitExceptionalChartBaseChangeMap_compatible K u φ i j)
    (e11UnitExceptionalChartBaseChangeMap_isPullback K u φ j)

end
end E11Paper1

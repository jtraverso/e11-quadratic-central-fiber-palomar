module

public import E11Paper1.E11DescendedExceptionalCentralFiber

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

def e11UnitDescendedExceptionalChartParameterMap (i : Fin 16) :
    e11UnitDescendedExceptionalChart u K φ i ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  e11UnitDescendedExceptionalChartFamilyMap u K φ i ≫ Spec.map (CommRingCat.ofHom
    (quadraticGroundParameterHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
      ((u : B) * φ (e11BaseQuarticMonomial K))))

def e11UnitCoveredExceptionalChartParameterMap (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  e11UnitTwistedExceptionalChartInclusion u K φ i ≫ e11UnitCoveredExceptionalParameterMap K u φ

omit [Invertible (2 : B)] in
@[reassoc (attr := simp)]
theorem e11UnitExceptionalChartDescentMap_over_parameter (i : Fin 16) :
    e11UnitExceptionalChartDescentMap u K φ i ≫
        e11UnitDescendedExceptionalChartParameterMap K u φ i =
      e11UnitCoveredExceptionalChartParameterMap K u φ i := by
  unfold e11UnitDescendedExceptionalChartParameterMap e11UnitCoveredExceptionalChartParameterMap
    e11UnitCoveredExceptionalParameterMap
  rw [← Category.assoc, e11UnitDescendedExceptionalChartFamilyMap_factor, Category.assoc]

/-- Restriction of the actual descended central fibre to an actual fixed
chart. This is not yet its identification with a toric coordinate boundary. -/
def e11UnitDescendedExceptionalCentralFiberChartIso (i : Fin 16) :
    pullback ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
      (e11UnitDescendedExceptionalCentralFiberι K u φ) ≅
    pullback (e11UnitDescendedExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K) :=
  pullbackRightPullbackFstIso (e11UnitDescendedExceptionalParameterMap K u φ)
    (polynomialZeroLocusι K) ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) ≪≫
    pullback.congrHom (e11UnitDescendedExceptionalParameterMap_chart K u φ i) rfl

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalCentralFiberChartIso_hom_fst (i : Fin 16) :
    (e11UnitDescendedExceptionalCentralFiberChartIso K u φ i).hom ≫ pullback.fst _ _ =
      pullback.fst ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
        (e11UnitDescendedExceptionalCentralFiberι K u φ) := by
  unfold e11UnitDescendedExceptionalCentralFiberChartIso
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.map,
    pullback.lift_fst, Category.comp_id]
  exact pullbackRightPullbackFstIso_hom_fst _ _ _

/-- The central fibre has the literal open cover induced by its sixteen
descended charts. No fibre component or SNC assertion is assumed. -/
def e11UnitDescendedExceptionalCentralFiberOpenCover :
    Scheme.OpenCover (e11UnitDescendedExceptionalCentralFiber K u φ) :=
  (e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover.pullback₂
    (e11UnitDescendedExceptionalCentralFiberι K u φ)

def e11UnitExceptionalChartCentralFiberDescentMap (i : Fin 16) :
    pullback (e11UnitCoveredExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K) ⟶
      pullback (e11UnitDescendedExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K) :=
  pullback.map _ _ _ _ (e11UnitExceptionalChartDescentMap u K φ i) (𝟙 _) (𝟙 _)
    (by simp) (by simp)

omit [Invertible (2 : B)] in
@[reassoc (attr := simp)]
theorem e11UnitExceptionalChartCentralFiberDescentMap_fst (i : Fin 16) :
    e11UnitExceptionalChartCentralFiberDescentMap K u φ i ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ e11UnitExceptionalChartDescentMap u K φ i := by
  simp [e11UnitExceptionalChartCentralFiberDescentMap, pullback.map]

omit [Invertible (2 : B)] in
@[reassoc (attr := simp)]
theorem e11UnitExceptionalChartCentralFiberDescentMap_snd (i : Fin 16) :
    e11UnitExceptionalChartCentralFiberDescentMap K u φ i ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
  simp [e11UnitExceptionalChartCentralFiberDescentMap, pullback.map]

omit [Invertible (2 : B)] in
theorem e11UnitExceptionalChartCentralFiberDescent_isPullback (i : Fin 16) :
    IsPullback (e11UnitExceptionalChartCentralFiberDescentMap K u φ i)
      (pullback.fst (e11UnitCoveredExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K))
      (pullback.fst (e11UnitDescendedExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K))
      (e11UnitExceptionalChartDescentMap u K φ i) := by
  have hz : IsPullback (polynomialZeroLocusι K) (𝟙 _) (𝟙 _) (polynomialZeroLocusι K) :=
    (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  exact pullbackMap_isPullback_fst _ _ _ _ _ _ _ (by simp) (by simp) hz

theorem e11UnitExceptionalChartCentralFiberDescentMap_fpqc (i : Fin 16) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (e11UnitExceptionalChartCentralFiberDescentMap K u φ i) := by
  have h := (e11UnitExceptionalChartCentralFiberDescent_isPullback K u φ i).flip
  have hc := (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
  have hu := quadraticUnitCoverMap_fpqc u
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h
      (MorphismProperty.of_isPullback (P := @Surjective) hc hu.1.1),
    MorphismProperty.of_isPullback (P := @Flat) h
      (MorphismProperty.of_isPullback (P := @Flat) hc hu.1.2)⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h
      (MorphismProperty.of_isPullback (P := @QuasiCompact) hc hu.2)⟩

theorem e11UnitExceptionalChartCentralFiberDescentMap_etale (i : Fin 16) :
    Etale (e11UnitExceptionalChartCentralFiberDescentMap K u φ i) :=
  MorphismProperty.of_isPullback (e11UnitExceptionalChartCentralFiberDescent_isPullback K u φ i).flip
    (MorphismProperty.of_isPullback (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
      (quadraticUnitCoverMap_etale u))

end
end E11Paper1

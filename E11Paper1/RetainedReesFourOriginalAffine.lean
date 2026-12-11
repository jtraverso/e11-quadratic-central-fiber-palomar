module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesSectorFourModel

@[expose] public section

/-! Actual original-pencil maps on the retained whole affine charts. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesOriginal

theorem rawHom {R : Type} [CommRing R] [Algebra ℂ R] (c : Fin 15)
    (side : BZeroIncidenceSide) (φ : OriginalSectorGlued.ChartRing 3 c ≃ₐ[ℂ] R)
    (ψ : BZeroIncidenceChartRing side →+* R)
    (hc : ∀ a : ℂ, ψ (algebraMap ℂ _ a) = algebraMap ℂ R a)
    (hx : ∀ k : Fin 4, φ (OriginalSectorGlued.originalX 3 c k) =
      ψ (bZeroIncidenceChartCoordinates side k))
    (ht : (φ (OriginalSectorGlued.root 3 c)) ^ 2 = ψ (bZeroIncidenceChartParameter side)) :
    φ.toRingHom.comp (OriginalSectorGlued.rawChartHom 3 c) =
      ψ.comp (bZeroIncidenceChartPencilHom side) := by
  apply opIncSmoothChart_hom_ext 3
  · intro a
    simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom,
      opIncPencilHom_coefficient, bZeroIncidenceChartPencilHom_coefficient, eval₂_C]
    exact (φ.commutes a).trans (hc a).symm
  · intro k
    simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom,
      opIncPencilHom_coefficient, bZeroIncidenceChartPencilHom_coefficient, eval₂_X]
    exact hx k
  · simp only [RingHom.comp_apply, OriginalSectorGlued.rawChartHom,
      opIncPencilHom_parameter, bZeroIncidenceChartPencilHom_parameter, map_pow]
    exact ht

theorem chart_global {R : Type} [CommRing R] [Algebra ℂ R] (c : Fin 15)
    (side : BZeroIncidenceSide) (φ : OriginalSectorGlued.ChartRing 3 c ≃ₐ[ℂ] R)
    (ψ : BZeroIncidenceChartRing side →+* R)
    (he : φ.toRingHom.comp (OriginalSectorGlued.rawChartHom 3 c) =
      ψ.comp (bZeroIncidenceChartPencilHom side)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ OriginalSectorGlued.chart 3 c ≫
      OriginalSectorGlued.toOriginal 3 ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ =
    Spec.map (CommRingCat.ofHom ψ) ≫ bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedToGlobal := by
  rw [OriginalSectorGlued.toOriginal, Category.assoc,
    OriginalSectorGlued.chart_toRawOriginal_assoc]
  erw [bZeroIncidenceGluedToGlobal_chart]
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom 3 c)) ≫
      Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv 3).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom ((bZeroIncidenceChartPencilHom side).comp
        (originalPencilSmoothChartEquiv 3).toRingHom)) ≫ _
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← RingHom.comp_assoc, he, RingHom.comp_assoc]

attribute [local instance] RetainedReesSparse.legacyCommRing RetainedReesSparse.legacySelfAction

theorem coordinates_chartX (side : BZeroIncidenceSide) (k : Fin 4) :
    bZeroIncidenceChartCoordinates side k = (chartX k.castSucc.castSucc : BZeroIncidenceChartRing side) := by
  fin_cases k <;> rfl

theorem sparse_raw (c : Fin 8) :
    (RetainedReesSparse.chartIso c).toRingHom.comp
        (OriginalSectorGlued.rawChartHom 3 (OriginalSectorSparseLattice.index c)) =
      (bZeroSpOriginalHom (OriginalSectorSparseLattice.chart c)).comp
        (bZeroIncidenceChartPencilHom .sparse) := by
  apply rawHom _ .sparse (RetainedReesSparse.chartIso c)
  · intro a
    change bZeroSpFromQuad _ (AdjoinRoot.of _ (algebraMap ℂ _ a)) = _
    exact (bZeroSpFromQuad _).commutes a
  · intro k
    rw [coordinates_chartX]
    refine (RetainedReesSparse.chartIso_original c k).trans ?_
    change Ideal.Quotient.mk _ _ = bZeroSpOriginalHom _ (chartX k.castSucc.castSucc)
    rw [bZeroSpOriginalHom_coords, if_neg (by fin_cases k <;> decide)]
  · refine (congrArg (fun x => x ^ 2) (RetainedReesSparse.chartIso_root c)).trans ?_
    change (Ideal.Quotient.mk _ _) ^ 2 = bZeroSpOriginalHom _ (chartX 4)
    rw [bZeroSpOriginalHom_coords, if_pos rfl, map_pow]

theorem p_raw (c : BZeroSSChart) :
    (RetainedReesP.chartIso c).toRingHom.comp (OriginalSectorGlued.rawChartHom 3 (RetainedReesP.index c)) =
      (bZeroSSOriginalHom c).comp (bZeroIncidenceChartPencilHom .x0) := by
  apply rawHom _ .x0 (RetainedReesP.chartIso c)
  · intro a
    change bZeroSSFromQuad c (AdjoinRoot.of _ (bZeroHomP (algebraMap ℂ _ a))) = _
    rw [bZeroHomP.commutes]
    exact (bZeroSSFromQuad c).commutes a
  · intro k
    rw [coordinates_chartX]
    refine (RetainedReesP.chartIso_original c k).trans ?_
    change Ideal.Quotient.mk _ _ = bZeroSSOriginalHom c (chartX k.castSucc.castSucc)
    rw [congrFun (bZeroSSOriginalHom_coords c) k.castSucc.castSucc]
    fin_cases k <;> simp [RetainedReesP.originalPolys, map_mul]
  · refine (congrArg (fun x => x ^ 2) (RetainedReesP.chartIso_root c)).trans ?_
    change RetainedReesP.fibre c ^ 2 = bZeroSSOriginalHom c (chartX 4)
    rw [congrFun (bZeroSSOriginalHom_coords c) 4]
    rfl

theorem r_raw (c : BZeroResSide) :
    (RetainedReesR.chartIso c).toRingHom.comp (OriginalSectorGlued.rawChartHom 3 (RetainedReesR.index c)) =
      (bZeroResOriginalHom c).comp (bZeroIncidenceChartPencilHom .x0) := by
  apply rawHom _ .x0 (RetainedReesR.chartIso c)
  · intro a
    change bZeroResFromQuad c (AdjoinRoot.of _ (bZeroHomR (algebraMap ℂ _ a))) = _
    rw [bZeroHomR.commutes]
    exact (bZeroResFromQuad c).commutes a
  · intro k
    rw [coordinates_chartX]
    refine (RetainedReesR.chartIso_original c k).trans ?_
    change Ideal.Quotient.mk _ _ = bZeroResOriginalHom c (chartX k.castSucc.castSucc)
    cases c
    · rw [congrFun bZeroResOriginalHom_coords.1 k.castSucc.castSucc]
      fin_cases k
      · rfl
      · rfl
      · change Ideal.Quotient.mk (bZeroResIdeal .w) (X 4 * X 2) = _
        rw [map_mul]
        rfl
      · change Ideal.Quotient.mk (bZeroResIdeal .w) (-(X 2 * X 3 ^ 2)) = _
        rw [map_neg, map_mul, map_pow]
        rfl
    · rw [congrFun bZeroResOriginalHom_coords.2 k.castSucc.castSucc]
      fin_cases k
      · rfl
      · rfl
      · change Ideal.Quotient.mk (bZeroResIdeal .s) (X 4 * -(X 3 ^ 2 * X 2)) = _
        rw [map_mul, map_neg, map_mul, map_pow]
        rfl
      · rfl
  · refine (congrArg (fun x => x ^ 2) (RetainedReesR.chartIso_root c)).trans ?_
    change RetainedReesR.fibre c ^ 2 = bZeroResOriginalHom c (chartX 4)
    cases c
    · rw [congrFun bZeroResOriginalHom_coords.1 4]
      change Ideal.Quotient.mk (bZeroResIdeal .w) (X 2 * X 3) ^ 2 = _
      rw [map_mul]
      rfl
    · rw [congrFun bZeroResOriginalHom_coords.2 4]
      change Ideal.Quotient.mk (bZeroResIdeal .s) (-(X 3 * X 2)) ^ 2 = _
      rw [map_neg, map_mul]
      rfl

def qOriginalAlg : BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroChart1QuadChartRing .thirdX2 :=
  (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing (bZeroChart1ChartRels .thirdX2)) (BZeroChart1QuadChartRing .thirdX2)).comp bZeroHomQ

def qOriginalHom : BZeroIncidenceChartRing .x0 →+* BZeroChart1QuadChartRing .thirdX2 :=
  qOriginalAlg.toRingHom

theorem qOriginalHom_eq : qOriginalHom = (AdjoinRoot.of _).comp bZeroHomQ.toRingHom := rfl

theorem q_scalar (a : ℂ) : qOriginalHom (algebraMap ℂ _ a) = algebraMap ℂ _ a :=
  qOriginalAlg.commutes a

theorem q_original (k : Fin 4) : RetainedReesQ.actualChartIso (OriginalSectorGlued.originalX 3 12 k) =
    qOriginalHom (bZeroIncidenceChartCoordinates .x0 k) := by
  rw [coordinates_chartX, qOriginalHom_eq]
  refine (RetainedReesQ.actualChartIso_original k).trans ?_
  change AdjoinRoot.of _ _ = AdjoinRoot.of _ (bZeroHomQ (Ideal.Quotient.mk _ _))
  rw [bZeroHomQ_mk, congrFun bZeroSubstQ_X k.castSucc.castSucc]
  fin_cases k <;> rfl

theorem q_square : RetainedReesQ.actualChartIso (OriginalSectorGlued.root 3 12) ^ 2 =
    qOriginalHom (bZeroIncidenceChartParameter .x0) := by
  rw [qOriginalHom_eq]
  refine (congrArg (fun x => x ^ 2) RetainedReesQ.actualChartIso_root).trans ?_
  change (AdjoinRoot.root _) ^ 2 = AdjoinRoot.of _ (bZeroHomQ (Ideal.Quotient.mk _ (X 4)))
  rw [bZeroHomQ_mk, congrFun bZeroSubstQ_X 4]
  exact quadraticEquation_root_sq _

theorem q_raw : RetainedReesQ.actualChartIso.toRingHom.comp (OriginalSectorGlued.rawChartHom 3 12) =
      qOriginalHom.comp (bZeroIncidenceChartPencilHom .x0) :=
  rawHom 12 .x0 RetainedReesQ.actualChartIso qOriginalHom q_scalar q_original q_square

end RetainedReesOriginal
end
end E11Paper1.Chart4

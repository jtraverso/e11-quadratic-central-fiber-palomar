module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourOriginalAffine
public import E11Paper1.Chart4.BZeroSPQROriginalChartCoverage

@[expose] public section

/-! The whole sector-4 isomorphism commutes with the actual original-pencil map. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesOriginal
attribute [local instance] RetainedReesSparse.legacyCommRing RetainedReesSparse.legacySelfAction

@[reassoc]
theorem sparse_global : RetainedReesSparse.sparseToGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
    originalPencilGlobalFamilyChart (3 : Fin 10).succ = bZeroSpToGlobal := by
  apply bZeroSpGlueInput.glueData.openCover.hom_ext
  intro c
  obtain ⟨j, rfl⟩ := RetainedReesSparse.chart_surjective c
  change bZeroSpι (OriginalSectorSparseLattice.chart j) ≫
    (RetainedReesSparse.sparseToGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
      originalPencilGlobalFamilyChart (3 : Fin 10).succ) =
    bZeroSpι (OriginalSectorSparseLattice.chart j) ≫ bZeroSpToGlobal
  rw [RetainedReesSparse.sparseToGraph_chart_assoc, bZeroSpι_toGlobal]
  exact chart_global (OriginalSectorSparseLattice.index j) .sparse (RetainedReesSparse.chartIso j) (bZeroSpOriginalHom (OriginalSectorSparseLattice.chart j)) (sparse_raw j)

@[reassoc]
theorem p_global : RetainedReesP.toGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
    originalPencilGlobalFamilyChart (3 : Fin 10).succ = bZeroSSToGlobal := by
  apply bZeroSSResolved_hom_ext
  intro c
  rw [RetainedReesP.chart_toGraph_assoc, bZeroSSι_toGlobal]
  exact chart_global (RetainedReesP.index c) .x0 (RetainedReesP.chartIso c) (bZeroSSOriginalHom c) (p_raw c)

theorem r_chart_global (c : BZeroResSide) : bZeroResι c ≫ RetainedReesR.toGraph ≫
    OriginalSectorGlued.toOriginal 3 ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ =
      bZeroResι c ≫ bZeroResToGlobal := by
  rw [RetainedReesR.chart_toGraph_assoc, RetainedReesR.chartMap, Category.assoc, bZeroResι_toGlobal]
  exact chart_global (RetainedReesR.index c) .x0 (RetainedReesR.chartIso c) (bZeroResOriginalHom c) (r_raw c)

@[reassoc]
theorem r_global : RetainedReesR.toGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
    originalPencilGlobalFamilyChart (3 : Fin 10).succ = bZeroResToGlobal := by
  apply span_hom_ext bZeroResInclW bZeroResInclS
  · exact r_chart_global .w
  · exact r_chart_global .s

theorem q_chart_global : bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadToGlobal =
    Spec.map (CommRingCat.ofHom qOriginalHom) ≫ bZeroIncidenceGlueData.ι .x0 ≫
      bZeroIncidenceGluedToGlobal := by
  rw [bZeroChart1QuadToGlobal, ← Category.assoc, bZeroChart1QuadChartι_toModified]
  change (Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1ι .thirdX2) ≫
    bZeroChart1ToGlobal = _
  simp only [bZeroChart1ToGlobal, Category.assoc]
  rw [← Category.assoc (bZeroChart1ι .thirdX2) bZeroChart1ToIncidence bZeroIncidenceGluedToGlobal,
    bZeroChart1ι_thirdX2_toIncidence]
  let a := bZeroQuadChartToRaw .thirdX2
  let b := Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom)
  let c := bZeroIncidenceGlueData.ι .x0
  let d := bZeroIncidenceGluedToGlobal
  have hab : a ≫ b = Spec.map (CommRingCat.ofHom qOriginalHom) :=
    (spec_map_comp_ofHom bZeroHomQ.toRingHom (algebraMap (BZeroRawChartRing (bZeroChart1ChartRels .thirdX2)) (BZeroChart1QuadChartRing .thirdX2))).trans
      (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) qOriginalHom_eq.symm)
  exact (congrArg (fun f => a ≫ f) (Category.assoc b c d)).trans
    ((Category.assoc a b (c ≫ d)).symm.trans (congrArg (fun f => f ≫ c ≫ d) hab))

@[reassoc]
theorem q_global : RetainedReesQ.toGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
    originalPencilGlobalFamilyChart (3 : Fin 10).succ =
      bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadToGlobal := by
  rw [RetainedReesQ.toGraph, Category.assoc, q_chart_global]
  exact chart_global 12 .x0 RetainedReesQ.actualChartIso qOriginalHom q_raw

end RetainedReesOriginal

namespace RetainedReesSectorFour

@[reassoc]
theorem reesToGraph_global : reesToGraph ≫ OriginalSectorGlued.toOriginal 3 ≫
    originalPencilGlobalFamilyChart (3 : Fin 10).succ = SPQRRees.toGlobal := by
  apply rees_hom_ext
  · rw [rees_S_assoc, RetainedReesSparse.sparseReesToGraph, Category.assoc,
      RetainedReesOriginal.sparse_global, bZeroSpPhiS_inv_toGlobal]
    have hS : SPQRRees.inclS ≫ SPQRRees.toGlobal = bZeroSpReesToGlobal := by
      rw [SPQRRees.toGlobal, ← Category.assoc, SPQRRees.inclS_toQuad]
      rfl
    exact hS.symm
  · have hP : SPQRRees.inclP ≫ SPQRRees.toGlobal = pirModToGlobal := by
      rw [SPQRRees.toGlobal, ← Category.assoc, inclP_toQuad]
      rfl
    calc
      SPQRRees.inclP ≫ reesToGraph ≫ _ = RetainedReesP.reesToGraph ≫ _ :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ OriginalSectorGlued.toOriginal 3 ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ) rees_P)
      _ = pirModToGlobal := by rw [RetainedReesP.reesToGraph, Category.assoc, RetainedReesOriginal.p_global, pirPhi_inv_toGlobal]
      _ = _ := hP.symm
  · have hQ : SPQRRees.inclQ ≫ SPQRRees.toGlobal = bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadToGlobal := by
      rw [SPQRRees.toGlobal, ← Category.assoc, inclQ_toQuad]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ OriginalSectorGlued.toOriginal 3 ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ) rees_Q).trans (RetainedReesOriginal.q_global.trans hQ.symm))
  · have hR : SPQRRees.inclR ≫ SPQRRees.toGlobal = bZeroReesToGlobal := by
      rw [SPQRRees.toGlobal, ← Category.assoc, inclR_toQuad]
      rfl
    calc
      SPQRRees.inclR ≫ reesToGraph ≫ _ = RetainedReesR.reesToGraph ≫ _ :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ OriginalSectorGlued.toOriginal 3 ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ) rees_R)
      _ = bZeroReesToGlobal := by rw [RetainedReesR.reesToGraph, Category.assoc, RetainedReesOriginal.r_global, ← bZeroReesPhi_toGlobal, Iso.inv_hom_id_assoc]
      _ = _ := hR.symm

@[reassoc]
theorem reesToGraph_originalQuadratic : reesToGraph ≫ OriginalSectorGlued.toQuadraticChart 3 =
    SPQRRees.toOriginalQuadraticChart := by
  apply pullback.hom_ext
  · apply (cancel_mono (originalPencilGlobalFamilyChart (3 : Fin 10).succ)).mp
    simp only [Category.assoc, OriginalSectorGlued.toQuadraticChart_fst_assoc]
    exact reesToGraph_global.trans
      E11Paper1.Chart4.SPQRRees.toOriginalQuadraticChart_global.symm
  · have h4 : SPQRRees.toOriginalQuadraticChart ≫
        pullback.snd (originalPencilChartToParameterSpec (3 : Fin 10).succ)
          E11Paper1.bZeroIncidenceSquareParameter = SPQRRees.parameter :=
      E11Paper1.Chart4.SPQRRees.toOriginalQuadraticChart_parameter
    rw [Category.assoc, OriginalSectorGlued.toQuadraticChart_snd]
    exact reesToGraph_parameter.trans h4.symm

@[reassoc]
theorem modelIso_originalQuadratic : modelIso.hom ≫ SPQRRees.toOriginalQuadraticChart =
    OriginalSectorGlued.toQuadraticChart 3 := by
  rw [← reesToGraph_originalQuadratic]
  change modelIso.hom ≫ modelIso.inv ≫ _ = _
  exact modelIso.hom_inv_id_assoc _

@[reassoc]
theorem modelIso_globalQuadratic : modelIso.hom ≫ SPQRRees.toOriginalGlobalQuadratic =
    OriginalSectorGlued.toGlobalQuadratic 3 := by
  rw [SPQRRees.toOriginalGlobalQuadratic, ← Category.assoc, modelIso_originalQuadratic]
  rfl

@[reassoc]
theorem zeroToGraph_fst : zeroToGraph ≫
    pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) =
      pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) ≫ reesToGraph := by
  simp only [zeroToGraph, pullback.map, pullback.lift_fst]

@[reassoc]
theorem zeroToGraph_snd : zeroToGraph ≫
    pullback.snd (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) =
      pullback.snd SPQRRees.parameter (polynomialZeroLocusι ℂ) := by
  simp only [zeroToGraph, pullback.map, pullback.lift_snd, Category.comp_id]

@[reassoc]
theorem literalZeroIso_originalQuadratic_inv : literalZeroIso.inv ≫
    pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≫
      OriginalSectorGlued.toQuadraticChart 3 =
    pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) ≫
      SPQRRees.toOriginalQuadraticChart := by
  change zeroToGraph ≫ _ ≫ _ = _
  rw [zeroToGraph_fst_assoc, reesToGraph_originalQuadratic]
  rfl

@[reassoc]
theorem literalZeroIso_originalQuadratic : literalZeroIso.hom ≫
    pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) ≫
      SPQRRees.toOriginalQuadraticChart =
    pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≫
      OriginalSectorGlued.toQuadraticChart 3 := by
  exact (congrArg (fun f => literalZeroIso.hom ≫ f)
    literalZeroIso_originalQuadratic_inv.symm).trans (literalZeroIso.hom_inv_id_assoc _)

end RetainedReesSectorFour
end
end E11Paper1.Chart4


/-! A closed consumer of both actual retained source identifications. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace RetainedReesSectorOne
@[reassoc]
theorem literalZeroIso_fst : literalZeroIso.hom ≫
    pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) =
    pullback.fst (OriginalSectorGlued.parameter 0) (polynomialZeroLocusι ℂ) ≫ modelIso.hom := by
  apply (cancel_mono reesToGraph).mp
  simp only [Category.assoc, modelIso_hom_inv, Category.comp_id]
  rw [← zeroToGraph_fst]
  change literalZeroIso.hom ≫ literalZeroIso.inv ≫ _ = _
  exact literalZeroIso.hom_inv_id_assoc _
end RetainedReesSectorOne

namespace Chart4.RetainedReesSectorFour
@[reassoc]
theorem literalZeroIso_fst : literalZeroIso.hom ≫
    pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) =
    pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≫ modelIso.hom := by
  apply (cancel_mono reesToGraph).mp
  simp only [Category.assoc, modelIso_hom_inv, Category.comp_id]
  rw [← zeroToGraph_fst]
  change literalZeroIso.hom ≫ literalZeroIso.inv ≫ _ = _
  exact literalZeroIso.hom_inv_id_assoc _
end Chart4.RetainedReesSectorFour

/-- The independent sources of sectors 1 and 4, on whole schemes with their
ORIGINAL quadratic maps, the same s, and compatible literal zero fibers.
Neither source is replaced by a graph model; the isomorphisms are conclusions. -/
theorem paper1_retained_sector_models_complete :
    (∃ e : OriginalSectorGlued.Model 0 ≅ SPQRRees.Model,
      e.hom ≫ SPQRRees.toOriginalQuadraticChart = OriginalSectorGlued.toQuadraticChart 0 ∧
      e.inv ≫ OriginalSectorGlued.toQuadraticChart 0 = SPQRRees.toOriginalQuadraticChart ∧
      e.hom ≫ SPQRRees.parameter = OriginalSectorGlued.parameter 0 ∧
      e.inv ≫ OriginalSectorGlued.parameter 0 = SPQRRees.parameter ∧
      ∃ z : pullback (OriginalSectorGlued.parameter 0) (polynomialZeroLocusι ℂ) ≅
          pullback SPQRRees.parameter (polynomialZeroLocusι ℂ),
        z.hom ≫ pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) =
          pullback.fst (OriginalSectorGlued.parameter 0) (polynomialZeroLocusι ℂ) ≫ e.hom ∧
        z.inv ≫ pullback.fst (OriginalSectorGlued.parameter 0) (polynomialZeroLocusι ℂ) =
          pullback.fst SPQRRees.parameter (polynomialZeroLocusι ℂ) ≫ e.inv) ∧
    (∃ e : OriginalSectorGlued.Model 3 ≅ Chart4.SPQRRees.Model,
      e.hom ≫ Chart4.SPQRRees.toOriginalQuadraticChart = OriginalSectorGlued.toQuadraticChart 3 ∧
      e.inv ≫ OriginalSectorGlued.toQuadraticChart 3 = Chart4.SPQRRees.toOriginalQuadraticChart ∧
      e.hom ≫ Chart4.SPQRRees.parameter = OriginalSectorGlued.parameter 3 ∧
      e.inv ≫ OriginalSectorGlued.parameter 3 = Chart4.SPQRRees.parameter ∧
      ∃ z : pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≅
          pullback Chart4.SPQRRees.parameter (polynomialZeroLocusι ℂ),
        z.hom ≫ pullback.fst Chart4.SPQRRees.parameter (polynomialZeroLocusι ℂ) =
          pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) ≫ e.hom ∧
        z.inv ≫ pullback.fst (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) =
          pullback.fst Chart4.SPQRRees.parameter (polynomialZeroLocusι ℂ) ≫ e.inv) := by
  constructor
  · exact ⟨RetainedReesSectorOne.modelIso, RetainedReesSectorOne.modelIso_originalQuadratic,
      RetainedReesSectorOne.reesToGraph_originalQuadratic, RetainedReesSectorOne.modelIso_parameter,
      RetainedReesSectorOne.reesToGraph_parameter, RetainedReesSectorOne.literalZeroIso,
      RetainedReesSectorOne.literalZeroIso_fst, RetainedReesSectorOne.zeroToGraph_fst⟩
  · exact ⟨Chart4.RetainedReesSectorFour.modelIso, Chart4.RetainedReesSectorFour.modelIso_originalQuadratic,
      Chart4.RetainedReesSectorFour.reesToGraph_originalQuadratic, Chart4.RetainedReesSectorFour.modelIso_parameter,
      Chart4.RetainedReesSectorFour.reesToGraph_parameter, Chart4.RetainedReesSectorFour.literalZeroIso,
      Chart4.RetainedReesSectorFour.literalZeroIso_fst, Chart4.RetainedReesSectorFour.zeroToGraph_fst⟩

end
end E11Paper1

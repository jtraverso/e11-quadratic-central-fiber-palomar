module

public import E11Paper1.OriginalSectorBaseComparisons

@[expose] public section

/-! Whole original-base triangles on the actual graph overlap opens. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
  OriginalSectorWholeGraph.originalOverlapOpen
namespace OriginalSectorOriginalBase
open OriginalSectorFaces OriginalSectorGraphEmbeddings

abbrev graphSeparator (i j : Fin 10) (c : Fin 15) : OriginalSectorGlued.ChartRing i c :=
  Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (OriginalSectorFaceRestrictions.element i j c)

theorem graphSeparator_unit (i j : Fin 10) (c : Fin 15) :
    IsUnit (embedding i c (graphSeparator i j c)) := by
  rw [graphSeparator, embedding_mk]
  exact (UniversalSectorFan.monomialDenominator_unit c
    (OriginalSectorWeightedFaces.actualWeight i j c)).map (quotientLocal i)

def pieceEmbedding (i j : Fin 10) (c : Fin 15) :
    OriginalSectorWeightedFaces.GraphChart i j c →+* Common :=
  kLoc (embedding i c) (graphSeparator i j c) (graphSeparator_unit i j c)

theorem pieceEmbedding_injective (i j : Fin 10) (c : Fin 15) :
    Function.Injective (pieceEmbedding i j c) :=
  kLoc_injective (embedding i c) (embedding_injective i c)
    (graphSeparator i j c) (graphSeparator_unit i j c)

theorem pieceEmbedding_base (i j : Fin 10) (c : Fin 15)
    (a : OriginalSectorGlued.ChartRing i c) :
    pieceEmbedding i j c (algebraMap (OriginalSectorGlued.ChartRing i c)
      (OriginalSectorWeightedFaces.GraphChart i j c) a) = embedding i c a :=
  kLoc_algebraMap (embedding i c) (graphSeparator i j c) (graphSeparator_unit i j c) a

theorem pieceEmbedding_quotientMap (i j : Fin 10) (c : Fin 15) :
    (pieceEmbedding i j c).comp (OriginalSectorWholeGraph.quotientMap i j c) =
      quotient.comp (OriginalSectorFaceChartMaps.embedding i j c) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (OriginalSectorFaceRestrictions.element i j c))
  apply RingHom.ext
  intro a
  change pieceEmbedding i j c (OriginalSectorWholeGraph.quotientMap i j c
    (algebraMap (UniversalSectorFan.A c) _ a)) =
      quotient (OriginalSectorFaceChartMaps.embedding i j c
        (algebraMap (UniversalSectorFan.A c) _ a))
  rw [OriginalSectorWholeGraph.quotientMap_base, pieceEmbedding_base, embedding_mk]
  exact congrArg quotient
    (RingHom.congr_fun (OriginalSectorFaceChartMaps.embedding_base i j c) a).symm

theorem graphBeta_common (i j : Fin 10) (c : Fin 15) :
    (pieceEmbedding i j c).comp (OriginalSectorFaceChartMaps.graphBeta i j c) =
      embedding j (matchingChart i j c) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change pieceEmbedding i j c (OriginalSectorFaceChartMaps.graphBeta i j c
    (Ideal.Quotient.mk _ a)) = embedding j (matchingChart i j c) (Ideal.Quotient.mk _ a)
  rw [OriginalSectorWholeGraph.graphBeta_mk, embedding_mk]
  have h := RingHom.congr_fun (pieceEmbedding_quotientMap i j c)
    (OriginalSectorFaceChartMaps.beta i j c a)
  change pieceEmbedding i j c (OriginalSectorWholeGraph.quotientMap i j c
    (OriginalSectorFaceChartMaps.beta i j c a)) =
      quotient (OriginalSectorFaceChartMaps.embedding i j c
        (OriginalSectorFaceChartMaps.beta i j c a)) at h
  rw [h]
  exact congrArg quotient (RingHom.congr_fun (OriginalSectorFaceChartMaps.beta_global i j c) a)

@[reassoc]
theorem graph_chart_original_base (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.chart i c ≫ OriginalSectorGlued.toOriginal i ≫
      originalPencilGlobalFamilyChart i.succ =
    Spec.map (CommRingCat.ofHom (OriginalSectorOriginalFaceOpens.originalHom i c)) ≫
      originalPencilGlobalFamilyChart i.succ := by
  rw [← Category.assoc, OriginalSectorWholeGraph.chart_originalHom]

theorem piece_original_base (i j : Fin 10) (c : Fin 15) :
    OriginalSectorWholeGraph.piece i j c ≫ OriginalSectorGlued.toOriginal i ≫
      originalPencilGlobalFamilyChart i.succ =
    OriginalSectorWholeGraph.mapPiece i j c ≫ OriginalSectorGlued.toOriginal j ≫
      originalPencilGlobalFamilyChart j.succ := by
  let βi := (algebraMap (OriginalSectorGlued.ChartRing i c)
    (OriginalSectorWeightedFaces.GraphChart i j c)).comp
      (OriginalSectorOriginalFaceOpens.originalHom i c)
  let βj := (OriginalSectorFaceChartMaps.graphBeta i j c).comp
    (OriginalSectorOriginalFaceOpens.originalHom j (matchingChart i j c))
  have hi : (pieceEmbedding i j c).comp βi =
      toCommon.comp (originalPencilChartToLaurentHom i.succ) := by
    apply RingHom.ext
    intro a
    change pieceEmbedding i j c (algebraMap (OriginalSectorGlued.ChartRing i c) _
      (OriginalSectorOriginalFaceOpens.originalHom i c a)) = _
    rw [pieceEmbedding_base]
    exact RingHom.congr_fun (chart_comparison i c) a
  have hj : (pieceEmbedding i j c).comp βj =
      toCommon.comp (originalPencilChartToLaurentHom j.succ) := by
    change (pieceEmbedding i j c).comp
      ((OriginalSectorFaceChartMaps.graphBeta i j c).comp
        (OriginalSectorOriginalFaceOpens.originalHom j (matchingChart i j c))) = _
    rw [← RingHom.comp_assoc, graphBeta_common]
    exact chart_comparison j (matchingChart i j c)
  have hu : IsUnit (βi (originalSeparator i.succ j.succ)) := by
    change IsUnit (algebraMap (OriginalSectorGlued.ChartRing i c) _
      (OriginalSectorOriginalFaceOpens.originalHom i c (originalSeparator i.succ j.succ)))
    rw [OriginalSectorWholeGraph.original_element]
    exact IsLocalization.Away.algebraMap_isUnit (graphSeparator i j c)
  have h := original_spec_eq i.succ j.succ (pieceEmbedding i j c)
    (pieceEmbedding_injective i j c) toCommon βi βj hi hj hu
  have hl : OriginalSectorWholeGraph.piece i j c ≫ OriginalSectorGlued.toOriginal i ≫
      originalPencilGlobalFamilyChart i.succ =
    Spec.map (CommRingCat.ofHom βi) ≫ originalPencilGlobalFamilyChart i.succ := by
    change (Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing i c) _)) ≫
      OriginalSectorGlued.chart i c) ≫ _ ≫ _ = _
    rw [Category.assoc, graph_chart_original_base, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  have hr : OriginalSectorWholeGraph.mapPiece i j c ≫ OriginalSectorGlued.toOriginal j ≫
      originalPencilGlobalFamilyChart j.succ =
    Spec.map (CommRingCat.ofHom βj) ≫ originalPencilGlobalFamilyChart j.succ := by
    change (Spec.map (CommRingCat.ofHom (OriginalSectorFaceChartMaps.graphBeta i j c)) ≫
      OriginalSectorGlued.chart j (matchingChart i j c)) ≫ _ ≫ _ = _
    rw [Category.assoc, graph_chart_original_base, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  exact hl.trans (h.trans hr.symm)

theorem graph_hom_original_base (i j : Fin 10) :
    OriginalSectorWholeGraph.hom i j ≫ (OriginalSectorWholeGraph.W j i).ι ≫
      OriginalSectorGlued.toOriginal j ≫ originalPencilGlobalFamilyChart j.succ =
    (OriginalSectorWholeGraph.W i j).ι ≫ OriginalSectorGlued.toOriginal i ≫
      originalPencilGlobalFamilyChart i.succ := by
  rw [OriginalSectorWholeGraph.hom_ι_assoc]
  apply pieceGlue_hom_ext (OriginalSectorWholeGraph.W i j)
    (OriginalSectorWholeGraph.piece i j) (OriginalSectorWholeGraph.piece_range i j)
    (OriginalSectorWholeGraph.cover i j)
  intro c
  rw [← Category.assoc, OriginalSectorWholeGraph.homRaw_piece]
  conv_rhs => rw [← Category.assoc, opensLift_ι]
  exact (piece_original_base i j c).symm

@[reassoc]
theorem originalIso_base (i j : Fin 10) :
    (OriginalSectorWholeGraph.originalIso i j).hom ≫
      (OriginalSectorWholeGraph.originalW j i).ι ≫ OriginalSectorGlued.toOriginal j ≫
        originalPencilGlobalFamilyChart j.succ =
    (OriginalSectorWholeGraph.originalW i j).ι ≫ OriginalSectorGlued.toOriginal i ≫
      originalPencilGlobalFamilyChart i.succ := by
  exact OriginalSectorRootTransport.opens_iso_over
    (OriginalSectorWholeGraph.W i j) (OriginalSectorWholeGraph.originalW i j)
    (OriginalSectorWholeGraph.W j i) (OriginalSectorWholeGraph.originalW j i)
    (OriginalSectorWholeGraph.W_eq_originalW i j) (OriginalSectorWholeGraph.W_eq_originalW j i)
    (OriginalSectorWholeGraph.iso i j)
    (OriginalSectorGlued.toOriginal i ≫ originalPencilGlobalFamilyChart i.succ)
    (OriginalSectorGlued.toOriginal j ≫ originalPencilGlobalFamilyChart j.succ)
    (graph_hom_original_base i j)

@[reassoc]
theorem toGlobalQuadratic_projection (i : Fin 10) :
    OriginalSectorGlued.toGlobalQuadratic i ≫ originalPencilGlobalQuadraticProjection =
      OriginalSectorGlued.toOriginal i ≫ originalPencilGlobalFamilyChart i.succ := by
  rw [OriginalSectorGlued.toGlobalQuadratic, Category.assoc,
    originalPencilGlobalQuadraticChartι_projection, OriginalSectorGlued.toQuadraticChart_fst_assoc]

@[reassoc]
theorem originalIso_quadratic (i j : Fin 10) :
    (OriginalSectorWholeGraph.originalIso i j).hom ≫
      (OriginalSectorWholeGraph.originalW j i).ι ≫ OriginalSectorGlued.toGlobalQuadratic j =
    (OriginalSectorWholeGraph.originalW i j).ι ≫ OriginalSectorGlued.toGlobalQuadratic i := by
  apply pullback.hom_ext
  · change _ ≫ originalPencilGlobalQuadraticProjection = _ ≫ originalPencilGlobalQuadraticProjection
    simp only [Category.assoc, toGlobalQuadratic_projection, originalIso_base]
  · change _ ≫ originalPencilGlobalQuadraticParameter = _ ≫ originalPencilGlobalQuadraticParameter
    simp only [Category.assoc, OriginalSectorGlued.toGlobalQuadratic_parameter]
    exact OriginalSectorRootTransport.originalIso_parameter i j

end OriginalSectorOriginalBase
end
end E11Paper1

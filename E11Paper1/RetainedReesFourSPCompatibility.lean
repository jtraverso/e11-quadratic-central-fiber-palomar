module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSPCommon

@[expose] public section

/-! The actual complete retained S/P gluing agrees with the graph model. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSP
open OriginalSectorGraphEmbeddings

local instance pSchemeSelfAction (c : BZeroSSChart) :
    DistribMulAction (BZeroSSChartRing c) (BZeroSSChartRing c) :=
  (Semiring.toModule : Module (BZeroSSChartRing c) (BZeroSSChartRing c)).toDistribMulAction

theorem s_chart_toGraph (p : BZeroSPPiece) :
    bZeroSpι (spoS p) ≫ RetainedReesSparse.sparseToGraph =
      Spec.map (CommRingCat.ofHom (sChartIso p).toRingHom) ≫
        OriginalSectorGlued.chart 3 (OriginalSectorSparseLattice.index (sIndex p)) := by
  cases p
  · exact RetainedReesSparse.sparseToGraph_chart 3
  · exact RetainedReesSparse.sparseToGraph_chart 1
  · exact RetainedReesSparse.sparseToGraph_chart 6
  · exact RetainedReesSparse.sparseToGraph_chart 2

theorem separator (p : BZeroSPPiece) : RetainedReesP.chartIso (spoP p)
    ((input 3).g (RetainedReesP.index (spoP p)) (OriginalSectorSparseLattice.index (sIndex p))) = ssX 4 :=
  RetainedReesPR.p_separator (spoP p) (OriginalSectorSparseLattice.index (sIndex p)) 4
    (by cases p <;> decide +kernel) (RetainedReesP.sign_four (spoP p))

private theorem cancelEquiv {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (f : A →+* T) (a : A) :
    f (e.symm (e a)) = f a := congrArg f (e.symm_apply_apply a)

/-- The four full principal pieces, including their boundary points. -/
theorem piece_compatible (p : BZeroSPPiece) : bZeroSPjP p ≫ RetainedReesP.toGraph =
    Spec.map (CommRingCat.ofHom (spoG p).toRingHom) ≫ bZeroSpι (spoS p) ≫
      RetainedReesSparse.sparseToGraph := by
  let a : OriginalSectorGlued.ChartRing 3 (RetainedReesP.index (spoP p)) →+* SPOP p :=
    (algebraMap _ (SPOP p)).comp (RetainedReesP.chartIso (spoP p)).toRingHom
  let b : OriginalSectorGlued.ChartRing 3 (OriginalSectorSparseLattice.index (sIndex p)) →+* SPOP p :=
    (spoG p).toRingHom.comp (sChartIso p).toRingHom
  have ha : (pieceEmbedding p).comp a = embedding 3 (RetainedReesP.index (spoP p)) := by
    apply RingHom.ext
    intro x
    exact (pieceEmbedding_base p (RetainedReesP.chartIso (spoP p) x)).trans
      (RetainedReesP.legacyEmbedding_chart (spoP p) x)
  have hb : (pieceEmbedding p).comp b = embedding 3 (OriginalSectorSparseLattice.index (sIndex p)) := by
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun (pieceEmbedding_spoG p) (sChartIso p x)).trans
      (cancelEquiv (sChartIso p) (embedding 3 (OriginalSectorSparseLattice.index (sIndex p))) x)
  have hu : IsUnit (a ((input 3).g (RetainedReesP.index (spoP p))
      (OriginalSectorSparseLattice.index (sIndex p)))) := by
    change IsUnit ((algebraMap (BZeroSSChartRing (spoP p)) (SPOP p))
      (RetainedReesP.chartIso (spoP p) _))
    rw [separator]
    exact IsLocalization.Away.algebraMap_isUnit (spoH p)
  have h := RetainedReesR.actualGraph_compare 3 (RetainedReesP.index (spoP p))
    (OriginalSectorSparseLattice.index (sIndex p)) (pieceEmbedding p)
    (pieceEmbedding_injective p) a b ha hb hu
  calc
    _ = Spec.map (CommRingCat.ofHom a) ≫ OriginalSectorGlued.chart 3 (RetainedReesP.index (spoP p)) := by
      rw [bZeroSPjP, Category.assoc, RetainedReesP.chart_toGraph, ← Category.assoc, spec_map_comp_ofHom]
    _ = Spec.map (CommRingCat.ofHom b) ≫
        OriginalSectorGlued.chart 3 (OriginalSectorSparseLattice.index (sIndex p)) := h
    _ = _ := by
      rw [s_chart_toGraph, ← Category.assoc, spec_map_comp_ofHom]

@[reassoc]
theorem whole_compatible :
    bZeroSPIso.inv ≫ bZeroSPPreimageS.ι ≫ RetainedReesSparse.sparseToGraph =
      bZeroSPPreimageP.ι ≫ RetainedReesP.toGraph := by
  apply bZeroSPWholeP_hom_ext
  intro p
  rw [bZeroSPIso_inv_piece_assoc, bZeroSPgP, Category.assoc, opensLift_ι_assoc, opensLift_ι_assoc]
  have h : Spec.map (CommRingCat.ofHom (spoE p).symm.toAlgHom.toRingHom) ≫ bZeroSPjS p =
      Spec.map (CommRingCat.ofHom (spoG p).toRingHom) ≫ bZeroSpι (spoS p) := spoE_symm_comp p
  rw [← Category.assoc, h, Category.assoc]
  exact (piece_compatible p).symm

end RetainedReesSP
end
end E11Paper1.Chart4

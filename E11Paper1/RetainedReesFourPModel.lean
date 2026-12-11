module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPGluing

@[expose] public section

/-! Whole retained P source and its independent iterated Rees source as an
open subscheme of the actual sector-4 graph, with the same literal s. -/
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
namespace RetainedReesP
open OriginalSectorGraphEmbeddings

theorem sourceOpen_top : pieceData.W = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨c, y, rfl⟩ := bZeroSSGlueInput.glueData.ι_jointly_surjective x
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing c)
    (Localization.Away (1 : BZeroSSChartRing c))))
  haveI : IsIso f := isIso_localizationAwaySpecι_of_isUnit 1 isUnit_one
  have he : f ((asIso f).inv y) = y := by
    change ((asIso f).inv ≫ (asIso f).hom) y = y
    rw [Iso.inv_hom_id]
    rfl
  apply pieceData.piece_range c
  refine ⟨(asIso f).inv y, ?_⟩
  change bZeroSSFullι c (f ((asIso f).inv y)) = bZeroSSFullι c y
  rw [he]

def sourceIso : pieceData.W.toScheme ≅ BZeroSSFullGlued :=
  RetainedReesSparse.openTopIso _ sourceOpen_top

@[reassoc]
theorem sourceIso_hom : sourceIso.hom = pieceData.W.ι := RetainedReesSparse.openTopIso_hom _ _

def fullToGraph : BZeroSSFullGlued ⟶ OriginalSectorGlued.Model 3 :=
  sourceIso.inv ≫ pieceData.iso.hom ≫ pieceData.W'.ι ≫ (OriginalSectorGraphGlue.iso 3).hom

instance : IsOpenImmersion fullToGraph := by unfold fullToGraph; infer_instance

theorem piece_sourceInverse (c : BZeroSSChart) :
    bZeroSSGlueInput.piece (fun c => c) (fun j : BZeroSSChart => (1 : BZeroSSChartRing j)) c ≫ sourceIso.inv =
      opensLift pieceData.W (bZeroSSGlueInput.piece (fun c => c) (fun j : BZeroSSChart => (1 : BZeroSSChartRing j)) c)
        (pieceData.piece_range c) := by
  apply (cancel_mono sourceIso.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, sourceIso_hom]
  exact (opensLift_ι pieceData.W (bZeroSSGlueInput.piece (fun c => c)
    (fun j : BZeroSSChart => (1 : BZeroSSChartRing j)) c) (pieceData.piece_range c)).symm

theorem localizedChart_square (c : BZeroSSChart) :
    Spec.map (CommRingCat.ofHom (localizedChartIso c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing 3 (index c))
        (Localization.Away (1 : OriginalSectorGlued.ChartRing 3 (index c))))) =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing c)
      (Localization.Away (1 : BZeroSSChartRing c)))) ≫
      Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact localizedChartIso_base c a

@[reassoc]
theorem fullToGraph_chart (c : BZeroSSChart) : bZeroSSFullι c ≫ fullToGraph =
    Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing c)
    (Localization.Away (1 : BZeroSSChartRing c))))
  haveI : IsIso f := isIso_localizationAwaySpecι_of_isUnit 1 isUnit_one
  apply (cancel_epi f).mp
  change (f ≫ bZeroSSFullι c) ≫ fullToGraph = _
  change bZeroSSGlueInput.piece (fun c => c) (fun j : BZeroSSChart => (1 : BZeroSSChartRing j)) c ≫ fullToGraph = _
  rw [fullToGraph, ← Category.assoc, piece_sourceInverse]
  change opensLift pieceData.W (bZeroSSGlueInput.piece pieceData.c pieceData.f c)
      (pieceData.piece_range c) ≫ pieceData.hom ≫ pieceData.W'.ι ≫
        (OriginalSectorGraphGlue.iso 3).hom = _
  rw [pieceData.piece_hom_assoc c, opensLift_ι_assoc]
  change Spec.map (CommRingCat.ofHom (localizedChartIso c).toRingHom) ≫
      ((input 3).piece index (fun j : BZeroSSChart => (1 : OriginalSectorGlued.ChartRing 3 (index j))) c) ≫
        (OriginalSectorGraphGlue.iso 3).hom = _
  unfold KGlueInput.piece
  erw [Category.assoc,
    show (OriginalSectorGraphGlue.iso 3).hom = OriginalSectorGraphGlue.hom 3 from rfl,
    OriginalSectorGraphGlue.chart_hom]
  rw [← Category.assoc]
  exact (congrArg (fun h => h ≫ OriginalSectorGlued.chart 3 (index c))
    (localizedChart_square c)).trans (Category.assoc _ _ _)

def toGraph : BZeroSecondSlopeResolved ⟶ OriginalSectorGlued.Model 3 := bZeroSSFullIso.inv ≫ fullToGraph

instance : IsOpenImmersion toGraph := by unfold toGraph; infer_instance

@[reassoc]
theorem chart_toGraph (c : BZeroSSChart) : bZeroSSι c ≫ toGraph =
    Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c) := by
  rw [toGraph, ← Category.assoc, bZeroSSFullIso_inv_ι, fullToGraph_chart]

@[reassoc]
theorem toGraph_parameter : toGraph ≫ OriginalSectorGlued.parameter 3 = bZeroSSParameter := by
  apply bZeroSSResolved_hom_ext
  intro c
  rw [chart_toGraph_assoc, OriginalSectorGlued.chart_parameter, bZeroSSι_parameter,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((OriginalSectorGlued.principal_naturality (chartIso c).toAlgHom
      (OriginalSectorGlued.root 3 (index c))).trans
        (congrArg (principalParameterHom (R := ℂ)) (chartIso_root c)))

def reesToGraph : PIRMod ⟶ OriginalSectorGlued.Model 3 := pirPhi.inv ≫ toGraph

instance : IsOpenImmersion reesToGraph := by unfold reesToGraph; infer_instance

@[reassoc]
theorem reesChart_toGraph (c : BZeroSSChart) : pirModChart c ≫ reesToGraph =
    Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c) := by
  have h : bZeroSSι c ≫ pirPhi.hom = pirModChart c := pirPhi_ι c
  rw [← h]
  simp only [reesToGraph, Category.assoc, Iso.hom_inv_id_assoc]
  exact chart_toGraph c

@[reassoc]
theorem reesToGraph_parameter : reesToGraph ≫ OriginalSectorGlued.parameter 3 = pirModParameter := by
  rw [reesToGraph, Category.assoc, toGraph_parameter, pirPhi_inv_parameter]

def reesZeroToGraph : pullback pirModParameter (polynomialZeroLocusι ℂ) ⟶
    pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ reesToGraph
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id _).trans reesToGraph_parameter.symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

end RetainedReesP
end
end E11Paper1.Chart4

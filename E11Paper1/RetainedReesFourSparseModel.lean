module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSparseGluing
public import E11Paper1.OriginalSectorGraphGlueIso
public import E11Paper1.Chart4.BZeroSpReesIso

@[expose] public section

/-! Whole retained sparse resolved source, and its independent genuine Rees
source, as an open subscheme of the ACTUAL sector-4 graph model. -/
namespace E11Paper1.Chart4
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
namespace RetainedReesSparse
open OriginalSectorSparseLattice OriginalSectorGraphEmbeddings
attribute [local instance] legacyCommRing legacySelfAction

theorem sourceOpen_top : pieceData.W = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨c, y, rfl⟩ := bZeroSp_chart_cover x
  obtain ⟨j, rfl⟩ := chart_surjective c
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BZeroSpChartRing (chart j))
    (Localization.Away (1 : BZeroSpChartRing (chart j)))))
  haveI : IsIso f := isIso_localizationAwaySpecι_of_isUnit 1 isUnit_one
  have he : f ((asIso f).inv y) = y := by
    change ((asIso f).inv ≫ (asIso f).hom) y = y
    rw [Iso.inv_hom_id]
    rfl
  apply pieceData.piece_range j
  refine ⟨(asIso f).inv y, ?_⟩
  change bZeroSpι (chart j) (f ((asIso f).inv y)) = bZeroSpι (chart j) y
  rw [he]

def openTopIso {X : Scheme} (U : X.Opens) (h : U = ⊤) : U.toScheme ≅ X :=
  eqToIso (congrArg (fun V : X.Opens => V.toScheme) h) ≪≫ X.topIso

theorem openTopIso_hom {X : Scheme} (U : X.Opens) (h : U = ⊤) :
    (openTopIso U h).hom = U.ι := by
  subst U
  rfl

def sparseSourceIso : pieceData.W.toScheme ≅ BZeroSparseResolved :=
  openTopIso _ sourceOpen_top

@[reassoc]
theorem sparseSourceIso_hom : sparseSourceIso.hom = pieceData.W.ι :=
  openTopIso_hom _ _

def sparseToGraph : BZeroSparseResolved ⟶ OriginalSectorGlued.Model 3 :=
  sparseSourceIso.inv ≫ pieceData.iso.hom ≫ pieceData.W'.ι ≫ (OriginalSectorGraphGlue.iso 3).hom

instance : IsOpenImmersion sparseToGraph := by
  unfold sparseToGraph
  infer_instance

theorem piece_sourceInverse (c : Fin 8) :
    bZeroSpGlueInput.piece chart (fun j : Fin 8 => (1 : BZeroSpChartRing (chart j))) c ≫ sparseSourceIso.inv =
      opensLift pieceData.W (bZeroSpGlueInput.piece chart (fun j : Fin 8 => (1 : BZeroSpChartRing (chart j))) c)
        (pieceData.piece_range c) := by
  apply (cancel_mono sparseSourceIso.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, sparseSourceIso_hom]
  exact (opensLift_ι pieceData.W (bZeroSpGlueInput.piece chart
    (fun j : Fin 8 => (1 : BZeroSpChartRing (chart j))) c) (pieceData.piece_range c)).symm

theorem localizedChart_square (c : Fin 8) :
    Spec.map (CommRingCat.ofHom (localizedChartIso c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (OriginalSectorGlued.ChartRing 3 (index c))
        (Localization.Away (1 : OriginalSectorGlued.ChartRing 3 (index c))))) =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroSpChartRing (chart c))
      (Localization.Away (1 : BZeroSpChartRing (chart c))))) ≫
      Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact localizedChartIso_base c a

@[reassoc]
theorem sparseToGraph_chart (c : Fin 8) :
    bZeroSpι (chart c) ≫ sparseToGraph =
      Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap (BZeroSpChartRing (chart c))
    (Localization.Away (1 : BZeroSpChartRing (chart c)))))
  haveI : IsIso f := isIso_localizationAwaySpecι_of_isUnit 1 isUnit_one
  apply (cancel_epi f).mp
  change (f ≫ bZeroSpι (chart c)) ≫ sparseToGraph = _
  change bZeroSpGlueInput.piece chart (fun j : Fin 8 => (1 : BZeroSpChartRing (chart j))) c ≫ sparseToGraph = _
  rw [sparseToGraph, ← Category.assoc, piece_sourceInverse]
  change opensLift pieceData.W (bZeroSpGlueInput.piece pieceData.c pieceData.f c)
      (pieceData.piece_range c) ≫ pieceData.hom ≫ pieceData.W'.ι ≫
        (OriginalSectorGraphGlue.iso 3).hom = _
  rw [pieceData.piece_hom_assoc c]
  rw [opensLift_ι_assoc]
  change Spec.map (CommRingCat.ofHom (localizedChartIso c).toRingHom) ≫
      ((input 3).piece index (fun j : Fin 8 => (1 : OriginalSectorGlued.ChartRing 3 (index j))) c) ≫
        (OriginalSectorGraphGlue.iso 3).hom = _
  unfold KGlueInput.piece
  erw [Category.assoc,
    show (OriginalSectorGraphGlue.iso 3).hom = OriginalSectorGraphGlue.hom 3 from rfl,
    OriginalSectorGraphGlue.chart_hom]
  rw [← Category.assoc]
  exact (congrArg (fun h => h ≫ OriginalSectorGlued.chart 3 (index c))
    (localizedChart_square c)).trans (Category.assoc _ _ _)

def sparseReesToGraph : BZeroSpReesBlowup ⟶ OriginalSectorGlued.Model 3 :=
  bZeroSpPhiS.inv ≫ sparseToGraph

instance : IsOpenImmersion sparseReesToGraph := by
  unfold sparseReesToGraph
  infer_instance

@[reassoc]
theorem sparseReesToGraph_chart (c : Fin 8) :
    bZeroSpReesChart (chart c) ≫ sparseReesToGraph =
      Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c) := by
  rw [sparseReesToGraph, ← bZeroSpPhiS_ι, Category.assoc, Iso.hom_inv_id_assoc, sparseToGraph_chart]

end RetainedReesSparse
end
end E11Paper1.Chart4

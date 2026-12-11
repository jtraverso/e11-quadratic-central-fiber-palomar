module

public import E11Paper1.OriginalFinalNormalizationCharts
public import E11Paper1.RetainedReesRModel

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace OriginalFinalLaurentSections
open OriginalFinalNormalizationCharts (Source targetOpen)
open OriginalFinalGlobalGlue (ι toGlobalQuadratic)
open OriginalSectorGraphEmbeddings (Common embedding embedding_injective input)

theorem source_open (j : OriginalReducedCoverIndex) :
    toGlobalQuadratic ⁻¹ᵁ targetOpen j = ι j ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  have ht : targetOpen j = (originalReducedQuadraticChartι j).opensRange := by
    unfold OriginalFinalNormalizationCharts.targetOpen
    rw [Scheme.Hom.image_top_eq_opensRange]
    change ((OriginalFinalNormalizationCharts.specIso j).hom ≫ originalReducedQuadraticChartι j).opensRange = _
    exact Scheme.Hom.opensRange_comp_of_isIso _ _
  rw [ht]
  apply TopologicalSpace.Opens.ext
  exact (schemePullback_range_snd (OriginalFinalExceptionalRestriction.chart_isPullback j).flip).symm

/-- The actual inverse-image sections used by the global normalization agree
with the global sections of the retained sector. -/
def sectorSections (j : OriginalReducedCoverIndex) :
    Source j ≅ Γ(OriginalFinalSectors.Model j, ⊤) :=
  OriginalFinalGlobalGlue.Model.presheaf.mapIso (eqToIso (source_open j).symm).op ≪≫
    (ι j).appIso ⊤

/-- The common Laurent spectrum enters the graph model through its first chart. -/
def torus (i : Fin 10) : Spec (CommRingCat.of Common) ⟶ OriginalSectorGlued.Model i :=
  Spec.map (CommRingCat.ofHom (embedding i 0)) ≫ OriginalSectorGlued.chart i 0

theorem torus_chart (i : Fin 10) (c : Fin 15) :
    torus i = Spec.map (CommRingCat.ofHom (embedding i c)) ≫ OriginalSectorGlued.chart i c := by
  apply RetainedReesR.actualGraph_compare i 0 c (RingHom.id Common) (fun _ _ h => h)
    (embedding i 0) (embedding i c) (RingHom.id_comp _) (RingHom.id_comp _)
  exact (input i).g_unit (0 : Fin 15) c

attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction

private theorem embedding_open (i : Fin 10) (c : Fin 15) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (embedding i c))) := by
  let e := OriginalSectorGraphFaces.chartIso i c ∅ (Finset.empty_subset _)
  let d := OriginalSectorFaceRings.graphQuotientIso i 0 c 0 ∅
    (Finset.empty_subset _) (Finset.empty_subset _) (OriginalSectorGraphEmbeddings.empty_face i 0)
  haveI := isIso_spec_ringEquiv e
  haveI := isIso_spec_ringEquiv d.toRingEquiv
  let q := Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
    (UniversalSectorFan.monomialDenominator c (OriginalSectorFaceRings.weight i c ∅))
  haveI := localizationAwaySpecι_isOpenImmersion (OriginalSectorGlued.ChartRing i c) q
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (d.toRingHom.comp (e.toRingHom.comp
      (algebraMap (OriginalSectorGlued.ChartRing i c) (OriginalSectorGraphFaces.Chart i c ∅))))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp]
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom d.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ localizationAwaySpecι (OriginalSectorGlued.ChartRing i c) q)
  infer_instance

instance (i : Fin 10) : IsOpenImmersion (torus i) := by
  haveI := embedding_open i 0
  unfold torus
  infer_instance

def graphSections (i : Fin 10) : Γ(OriginalSectorGlued.Model i, ⊤) ⟶ CommRingCat.of Common :=
  (torus i).appTop ≫ (Scheme.ΓSpecIso _).hom

theorem graphSections_injective (i : Fin 10) : Function.Injective (graphSections i) := by
  intro a b hab
  apply (OriginalSectorGlued.cover i).ext_elem a b
  intro c
  change (OriginalSectorGlued.chart i c).appTop a = (OriginalSectorGlued.chart i c).appTop b
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of
    (OriginalSectorGlued.ChartRing i c))).hom).injective
  apply embedding_injective i c
  have h : graphSections i = (OriginalSectorGlued.chart i c).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (OriginalSectorGlued.ChartRing i c))).hom ≫
        CommRingCat.ofHom (embedding i c) := by
    rw [graphSections, torus_chart i c, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality]
  rw [h] at hab
  exact hab

/-- An unconditional embedding of the actual global normalization input
sections into the common Laurent-coordinate quotient, in each smooth sector. -/
def smoothSections (i : Fin 10) : Source (some i) ⟶ CommRingCat.of Common :=
  (sectorSections (some i)).hom ≫
    (OriginalFinalSectorGraphTransport.modelIso i).inv.appTop ≫ graphSections i

theorem smoothSections_injective (i : Fin 10) : Function.Injective (smoothSections i) := by
  letI : IsIso (OriginalFinalSectorGraphTransport.modelIso i).inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (OriginalFinalSectorGraphTransport.modelIso i).inv.op))
  exact (graphSections_injective i).comp
    ((ConcreteCategory.bijective_of_isIso
      (OriginalFinalSectorGraphTransport.modelIso i).inv.appTop).injective.comp
      (ConcreteCategory.bijective_of_isIso (sectorSections (some i)).hom).injective)

end OriginalFinalLaurentSections
end
end E11Paper1

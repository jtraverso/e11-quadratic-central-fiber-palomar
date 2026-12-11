module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourRCommon
public import E11Paper1.OriginalCrossSectorGlueTools

@[expose] public section

/-! The WHOLE retained R source, including its reciprocal intersection, maps
openly to the actual graph model with the same literal parameter. -/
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
namespace RetainedReesR
open OriginalSectorGraphEmbeddings

def βw : OriginalSectorGlued.ChartRing 3 13 →+* BZeroResOverlap .w :=
  (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)).comp (chartIso .w).toRingHom
def βs : OriginalSectorGlued.ChartRing 3 14 →+* BZeroResOverlap .w :=
  bZeroResStoW.toRingHom.comp (chartIso .s).toRingHom

private theorem cancelEmbeddingEquiv {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (f : A →+* C) :
    (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
  RingHom.ext fun x => congrArg f (e.symm_apply_apply x)

theorem βw_common : overlapEmbedding.comp βw = embedding 3 13 := by
  erw [βw, ← RingHom.comp_assoc]
  have hb : overlapEmbedding.comp (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)) =
      legacyEmbedding .w := RingHom.ext overlapEmbedding_base
  rw [hb]
  exact cancelEmbeddingEquiv (chartIso .w) (embedding 3 13)

theorem βs_common : overlapEmbedding.comp βs = embedding 3 14 := by
  erw [βs, ← RingHom.comp_assoc, overlapEmbedding_StoW]
  exact cancelEmbeddingEquiv (chartIso .s) (embedding 3 14)

theorem βw_unit : IsUnit (βw ((input 3).g (13 : Fin 15) (14 : Fin 15))) := by
  change IsUnit (algebraMap _ (BZeroResOverlap .w) (chartIso .w _))
  rw [chartIso_separator_w_s]
  exact IsLocalization.Away.algebraMap_isUnit (bZeroResSlope .w)

-- Keep the chart indices abstract while transporting the auxiliary atlas.
set_option maxHeartbeats 250000 in
theorem actualGraph_compare {B : Type} [CommRing B] (i : Fin 10) (c d : Fin 15)
    (κ : B →+* Common) (hκ : Function.Injective κ)
    (a : OriginalSectorGlued.ChartRing i c →+* B) (b : OriginalSectorGlued.ChartRing i d →+* B)
    (ha : κ.comp a = embedding i c) (hb : κ.comp b = embedding i d)
    (hu : IsUnit (a ((input i).g c d))) :
    Spec.map (CommRingCat.ofHom a) ≫ OriginalSectorGlued.chart i c =
      Spec.map (CommRingCat.ofHom b) ≫ OriginalSectorGlued.chart i d := by
  have h := (input i).spec_ι_eq_of_K κ hκ (RingHom.id Common) (i := c) (j := d) a b
    (ha.trans (RingHom.id_comp (embedding i c)).symm)
    (hb.trans (RingHom.id_comp (embedding i d)).symm) hu
  calc
    _ = Spec.map (CommRingCat.ofHom a) ≫ ((input i).ι c ≫ OriginalSectorGraphGlue.hom i) :=
      congrArg (fun f => Spec.map (CommRingCat.ofHom a) ≫ f)
        (OriginalSectorGraphGlue.chart_hom i c).symm
    _ = (Spec.map (CommRingCat.ofHom a) ≫ (input i).ι c) ≫ OriginalSectorGraphGlue.hom i :=
      (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom b) ≫ (input i).ι d) ≫ OriginalSectorGraphGlue.hom i :=
      congrArg (fun f => f ≫ OriginalSectorGraphGlue.hom i) h
    _ = Spec.map (CommRingCat.ofHom b) ≫ ((input i).ι d ≫ OriginalSectorGraphGlue.hom i) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun f => Spec.map (CommRingCat.ofHom b) ≫ f)
      (OriginalSectorGraphGlue.chart_hom i d)

theorem graph_chart_compat :
    Spec.map (CommRingCat.ofHom βw) ≫ OriginalSectorGlued.chart 3 13 =
      Spec.map (CommRingCat.ofHom βs) ≫ OriginalSectorGlued.chart 3 14 :=
  actualGraph_compare 3 13 14 overlapEmbedding overlapEmbedding_injective
    βw βs βw_common βs_common βw_unit

def chartMap (c : BZeroResSide) : BZeroResChartScheme c ⟶ OriginalSectorGlued.Model 3 :=
  Spec.map (CommRingCat.ofHom (chartIso c).toRingHom) ≫ OriginalSectorGlued.chart 3 (index c)

instance (c : BZeroResSide) : IsOpenImmersion (chartMap c) := by
  letI := isIso_spec_ringEquiv (chartIso c).toRingEquiv
  unfold chartMap
  infer_instance

theorem chartMap_compat : bZeroResInclW ≫ chartMap .w = bZeroResInclS ≫ chartMap .s := by
  simp only [chartMap, bZeroResInclW, bZeroResInclS_eq, ← Category.assoc, spec_map_comp_ofHom]
  exact graph_chart_compat

def toGraph : BZeroThirdSlopeResolved ⟶ OriginalSectorGlued.Model 3 :=
  spanDesc _ _ (chartMap .w) (chartMap .s) chartMap_compat

@[reassoc]
theorem chart_toGraph (c : BZeroResSide) : bZeroResι c ≫ toGraph = chartMap c := by
  cases c <;> simp only [bZeroResι, toGraph, spanι₁_desc, spanι₂_desc]

theorem actualGraph_pair_isPullback (i : Fin 10) (c d : Fin 15) :
    IsPullback ((input i).f c d) ((input i).t c d ≫ (input i).f d c)
      (OriginalSectorGlued.chart i c) (OriginalSectorGlued.chart i d) := by
  have hp := isPullback_comp_mono ((input i).overlap_isPullback c d) (OriginalSectorGraphGlue.iso i).hom
  change IsPullback _ _
    ((OriginalSectorGraphGlue.graph i).ι c ≫ OriginalSectorGraphGlue.hom i)
    ((OriginalSectorGraphGlue.graph i).ι d ≫ OriginalSectorGraphGlue.hom i) at hp
  rw [OriginalSectorGraphGlue.chart_hom, OriginalSectorGraphGlue.chart_hom] at hp
  exact hp

theorem cross_point (x : BZeroResChartScheme .w) (y : BZeroResChartScheme .s)
    (h : chartMap .w x = chartMap .s y) : bZeroResι .w x = bZeroResι .s y := by
  let D := input 3
  letI : CommRing (D.A (13 : Fin 15)) := D.instA (13 : Fin 15)
  have hp := actualGraph_pair_isPullback 3 13 14
  have hx : Spec.map (CommRingCat.ofHom (chartIso .w).toRingHom) x ∈
      Set.range (D.f (13 : Fin 15) (14 : Fin 15)) := by
    rw [schemePullback_range_snd hp.flip]
    refine ⟨Spec.map (CommRingCat.ofHom (chartIso .s).toRingHom) y, ?_⟩
    exact h.symm
  change Spec.map (CommRingCat.ofHom (chartIso .w).toRingHom) x ∈
    Set.range (localizationAwaySpecι (D.A (13 : Fin 15)) (D.g (13 : Fin 15) (14 : Fin 15))) at hx
  rw [range_localizationAwaySpecι] at hx
  change chartIso .w (D.g (13 : Fin 15) (14 : Fin 15)) ∉ x.asIdeal at hx
  rw [chartIso_separator_w_s] at hx
  have hr : x ∈ Set.range bZeroResInclW := by
    change x ∈ Set.range (localizationAwaySpecι (BZeroResChartRing .w) (bZeroResSlope .w))
    rw [range_localizationAwaySpecι]
    exact hx
  obtain ⟨o, rfl⟩ := hr
  have hy : bZeroResInclS o = y := by
    apply (chartMap .s).isOpenEmbedding.injective
    have hc := congrArg (fun f => f o) chartMap_compat
    change chartMap .w (bZeroResInclW o) = chartMap .s (bZeroResInclS o) at hc
    exact hc.symm.trans h
  have he := congrArg (fun f => f o) bZeroRes_overlap_isPullback.w
  change bZeroResι .w (bZeroResInclW o) = bZeroResι .s (bZeroResInclS o) at he
  rw [hy] at he
  exact he

theorem toGraph_injective : Function.Injective toGraph := by
  intro x y h
  obtain ⟨c, a, rfl⟩ := bZeroRes_chart_cover x
  obtain ⟨d, b, rfl⟩ := bZeroRes_chart_cover y
  have hab : chartMap c a = chartMap d b := by
    change (bZeroResι c ≫ toGraph) a = (bZeroResι d ≫ toGraph) b at h
    simpa only [chart_toGraph] using h
  cases c <;> cases d
  · exact congrArg (bZeroResι .w) ((chartMap .w).isOpenEmbedding.injective hab)
  · exact cross_point a b hab
  · exact (cross_point b a hab.symm).symm
  · exact congrArg (bZeroResι .s) ((chartMap .s).isOpenEmbedding.injective hab)

instance : IsOpenImmersion toGraph := by
  apply isOpenImmersion_of_glued_injective (spanGlueData bZeroResInclW bZeroResInclS) toGraph
  · intro c
    cases c
    · change IsOpenImmersion (bZeroResι .w ≫ toGraph)
      rw [chart_toGraph]
      infer_instance
    · change IsOpenImmersion (bZeroResι .s ≫ toGraph)
      rw [chart_toGraph]
      infer_instance
  · exact toGraph_injective

@[reassoc]
theorem chartMap_parameter (c : BZeroResSide) :
    chartMap c ≫ OriginalSectorGlued.parameter 3 =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (fibre c))) := by
  rw [chartMap, Category.assoc, OriginalSectorGlued.chart_parameter,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((OriginalSectorGlued.principal_naturality (chartIso c).toAlgHom
      (OriginalSectorGlued.root 3 (index c))).trans
        (congrArg (principalParameterHom (R := ℂ)) (chartIso_root c)))

@[reassoc]
theorem toGraph_parameter : toGraph ≫ OriginalSectorGlued.parameter 3 = bZeroResParameter := by
  apply span_hom_ext bZeroResInclW bZeroResInclS
  · change bZeroResι .w ≫ (toGraph ≫ OriginalSectorGlued.parameter 3) = bZeroResι .w ≫ bZeroResParameter
    rw [chart_toGraph_assoc, chartMap_parameter, bZeroResι_parameter.1]
    simp [fibre, bZeroResSubst]
  · change bZeroResι .s ≫ (toGraph ≫ OriginalSectorGlued.parameter 3) = bZeroResι .s ≫ bZeroResParameter
    rw [chart_toGraph_assoc, chartMap_parameter, bZeroResι_parameter.2]
    simp [fibre, bZeroResSubst]

def reesToGraph : BZeroReesBlowup ⟶ OriginalSectorGlued.Model 3 := bZeroReesPhi.inv ≫ toGraph

instance : IsOpenImmersion reesToGraph := by unfold reesToGraph; infer_instance

@[reassoc]
theorem reesChartW_toGraph : bZeroReesChartW ≫ reesToGraph = chartMap .w := by
  have h : bZeroResι .w ≫ bZeroReesPhi.hom = bZeroReesChartW := bZeroResι_w_phiHom
  rw [← h]
  simp only [reesToGraph, Category.assoc, Iso.hom_inv_id_assoc]
  exact chart_toGraph .w

@[reassoc]
theorem reesChartS_toGraph : bZeroReesChartS ≫ reesToGraph = chartMap .s := by
  have h : bZeroResι .s ≫ bZeroReesPhi.hom = bZeroReesChartS := bZeroResι_s_phiHom
  rw [← h]
  simp only [reesToGraph, Category.assoc, Iso.hom_inv_id_assoc]
  exact chart_toGraph .s

@[reassoc]
theorem reesToGraph_parameter : reesToGraph ≫ OriginalSectorGlued.parameter 3 = bZeroReesParameter := by
  rw [reesToGraph, Category.assoc, toGraph_parameter, bZeroReesPhi_inv_parameter]

def reesZeroToGraph : pullback bZeroReesParameter (polynomialZeroLocusι ℂ) ⟶
    pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ reesToGraph
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id _).trans reesToGraph_parameter.symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

end RetainedReesR
end
end E11Paper1.Chart4

module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourQRCommon

@[expose] public section

/-! The whole original Q/R square is an exact pullback in the actual graph. -/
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
namespace RetainedReesQR
open OriginalSectorGraphEmbeddings

private theorem cancelEquiv {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (f : A →+* T) (a : A) :
    f (e.symm (e a)) = f a := congrArg f (e.symm_apply_apply a)

theorem piece_compatible : Spec.map (CommRingCat.ofHom toQ.toRingHom) ≫ RetainedReesQ.toGraph =
    bZeroResolvedWOpenι ≫ RetainedReesR.toGraph := by
  let a : OriginalSectorGlued.ChartRing 3 13 →+* BZeroResolvedWOpenRing :=
    (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing).comp (RetainedReesR.chartIso .w).toRingHom
  let b : OriginalSectorGlued.ChartRing 3 12 →+* BZeroResolvedWOpenRing :=
    toQ.toRingHom.comp RetainedReesQ.actualChartIso.toRingHom
  have ha : commonEmbedding.comp a = embedding 3 13 := by
    apply RingHom.ext
    intro x
    exact (commonEmbedding_base (RetainedReesR.chartIso .w x)).trans
      (cancelEquiv (RetainedReesR.chartIso .w) (embedding 3 13) x)
  have hu : IsUnit (a ((input 3).g (13 : Fin 15) (12 : Fin 15))) := by
    change IsUnit ((algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)
      (RetainedReesR.chartIso .w ((input 3).g (13 : Fin 15) (12 : Fin 15))))
    rw [separator_w_q]
    exact IsLocalization.Away.algebraMap_isUnit (resX 2 : BZeroResChartRing .w)
  have h := RetainedReesR.actualGraph_compare 3 13 12 commonEmbedding commonEmbedding_injective a b ha toQ_common hu
  calc
    _ = Spec.map (CommRingCat.ofHom b) ≫ OriginalSectorGlued.chart 3 12 := by
      rw [RetainedReesQ.toGraph, ← Category.assoc, spec_map_comp_ofHom]
    _ = Spec.map (CommRingCat.ofHom a) ≫ OriginalSectorGlued.chart 3 13 := h.symm
    _ = _ := by
      rw [bZeroResolvedWOpenι, Category.assoc, RetainedReesR.chart_toGraph,
        RetainedReesR.chartMap, ← Category.assoc, spec_map_comp_ofHom]
      rfl

@[reassoc]
theorem whole_compatible : bZeroQuadQRInclQ ≫ RetainedReesQ.toGraph =
    bZeroQuadQRInclResolvedR ≫ RetainedReesR.toGraph := by
  apply (cancel_epi overlapIso.hom).mp
  rw [overlapIso_toQ_assoc, overlapIso_toResolved_assoc]
  exact piece_compatible

/-- Every quadratic Q point with h3 invertible belongs to the original Q/R overlap. -/
theorem q_in_overlap_of_h_unit (q : BZeroChart1QuadChart .thirdX2) (hh : qValues 4 ∉ q.asIdeal) :
    q ∈ Set.range bZeroQuadQRInclQ := by
  have hraw : bZeroQuadChartToRaw .thirdX2 q ∈ Set.range bZeroQRInclQ := by
    change bZeroQuadChartToRaw .thirdX2 q ∈ Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap (BZeroThirdChartRing .x2) BZeroQOverlapR)))
    erw [specAway_range_iff]
    exact hh
  obtain ⟨u, hu⟩ := hraw
  rw [Scheme.Pullback.range_fst]
  have hr : bZeroChart1RawChartι .thirdSlope (bZeroQRInclR u) =
      bZeroChart1QuadToModified (bZeroChart1QuadChartι .thirdX2 q) := by
    calc
      _ = bZeroChart1RawChartι .thirdX2 (bZeroQRInclQ u) :=
        congrArg (fun f => f u) bZeroChart1Raw_pullback_QR.w.symm
      _ = bZeroChart1RawChartι .thirdX2 (bZeroQuadChartToRaw .thirdX2 q) := congrArg _ hu
      _ = _ := congrArg (fun f => f q) (bZeroQuadChartToRaw_toModified .thirdX2)
  exact quadChartι_cover _ _ _ _ (bZeroChart1QuadChartι .thirdX2 q) (bZeroQRInclR u) hr

theorem h_weight (d : BZeroResSide) : UniversalSectorFan.weight 12 (RetainedReesR.index d) 4 = 1 := by
  cases d <;> decide +kernel

theorem chart_separator (d : BZeroResSide) : RetainedReesQ.actualChartIso
    ((input 3).g (12 : Fin 15) (RetainedReesR.index d)) =
      ∏ k : Fin 5, qValues k ^ UniversalSectorFan.weight 12 (RetainedReesR.index d) k := by
  change RetainedReesQ.actualChartIso (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator 12 (UniversalSectorFan.weight 12 (RetainedReesR.index d)))) = _
  rw [RetainedReesPRIntersection.denominator_prod]
  simp only [map_prod, map_pow, qIso_dual]

theorem h_divides_separator (d : BZeroResSide) : qValues 4 ∣ RetainedReesQ.actualChartIso
    ((input 3).g (12 : Fin 15) (RetainedReesR.index d)) := by
  rw [chart_separator]
  simpa only [h_weight, pow_one] using
    (Finset.dvd_prod_of_mem (fun k : Fin 5 => qValues k ^ UniversalSectorFan.weight 12 (RetainedReesR.index d) k)
      (Finset.mem_univ (4 : Fin 5)))

theorem q_mem_preimage (q : BZeroChart1QuadChart .thirdX2) (r : BZeroThirdSlopeResolved)
    (he : RetainedReesQ.toGraph q = RetainedReesR.toGraph r) : q ∈ Set.range bZeroQuadQRInclQ := by
  obtain ⟨d, b, rfl⟩ := bZeroRes_chart_cover r
  have he' : (Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom) ≫
        OriginalSectorGlued.chart 3 12) q = RetainedReesR.chartMap d b := by
    change RetainedReesQ.toGraph q = (bZeroResι d ≫ RetainedReesR.toGraph) b at he
    simpa only [RetainedReesQ.toGraph, RetainedReesR.chart_toGraph] using he
  have hp := RetainedReesR.actualGraph_pair_isPullback 3 12 (RetainedReesR.index d)
  have hx : Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom) q ∈
      Set.range ((input 3).f (12 : Fin 15) (RetainedReesR.index d)) := by
    rw [schemePullback_range_snd hp.flip]
    exact ⟨Spec.map (CommRingCat.ofHom (RetainedReesR.chartIso d).toRingHom) b, he'.symm⟩
  letI : CommRing ((input 3).A (12 : Fin 15)) := (input 3).instA (12 : Fin 15)
  change Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom) q ∈
    Set.range (localizationAwaySpecι _ ((input 3).g (12 : Fin 15) (RetainedReesR.index d))) at hx
  rw [range_localizationAwaySpecι] at hx
  change RetainedReesQ.actualChartIso ((input 3).g (12 : Fin 15) (RetainedReesR.index d)) ∉ q.asIdeal at hx
  apply q_in_overlap_of_h_unit q
  intro hh
  obtain ⟨f, hf⟩ := h_divides_separator d
  exact hx (hf.symm ▸ q.asIdeal.mul_mem_right f hh)

theorem exact_preimage : RetainedReesQ.toGraph ⁻¹ᵁ RetainedReesR.toGraph.opensRange =
    bZeroQuadQRInclQ.opensRange := by
  ext q
  constructor
  · rintro ⟨r, hr⟩
    exact q_mem_preimage q r hr.symm
  · rintro ⟨u, rfl⟩
    exact ⟨bZeroQuadQRInclResolvedR u, (congrArg (fun f => f u) whole_compatible).symm⟩

theorem whole_isPullback : IsPullback bZeroQuadQRInclResolvedR bZeroQuadQRInclQ
    RetainedReesR.toGraph RetainedReesQ.toGraph :=
  IsOpenImmersion.isPullback _ _ _ _ whole_compatible exact_preimage

end RetainedReesQR
end
end E11Paper1.Chart4

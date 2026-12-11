module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourQRModel

@[expose] public section

/-! Induced cross-component image factorizations on all scheme points. -/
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
namespace RetainedReesCrossImages
open OriginalSectorGraphEmbeddings

local instance (i : Fin 10) (c : Fin 15) : CommRing ((input i).A c) := (input i).instA c

theorem denominator_dvd (c : Fin 15) (w v : Fin 5 → ℕ) (h : ∀ l, w l ≤ v l) :
    UniversalSectorFan.monomialDenominator c w ∣ UniversalSectorFan.monomialDenominator c v := by
  rw [RetainedReesPRIntersection.denominator_prod, RetainedReesPRIntersection.denominator_prod]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ => pow_dvd_pow _ (h l))

theorem graph_separator_dvd (c d e : Fin 15)
    (h : ∀ l, UniversalSectorFan.weight c e l ≤ UniversalSectorFan.weight c d l) :
    (input 3).g c e ∣ (input 3).g c d := by
  obtain ⟨f, hf⟩ := denominator_dvd c _ _ h
  refine ⟨Ideal.Quotient.mk _ f, ?_⟩
  change Ideal.Quotient.mk _ (UniversalSectorFan.monomialDenominator c _) =
    Ideal.Quotient.mk _ (UniversalSectorFan.monomialDenominator c _) * Ideal.Quotient.mk _ f
  let π : UniversalSectorFan.A c →+* OriginalSectorGlued.ChartRing 3 c :=
    Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation 3 c})
  exact (congrArg π hf).trans (map_mul π _ _)

theorem point_in_chart (c d e : Fin 15)
    (hw : ∀ l, UniversalSectorFan.weight c e l ≤ UniversalSectorFan.weight c d l)
    (a : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing 3 c)))
    (b : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing 3 d)))
    (he : OriginalSectorGlued.chart 3 c a = OriginalSectorGlued.chart 3 d b) :
    OriginalSectorGlued.chart 3 c a ∈ Set.range (OriginalSectorGlued.chart 3 e) := by
  have hp := RetainedReesR.actualGraph_pair_isPullback 3 c d
  have hx : a ∈ Set.range ((input 3).f c d) := by
    rw [schemePullback_range_snd hp.flip]
    exact ⟨b, he.symm⟩
  letI : CommRing ((input 3).A c) := (input 3).instA c
  change a ∈ Set.range (localizationAwaySpecι _ ((input 3).g c d)) at hx
  rw [range_localizationAwaySpecι] at hx
  have hy : (input 3).g c e ∉ a.asIdeal := by
    intro hh
    obtain ⟨f, hf⟩ := graph_separator_dvd c d e hw
    let g : OriginalSectorGlued.ChartRing 3 c := (input 3).g c e
    let b : OriginalSectorGlued.ChartRing 3 c := f
    have hg : g ∈ a.asIdeal := hh
    have hmul := a.asIdeal.mul_mem_left b hg
    have hh' : (input 3).g c d = b * g := hf.trans (mul_comm g b)
    exact hx (hh'.symm ▸ hmul)
  have hr : a ∈ Set.range ((input 3).f c e) := by
    change a ∈ Set.range (localizationAwaySpecι _ ((input 3).g c e))
    rw [range_localizationAwaySpecι]
    exact hy
  obtain ⟨u, hu⟩ := hr
  refine ⟨((input 3).t c e ≫ (input 3).f e c) u, ?_⟩
  have h := congrArg (fun f => f u) (RetainedReesR.actualGraph_pair_isPullback 3 c e).w
  change OriginalSectorGlued.chart 3 c ((input 3).f c e u) =
    OriginalSectorGlued.chart 3 e (((input 3).t c e ≫ (input 3).f e c) u) at h
  exact h.symm.trans (congrArg (OriginalSectorGlued.chart 3 c) hu)

theorem pq_weight (c : BZeroSSChart) (l : Fin 5) :
    UniversalSectorFan.weight (RetainedReesP.index c) 13 l ≤ UniversalSectorFan.weight (RetainedReesP.index c) 12 l := by
  cases c <;> fin_cases l <;> decide +kernel

theorem sq_weight (j : Fin 8) (l : Fin 5) :
    UniversalSectorFan.weight (OriginalSectorSparseLattice.index j) 8 l ≤
      UniversalSectorFan.weight (OriginalSectorSparseLattice.index j) 12 l := by
  fin_cases j <;> fin_cases l <;> decide +kernel

def rToPChart : BZeroResSide → BZeroSSChart | .w => .u1 | .s => .u4

theorem sr_weight (j : Fin 8) (d : BZeroResSide) (l : Fin 5) :
    UniversalSectorFan.weight (OriginalSectorSparseLattice.index j) (RetainedReesP.index (rToPChart d)) l ≤
      UniversalSectorFan.weight (OriginalSectorSparseLattice.index j) (RetainedReesR.index d) l := by
  fin_cases j <;> cases d <;> fin_cases l <;> decide +kernel

theorem pq_in_r (p : BZeroSecondSlopeResolved) (q : BZeroChart1QuadChart .thirdX2)
    (he : RetainedReesP.toGraph p = RetainedReesQ.toGraph q) : p ∈ RetainedReesP.toGraph ⁻¹' Set.range RetainedReesR.toGraph := by
  obtain ⟨c, a, rfl⟩ := bZeroSS_chart_cover p
  have hp := congrArg (fun f => f a) (RetainedReesP.chart_toGraph c)
  have h := hp.symm.trans he
  have hr := point_in_chart (RetainedReesP.index c) 12 13 (pq_weight c)
    (Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) a)
    (Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom) q) h
  obtain ⟨r, hrr⟩ := RetainedReesCover.rw_chart_range hr
  exact ⟨bZeroReesPhi.inv r, hrr.trans hp.symm⟩

theorem sq_in_p (s : BZeroSparseResolved) (q : BZeroChart1QuadChart .thirdX2)
    (he : RetainedReesSparse.sparseToGraph s = RetainedReesQ.toGraph q) :
    RetainedReesSparse.sparseToGraph s ∈ Set.range RetainedReesP.toGraph := by
  obtain ⟨c, a, rfl⟩ := bZeroSp_chart_cover s
  obtain ⟨j, rfl⟩ := RetainedReesSparse.chart_surjective c
  have hs := congrArg (fun f => f a) (RetainedReesSparse.sparseToGraph_chart j)
  have h := hs.symm.trans he
  have hr := point_in_chart (OriginalSectorSparseLattice.index j) 12 8 (sq_weight j)
    (Spec.map (CommRingCat.ofHom (RetainedReesSparse.chartIso j).toRingHom) a)
    (Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom) q) h
  obtain ⟨p, hpp⟩ := RetainedReesCover.p_chart_range .u1 hr
  exact ⟨pirPhi.inv p, hpp.trans hs.symm⟩

theorem sr_in_p (s : BZeroSparseResolved) (r : BZeroThirdSlopeResolved)
    (he : RetainedReesSparse.sparseToGraph s = RetainedReesR.toGraph r) :
    RetainedReesSparse.sparseToGraph s ∈ Set.range RetainedReesP.toGraph := by
  obtain ⟨c, a, rfl⟩ := bZeroSp_chart_cover s
  obtain ⟨j, rfl⟩ := RetainedReesSparse.chart_surjective c
  obtain ⟨d, b, rfl⟩ := bZeroRes_chart_cover r
  have hs := congrArg (fun f => f a) (RetainedReesSparse.sparseToGraph_chart j)
  have hr := congrArg (fun f => f b) (RetainedReesR.chart_toGraph d)
  have h := hs.symm.trans (he.trans hr)
  have hc := point_in_chart (OriginalSectorSparseLattice.index j) (RetainedReesR.index d)
    (RetainedReesP.index (rToPChart d)) (sr_weight j d)
    (Spec.map (CommRingCat.ofHom (RetainedReesSparse.chartIso j).toRingHom) a)
    (Spec.map (CommRingCat.ofHom (RetainedReesR.chartIso d).toRingHom) b) h
  obtain ⟨p, hpp⟩ := RetainedReesCover.p_chart_range (rToPChart d) hc
  exact ⟨pirPhi.inv p, hpp.trans hs.symm⟩

end RetainedReesCrossImages
end
end E11Paper1.Chart4

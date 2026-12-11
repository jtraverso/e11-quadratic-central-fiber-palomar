module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSPCompatibility

@[expose] public section

/-! Exact whole S/P intersection in the actual sector-4 graph. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSPIntersection
open OriginalSectorGraphEmbeddings

local instance pSelfAction (c : BZeroSSChart) :
    DistribMulAction (BZeroSSChartRing c) (BZeroSSChartRing c) :=
  (Semiring.toModule : Module (BZeroSSChartRing c) (BZeroSSChartRing c)).toDistribMulAction

theorem h_weight (c : BZeroSSChart) (j : Fin 8) :
    UniversalSectorFan.weight (RetainedReesP.index c) (OriginalSectorSparseLattice.index j) 4 = 1 := by
  cases c <;> fin_cases j <;> decide +kernel

def separatorPolynomial (c : BZeroSSChart) (j : Fin 8) : HypAmbient :=
  ∏ l : Fin 5, (C (UniversalSectorFan.coordinateSign (RetainedReesP.index c) l) * X l) ^
    UniversalSectorFan.weight (RetainedReesP.index c) (OriginalSectorSparseLattice.index j) l

theorem chart_separator (c : BZeroSSChart) (j : Fin 8) :
    RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c) (OriginalSectorSparseLattice.index j)) =
      Ideal.Quotient.mk _ (separatorPolynomial c j) := by
  change RetainedReesP.chartIso c (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator (RetainedReesP.index c)
      (UniversalSectorFan.weight (RetainedReesP.index c) (OriginalSectorSparseLattice.index j)))) = _
  rw [RetainedReesPRIntersection.denominator_prod]
  simp only [map_prod, map_pow, RetainedReesP.chartIso_dual, separatorPolynomial]

theorem h_divides_separator (c : BZeroSSChart) (j : Fin 8) : (X 4 : HypAmbient) ∣ separatorPolynomial c j := by
  unfold separatorPolynomial
  apply dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (4 : Fin 5)))
  simpa only [h_weight, RetainedReesP.sign_four, C_1, one_mul, pow_one] using
    (dvd_rfl : (X 4 : HypAmbient) ∣ X 4)

theorem chart_h_divides_separator (c : BZeroSSChart) (j : Fin 8) :
    (ssX 4 : BZeroSSChartRing c) ∣ RetainedReesP.chartIso c
      ((input 3).g (RetainedReesP.index c) (OriginalSectorSparseLattice.index j)) := by
  obtain ⟨f, hf⟩ := h_divides_separator c j
  refine ⟨Ideal.Quotient.mk _ f, ?_⟩
  rw [chart_separator, hf, map_mul]

theorem p_mem_preimage (p : BZeroSecondSlopeResolved) (s : BZeroSparseResolved)
    (h : RetainedReesP.toGraph p = RetainedReesSparse.sparseToGraph s) : p ∈ bZeroSPPreimageP := by
  obtain ⟨c, a, rfl⟩ := bZeroSS_chart_cover p
  obtain ⟨d, b, rfl⟩ := bZeroSp_chart_cover s
  obtain ⟨j, rfl⟩ := RetainedReesSparse.chart_surjective d
  have he : (Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) ≫
        OriginalSectorGlued.chart 3 (RetainedReesP.index c)) a =
      (Spec.map (CommRingCat.ofHom (RetainedReesSparse.chartIso j).toRingHom) ≫
        OriginalSectorGlued.chart 3 (OriginalSectorSparseLattice.index j)) b := by
    change (bZeroSSι c ≫ RetainedReesP.toGraph) a =
      (bZeroSpι (OriginalSectorSparseLattice.chart j) ≫ RetainedReesSparse.sparseToGraph) b at h
    simpa only [RetainedReesP.chart_toGraph, RetainedReesSparse.sparseToGraph_chart] using h
  have hp := RetainedReesR.actualGraph_pair_isPullback 3 (RetainedReesP.index c)
    (OriginalSectorSparseLattice.index j)
  have hx : Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) a ∈
      Set.range ((input 3).f (RetainedReesP.index c) (OriginalSectorSparseLattice.index j)) := by
    rw [schemePullback_range_snd hp.flip]
    exact ⟨Spec.map (CommRingCat.ofHom (RetainedReesSparse.chartIso j).toRingHom) b, he.symm⟩
  letI : CommRing ((input 3).A (RetainedReesP.index c)) := (input 3).instA (RetainedReesP.index c)
  change Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) a ∈
    Set.range (localizationAwaySpecι _ ((input 3).g (RetainedReesP.index c)
      (OriginalSectorSparseLattice.index j))) at hx
  rw [range_localizationAwaySpecι] at hx
  change RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c)
    (OriginalSectorSparseLattice.index j)) ∉ a.asIdeal at hx
  rw [bZeroSSι_mem_SPpreimage]
  change (ssX 4 : BZeroSSChartRing c) ∉ a.asIdeal
  intro hh
  obtain ⟨f, hf⟩ := chart_h_divides_separator c j
  exact hx (hf.symm ▸ a.asIdeal.mul_mem_right f hh)

theorem exact_preimage : RetainedReesP.toGraph ⁻¹ᵁ RetainedReesSparse.sparseToGraph.opensRange =
    bZeroSPPreimageP := by
  ext p
  constructor
  · rintro ⟨s, hs⟩
    exact p_mem_preimage p s hs.symm
  · intro hp
    let u : BZeroSPWholeP := ⟨p, hp⟩
    refine ⟨bZeroSPPreimageS.ι (bZeroSPIso.inv u), ?_⟩
    exact congrArg (fun f => f u) RetainedReesSP.whole_compatible

theorem whole_isPullback : IsPullback (bZeroSPIso.inv ≫ bZeroSPPreimageS.ι) bZeroSPPreimageP.ι
    RetainedReesSparse.sparseToGraph RetainedReesP.toGraph :=
  IsOpenImmersion.isPullback _ _ _ _ RetainedReesSP.whole_compatible.symm
    (by simpa only [Scheme.Opens.opensRange_ι] using exact_preimage)

end RetainedReesSPIntersection
end
end E11Paper1.Chart4

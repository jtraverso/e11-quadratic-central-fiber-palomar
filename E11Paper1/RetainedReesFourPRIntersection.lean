module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPRCompatibility

@[expose] public section

/-! The whole P/R intersection in the actual graph, on all scheme points. -/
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
namespace RetainedReesPRIntersection
open OriginalSectorGraphEmbeddings

local instance pSelfAction (c : BZeroSSChart) :
    DistribMulAction (BZeroSSChartRing c) (BZeroSSChartRing c) :=
  (Semiring.toModule : Module (BZeroSSChartRing c) (BZeroSSChartRing c)).toDistribMulAction

def crossWeight : BZeroSSChart → BZeroResSide → Fin 5 → ℕ
  | .u1, .w => ![0, 0, 1, 0, 0]
  | .u1, .s => ![0, 0, 1, 1, 0]
  | .u2, .w => ![0, 1, 1, 1, 0]
  | .u2, .s => ![0, 1, 1, 1, 0]
  | .u3, .w => ![0, 1, 0, 1, 0]
  | .u3, .s => ![0, 1, 0, 1, 0]
  | .u4, .w => ![0, 1, 1, 0, 0]
  | .u4, .s => ![0, 1, 0, 0, 0]

theorem cross_weight (c : BZeroSSChart) (d : BZeroResSide) :
    UniversalSectorFan.weight (RetainedReesP.index c) (RetainedReesR.index d) = crossWeight c d := by
  cases c <;> cases d <;> funext l <;> fin_cases l <;> decide +kernel

theorem denominator_prod (c : Fin 15) (w : Fin 5 → ℕ) :
    UniversalSectorFan.monomialDenominator c w =
      ∏ l : Fin 5, RetainedReesSparse.dualMonomial c l ^ w l := by
  apply UniversalSectorFan.embed_injective (UniversalSectorFan.rays c)
  simp only [UniversalSectorFan.monomialDenominator, RetainedReesSparse.dualMonomial,
    UniversalSectorFan.embed_single, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rfl

def separatorPolynomial (c : BZeroSSChart) (d : BZeroResSide) : HypAmbient :=
  ∏ l : Fin 5, (C (UniversalSectorFan.coordinateSign (RetainedReesP.index c) l) * X l) ^ crossWeight c d l

theorem chart_separator (c : BZeroSSChart) (d : BZeroResSide) :
    RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c) (RetainedReesR.index d)) =
      Ideal.Quotient.mk _ (separatorPolynomial c d) := by
  change RetainedReesP.chartIso c (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator (RetainedReesP.index c)
      (UniversalSectorFan.weight (RetainedReesP.index c) (RetainedReesR.index d)))) = _
  rw [denominator_prod]
  simp only [map_prod, map_pow, RetainedReesP.chartIso_dual, cross_weight, separatorPolynomial]

def factorPolynomial : BZeroSSChart → BZeroResSide → HypAmbient
  | .u1, .w => X 2
  | .u1, .s => X 2 * X 3 ^ 2
  | .u2, .w => -(X 1 * X 3)
  | .u2, .s => -(X 1 * X 3)
  | .u3, .w => X 1 * X 3
  | .u3, .s => X 1 * X 3
  | .u4, .w => X 1 * X 2 ^ 2
  | .u4, .s => X 1

theorem b_divides_separator_sq (c : BZeroSSChart) (d : BZeroResSide) :
    bZeroSSToric c 1 ∣ separatorPolynomial c d ^ 2 := by
  refine ⟨factorPolynomial c d, ?_⟩
  cases c <;> cases d <;>
    simp [bZeroSSToric, separatorPolynomial, factorPolynomial, crossWeight,
      RetainedReesP.index, UniversalSectorFan.coordinateSign, Fin.prod_univ_succ] <;> ring

theorem chart_b_divides_separator_sq (c : BZeroSSChart) (d : BZeroResSide) :
    (Ideal.Quotient.mk _ (bZeroSSToric c 1) : BZeroSSChartRing c) ∣
      RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c) (RetainedReesR.index d)) ^ 2 := by
  obtain ⟨f, hf⟩ := b_divides_separator_sq c d
  refine ⟨Ideal.Quotient.mk _ f, ?_⟩
  rw [chart_separator, ← map_pow, hf, map_mul]

/-- Equality of graph images forces membership in the original overlap. -/
theorem p_mem_preimage (p : BZeroSecondSlopeResolved) (r : BZeroThirdSlopeResolved)
    (h : RetainedReesP.toGraph p = RetainedReesR.toGraph r) : p ∈ bZeroPRPreimageP := by
  obtain ⟨c, a, rfl⟩ := bZeroSS_chart_cover p
  obtain ⟨d, b, rfl⟩ := bZeroRes_chart_cover r
  have he : (Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) ≫
        OriginalSectorGlued.chart 3 (RetainedReesP.index c)) a =
      RetainedReesR.chartMap d b := by
    change (bZeroSSι c ≫ RetainedReesP.toGraph) a =
      (bZeroResι d ≫ RetainedReesR.toGraph) b at h
    simpa only [RetainedReesP.chart_toGraph, RetainedReesR.chart_toGraph] using h
  have hp := RetainedReesR.actualGraph_pair_isPullback 3 (RetainedReesP.index c) (RetainedReesR.index d)
  have hx : Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) a ∈
      Set.range ((input 3).f (RetainedReesP.index c) (RetainedReesR.index d)) := by
    rw [schemePullback_range_snd hp.flip]
    exact ⟨Spec.map (CommRingCat.ofHom (RetainedReesR.chartIso d).toRingHom) b, he.symm⟩
  letI : CommRing ((input 3).A (RetainedReesP.index c)) := (input 3).instA (RetainedReesP.index c)
  change Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) a ∈
    Set.range (localizationAwaySpecι _ ((input 3).g (RetainedReesP.index c) (RetainedReesR.index d))) at hx
  rw [range_localizationAwaySpecι] at hx
  change RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c) (RetainedReesR.index d)) ∉ a.asIdeal at hx
  rw [bZeroSSι_mem_preimage]
  change (Ideal.Quotient.mk _ (bZeroSSToric c 1) : BZeroSSChartRing c) ∉ a.asIdeal
  intro hb
  obtain ⟨f, hf⟩ := chart_b_divides_separator_sq c d
  have hg := a.asIdeal.mul_mem_right f hb
  rw [← hf] at hg
  exact hx (a.isPrime.mem_of_pow_mem 2 hg)


/-- Exact preimage of the R-image under the P-comparison. -/
theorem exact_preimage :
    RetainedReesP.toGraph ⁻¹ᵁ RetainedReesR.toGraph.opensRange = bZeroPRPreimageP := by
  ext p
  constructor
  · rintro ⟨r, hr⟩
    exact p_mem_preimage p r hr.symm
  · intro hp
    let u : BZeroPRWholeP := ⟨p, hp⟩
    refine ⟨bZeroPRPreimageR.ι (bZeroPRIso.hom u), ?_⟩
    exact congrArg (fun f => f u) RetainedReesPR.whole_compatible

/-- Both legs are the original retained whole-overlap morphisms. -/
theorem whole_isPullback :
    IsPullback (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι) bZeroPRPreimageP.ι
      RetainedReesR.toGraph RetainedReesP.toGraph :=
  IsOpenImmersion.isPullback _ _ _ _ RetainedReesPR.whole_compatible.symm
    (by simpa only [Scheme.Opens.opensRange_ι] using exact_preimage)

end RetainedReesPRIntersection
end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionWOpen

@[expose] public section

/-! The WHOLE inverse image of the actual principal w-open in the glued resolution.
This is a pullback statement, not merely an isomorphism of one localized chart.
It does not yet glue thirdX2 with this resolution or resolve the other sectors. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem specAway_range_iff {A : Type} [CommRing A] (a : A) (p : PrimeSpectrum A) :
    p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) ↔
      a ∉ p.asIdeal := by
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
  rfl

theorem bZeroResFromQuad_w :
    bZeroResFromQuad .w bZeroThirdSlopeQuadW = (resX 2 : BZeroResChartRing .w) ∧
    bZeroResFromQuad .s bZeroThirdSlopeQuadW =
      (-(resX 3 ^ 2 * resX 2) : BZeroResChartRing .s) := by
  constructor <;>
    simp only [bZeroResFromQuad, AlgHom.comp_apply] <;>
    erw [bZeroThirdSlopeSubstEquiv_w]
  · change bZeroResFromSubst .w (chartX 2) = _
    rw [bZeroResFromSubst_X]
    simp [bZeroResSubst]
  · change bZeroResFromSubst .s (chartX 2) = _
    rw [bZeroResFromSubst_X]
    simp [bZeroResSubst]

theorem bZeroQuadWOpen_range_iff (p : BZeroChart1QuadChart .thirdSlope) :
    p ∈ Set.range bZeroQuadWOpenι ↔ bZeroThirdSlopeQuadW ∉ p.asIdeal :=
  specAway_range_iff _ _

theorem bZeroResInclS_range (p : BZeroResChartScheme .s)
    (hp : (resX 3 : BZeroResChartRing .s) ∉ p.asIdeal) :
    ∃ q : BZeroResOverlapScheme, bZeroResInclS q = p := by
  obtain ⟨q, hq⟩ := (specAway_range_iff (resX 3 : BZeroResChartRing .s) p).mpr hp
  let e := bZeroResOverlapEquiv.symm.toCommRingCatIso
  let q' := Spec.map e.inv q
  refine ⟨q', ?_⟩
  change (Spec.map e.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .s) (BZeroResOverlap .s))))
      (Spec.map e.inv q) = p
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, ← Spec.map_comp]
  simpa using hq

theorem bZeroResWOpen_preimage_points (x : BZeroThirdSlopeResolved)
    (hx : bZeroResToQuadChart x ∈ Set.range bZeroQuadWOpenι) :
    ∃ z : Spec (CommRingCat.of BZeroResolvedWOpenRing), bZeroResolvedWOpenι z = x := by
  have hchart : ∀ (p : BZeroResChartScheme .w),
      bZeroResToQuadChart (bZeroResι .w p) ∈ Set.range bZeroQuadWOpenι →
      ∃ z : Spec (CommRingCat.of BZeroResolvedWOpenRing),
        bZeroResolvedWOpenι z = bZeroResι .w p := by
    intro p hp
    rw [← Scheme.Hom.comp_apply, bZeroResι_toQuadChart, bZeroQuadWOpen_range_iff] at hp
    change bZeroResFromQuad .w bZeroThirdSlopeQuadW ∉ p.asIdeal at hp
    rw [bZeroResFromQuad_w.1] at hp
    obtain ⟨z, hz⟩ := (specAway_range_iff (resX 2 : BZeroResChartRing .w) p).mpr hp
    exact ⟨z, congrArg (bZeroResι .w) hz⟩
  obtain ⟨side, p, rfl⟩ := bZeroRes_chart_cover x
  cases side
  · exact hchart p hx
  · have hp := hx
    rw [← Scheme.Hom.comp_apply, bZeroResι_toQuadChart, bZeroQuadWOpen_range_iff] at hp
    change bZeroResFromQuad .s bZeroThirdSlopeQuadW ∉ p.asIdeal at hp
    rw [bZeroResFromQuad_w.2] at hp
    have hv : (resX 3 : BZeroResChartRing .s) ∉ p.asIdeal := by
      intro hv
      exact hp (p.asIdeal.neg_mem
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hv 2 (by decide))))
    obtain ⟨q, hq⟩ := bZeroResInclS_range p hv
    have he : bZeroResι .w (bZeroResInclW q) = bZeroResι .s p := by
      rw [← hq, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun f => f q) bZeroRes_overlap_isPullback.w
    obtain ⟨z, hz⟩ := hchart (bZeroResInclW q) (he.symm ▸ hx)
    exact ⟨z, hz.trans he⟩

theorem bZeroResWOpen_preimage :
    bZeroResToQuadChart ⁻¹ᵁ bZeroQuadWOpenι.opensRange = bZeroResolvedWOpenι.opensRange := by
  ext x
  constructor
  · intro hx
    exact bZeroResWOpen_preimage_points x hx
  · rintro ⟨z, rfl⟩
    refine ⟨bZeroQuadWOpenResolutionIso.hom z, ?_⟩
    exact congrArg (fun f => f z) bZeroQuadWOpenResolutionIso_toQuad

/-- The resolved w-open is exactly the base change of the original w-open:
the entire preimage, including the second resolution chart, is accounted for. -/
theorem bZeroQuadWOpenResolution_isPullback :
    IsPullback bZeroQuadWOpenResolutionIso.hom bZeroResolvedWOpenι
      bZeroQuadWOpenι bZeroResToQuadChart :=
  IsOpenImmersion.isPullback _ _ _ _ bZeroQuadWOpenResolutionIso_toQuad.symm
    bZeroResWOpen_preimage

end
end E11Paper1.Chart4

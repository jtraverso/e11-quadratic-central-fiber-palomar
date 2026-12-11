module

public import E11Paper1.Chart4.BZeroNormalizationOpenComparison

@[expose] public section

/-! Compatible ACTUAL dense opens in the R resolution, relative integral
intermediate and original quadratic chart. No absolute normalization or
global SPQR identification is claimed. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

theorem specAway_dominant_of_isRegular {A : Type} [CommRing A] (a : A)
    (ha : IsRegular a) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) := by
  have hinj : Function.Injective (algebraMap A (Localization.Away a)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers a) (Localization.Away a) x).mp hx
    exact (ha.pow n).left (by simpa using hm)
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap A (Localization.Away a)))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp hinj]
  exact bot_le

/-- Density in the SECOND piece of the gluing makes the FIRST piece
dense in the entire glued scheme, including points of the second piece. -/
theorem span_first_dominant_of_overlap_second_dominant
    {X Y U : Scheme} (i : U ⟶ X) (j : U ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsDominant j] :
    IsDominant (spanι₁ i j) := by
  constructor
  intro z
  rcases span_jointly_surjective i j z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact subset_closure ⟨x, rfl⟩
  · have h := mem_closure_image (spanι₂ i j).continuous.continuousAt (j.denseRange y)
    apply (closure_mono ?_) h
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨i u, ?_⟩
    exact congrArg (fun f => f u) (span_glue_condition i j)

theorem bZeroResInclS_dominant : IsDominant bZeroResInclS := by
  haveI := specAway_dominant_of_isRegular
    (resX 3 : BZeroResChartRing .s) (bZeroRes_isRegular .s 3)
  unfold bZeroResInclS
  haveI := isIso_spec_ringEquiv bZeroResOverlapEquiv.symm
  infer_instance

theorem bZeroResChartW_dominant : IsDominant (bZeroResι .w) := by
  letI := bZeroResInclS_dominant
  exact span_first_dominant_of_overlap_second_dominant _ _

theorem bZeroResolvedWOpen_dominant : IsDominant bZeroResolvedWOpenι := by
  letI := bZeroResChartW_dominant
  haveI := specAway_dominant_of_isRegular
    (resX 2 : BZeroResChartRing .w) (bZeroRes_isRegular .w 2)
  unfold bZeroResolvedWOpenι
  infer_instance

theorem bZeroQuadWOpen_dominant : IsDominant bZeroQuadWOpenι := by
  letI := bZeroResolvedWOpen_dominant
  letI := bZeroResToQuadChart_surjective
  have hc : IsDominant (bZeroQuadWOpenResolutionIso.hom ≫ bZeroQuadWOpenι) := by
    rw [bZeroQuadWOpenResolutionIso_toQuad]
    infer_instance
  letI := hc
  exact IsDominant.of_comp bZeroQuadWOpenResolutionIso.hom bZeroQuadWOpenι

theorem bZeroThirdSlopeResolved_reduced : IsReduced BZeroThirdSlopeResolved := by
  haveI := bZeroResolvedSPQRFamily_isReduced
  exact isReduced_of_isOpenImmersion bZeroResolvedSPQRInclR

theorem bZeroRRelativeNormalization_reduced : IsReduced BZeroRRelativeNormalization := by
  haveI := bZeroThirdSlopeResolved_reduced
  infer_instance

def bZeroResolvedWToNormalizationWOpen :
    Spec (CommRingCat.of BZeroResolvedWOpenRing) ⟶ BZeroRNormalizationWOpen :=
  pullback.lift (bZeroResolvedWOpenι ≫ bZeroResToQuadChart.toNormalization)
    bZeroQuadWOpenResolutionIso.hom (by
      rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
      exact bZeroQuadWOpenResolutionIso_toQuad.symm)

@[reassoc]
theorem bZeroResolvedWToNormalizationWOpen_fst :
    bZeroResolvedWToNormalizationWOpen ≫
        pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι =
      bZeroResolvedWOpenι ≫ bZeroResToQuadChart.toNormalization :=
  pullback.lift_fst ..

@[reassoc]
theorem bZeroResolvedWToNormalizationWOpen_snd :
    bZeroResolvedWToNormalizationWOpen ≫
        pullback.snd bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι =
      bZeroQuadWOpenResolutionIso.hom :=
  pullback.lift_snd ..

theorem bZeroResolvedWToNormalizationWOpen_isIso :
    IsIso bZeroResolvedWToNormalizationWOpen := by
  letI := bZeroRNormalizationWOpen_projection_isIso
  rw [← isIso_comp_right_iff bZeroResolvedWToNormalizationWOpen
    (pullback.snd bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι),
    bZeroResolvedWToNormalizationWOpen_snd]
  infer_instance

theorem bZeroRNormalizationWOpen_dominant :
    IsDominant (pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι) := by
  letI := bZeroResolvedWOpen_dominant
  have hc : IsDominant (bZeroResolvedWToNormalizationWOpen ≫
      pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι) := by
    rw [bZeroResolvedWToNormalizationWOpen_fst]
    infer_instance
  letI := hc
  exact IsDominant.of_comp bZeroResolvedWToNormalizationWOpen
    (pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι)

theorem bZeroRNormalizationWOpen_schemeDominant :
    IsSchemeTheoreticallyDominant
      (pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι) := by
  letI := bZeroRNormalizationWOpen_dominant
  haveI := bZeroRRelativeNormalization_reduced
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem bZeroRNormalizationWOpen_app_injective (U : BZeroRRelativeNormalization.Opens) :
    Function.Injective
      ((pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι).app U) := by
  letI := bZeroRNormalizationWOpen_schemeDominant
  exact Scheme.Hom.app_injective _ _

end
end E11Paper1.Chart4

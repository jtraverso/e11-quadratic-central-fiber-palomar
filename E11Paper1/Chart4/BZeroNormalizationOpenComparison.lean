module

public import E11Paper1.Chart4.BZeroSPQRRelativeNormalization
public import E11Paper1.Chart4.BZeroThirdSlopeWOpenPullback
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public section

/-! Relative normalization on the ENTIRE inverse image of the actual R-sector
w-open. This does not identify absolute function-field normalization or close T1-F. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 400000

/-- If the entire smooth base change of a qcqs map is an isomorphism, its
relative integral normalization is also trivial over that base change. -/
theorem normalization_projection_isIso_of_pullback_isIso
    {X S U : Scheme} (f : X ⟶ S) (j : U ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [Smooth j]
    [IsIso (pullback.snd f j)] :
    IsIso (pullback.snd f.fromNormalization j) := by
  haveI : IsIso (pullback.snd f j).toNormalization := inferInstance
  have h : IsIso (pullback.snd f j).fromNormalization := by
    rw [← isIso_comp_left_iff (pullback.snd f j).toNormalization,
      Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  letI := h
  rw [← isIso_comp_left_iff (f.normalizationPullback j),
    Scheme.Hom.normalizationPullback_snd]
  infer_instance

instance bZeroThirdSlopeResolved_noetherian : IsNoetherian BZeroThirdSlopeResolved where
  toIsLocallyNoetherian :=
    isLocallyNoetherian_of_isOpenImmersion bZeroResolvedSPQRInclR
  toCompactSpace := by
    letI : Finite (spanOpenCover bZeroResInclW bZeroResInclS).I₀ :=
      inferInstanceAs (Finite Bool)
    haveI : ∀ i : (spanOpenCover bZeroResInclW bZeroResInclS).I₀,
        CompactSpace ((spanOpenCover bZeroResInclW bZeroResInclS).X i) := by
      intro i
      cases i
      · change CompactSpace (BZeroResChartScheme .w)
        infer_instance
      · change CompactSpace (BZeroResChartScheme .s)
        infer_instance
    exact (spanOpenCover bZeroResInclW bZeroResInclS).compactSpace

instance bZeroResToQuadChart_quasiCompact : QuasiCompact bZeroResToQuadChart := inferInstance
instance bZeroResToQuadChart_quasiSeparated : QuasiSeparated bZeroResToQuadChart := inferInstance

abbrev BZeroRRelativeNormalization : Scheme := bZeroResToQuadChart.normalization

abbrev BZeroRNormalizationWOpen : Scheme :=
  pullback bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι

/-- This is the actual normalization's WHOLE inverse image, not a chosen
affine chart of the resolution. -/
theorem bZeroRNormalizationWOpen_projection_isIso :
    IsIso (pullback.snd bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι) := by
  haveI : IsIso (pullback.snd bZeroResToQuadChart bZeroQuadWOpenι) := by
    rw [← isIso_comp_left_iff bZeroQuadWOpenResolution_isPullback.flip.isoPullback.hom,
      bZeroQuadWOpenResolution_isPullback.flip.isoPullback_hom_snd]
    infer_instance
  exact normalization_projection_isIso_of_pullback_isIso _ _

def bZeroRNormalizationWOpenIso :
    BZeroRNormalizationWOpen ≅ Spec (CommRingCat.of BZeroQuadWOpenRing) := by
  letI := bZeroRNormalizationWOpen_projection_isIso
  exact asIso (pullback.snd bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι)

@[reassoc]
theorem bZeroRNormalizationWOpenIso_toQuad :
    bZeroRNormalizationWOpenIso.hom ≫ bZeroQuadWOpenι =
      pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι ≫
        bZeroResToQuadChart.fromNormalization :=
  (pullback.condition ..).symm

@[reassoc]
theorem bZeroRNormalizationWOpenIso_inv_toQuad :
    bZeroRNormalizationWOpenIso.inv ≫
        pullback.fst bZeroResToQuadChart.fromNormalization bZeroQuadWOpenι ≫
        bZeroResToQuadChart.fromNormalization = bZeroQuadWOpenι := by
  rw [← bZeroRNormalizationWOpenIso_toQuad, Iso.inv_hom_id_assoc]

/-- The source-to-normalization map is schematically, not merely
topologically, dominant. No reducedness hypothesis is left to the caller. -/
theorem bZeroSPQRToRelativeNormalization_schemeDominant :
    IsSchemeTheoreticallyDominant bZeroSPQRToRelativeNormalization := by
  haveI := bZeroSPQRRelativeNormalization_reduced
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem bZeroSPQRToRelativeNormalization_ker :
    bZeroSPQRToRelativeNormalization.ker = ⊥ := by
  letI := bZeroSPQRToRelativeNormalization_schemeDominant
  exact Scheme.Hom.ker_eq_bot _

/-- Sections on EVERY open of the actual intermediate inject into sections
on its whole resolved preimage; not just into one selected chart. -/
theorem bZeroSPQRToRelativeNormalization_app_injective
    (U : BZeroSPQRRelativeNormalization.Opens) :
    Function.Injective (bZeroSPQRToRelativeNormalization.app U) := by
  letI := bZeroSPQRToRelativeNormalization_schemeDominant
  exact Scheme.Hom.app_injective _ _

/-- The integral intermediate still covers EVERY point of the actual local
quadratic target, including its exceptional and B=0 loci. -/
theorem bZeroSPQRRelativeNormalizationToQuad_surjective :
    Surjective bZeroSPQRRelativeNormalizationToQuad := by
  constructor
  intro y
  obtain ⟨x, hx⟩ := bZeroResolvedSPQR_surjective_points y
  refine ⟨bZeroSPQRToRelativeNormalization x, ?_⟩
  rw [← Scheme.Hom.comp_apply, bZeroSPQRRelativeNormalization_factorization]
  exact hx

/-- This all-point coverage persists on the entire base change to ANY test
scheme over the literal quadratic family. -/
theorem bZeroSPQRRelativeNormalization_baseChange_surjective {T : Scheme}
    (g : T ⟶ BZeroChart1QuadraticFamily) :
    Surjective (pullback.snd bZeroSPQRRelativeNormalizationToQuad g) := by
  letI := bZeroSPQRRelativeNormalizationToQuad_surjective
  infer_instance

end
end E11Paper1.Chart4

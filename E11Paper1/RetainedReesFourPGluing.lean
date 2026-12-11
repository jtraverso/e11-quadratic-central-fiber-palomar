module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPCommon

@[expose] public section

/-! Whole P overlap comparisons; the actual Cartier signs are retained as
units, not removed by restricting the schemes to a torus. -/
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
namespace RetainedReesP
open OriginalSectorGraphEmbeddings
open RetainedReesR (χ)

abbrev newSeparator (c d : BZeroSSChart) : OriginalSectorGlued.ChartRing 3 (index c) :=
  (input 3).g (index c) (index d)

def overlapSign (c d : BZeroSSChart) : ℂˣ := ssSign c (∑ l ∈ ssOut c d, ssDual c l)

theorem separator_character (c d : BZeroSSChart) :
    UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d)) =
      character (∑ l ∈ ssOut c d, ssDual c l) := by
  exact (by decide +kernel : ∀ c d : BZeroSSChart,
    UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d)) =
      character (∑ l ∈ ssOut c d, ssDual c l)) c d

theorem newSeparator_image (c d : BZeroSSChart) :
    embedding 3 (index c) (newSeparator c d) =
      (χ (UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d))) : Common) := by
  change embedding 3 (index c) (Ideal.Quotient.mk _ (UniversalSectorFan.monomialDenominator
    (index c) (UniversalSectorFan.weight (index c) (index d)))) = _
  rw [embedding_mk, UniversalSectorFan.monomialDenominator, UniversalSectorFan.embed_single]
  rfl

theorem legacyEmbedding_chart (c : BZeroSSChart) (a : OriginalSectorGlued.ChartRing 3 (index c)) :
    legacyEmbedding c (chartIso c a) = embedding 3 (index c) a := by
  change embedding 3 (index c) ((chartIso c).symm (chartIso c a)) = _
  exact congrArg (embedding 3 (index c)) ((chartIso c).symm_apply_apply a)

theorem oldSeparator_image (c d : BZeroSSChart) : legacyEmbedding c (ssG c d) =
    algebraMap ℂ Common (overlapSign c d) *
      (χ (UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d))) : Common) := by
  have h := RingHom.congr_fun (torusEmbedding_chart c) (ssG c d)
  change torusEmbedding (ssPhi c (ssG c d)) = legacyEmbedding c (ssG c d) at h
  rw [ssG_eq, ssPhi_ssH, torusEmbedding_ssChi, ← separator_character c d] at h
  simpa only [ssG_eq, overlapSign] using h.symm

theorem scalar_inv_mul {T : Type} [CommRing T] [Algebra ℂ T] (u : ℂˣ) :
    algebraMap ℂ T ((u⁻¹ : ℂˣ) : ℂ) * algebraMap ℂ T (u : ℂ) = 1 := by
  simpa only [map_mul, map_one] using congrArg (algebraMap ℂ T) u.inv_mul

theorem scalar_mul_inv {T : Type} [CommRing T] [Algebra ℂ T] (u : ℂˣ) :
    algebraMap ℂ T (u : ℂ) * algebraMap ℂ T ((u⁻¹ : ℂˣ) : ℂ) = 1 := by
  simpa only [map_mul, map_one] using congrArg (algebraMap ℂ T) u.mul_inv

theorem chartIso_separator (c d : BZeroSSChart) : chartIso c (newSeparator c d) =
    algebraMap ℂ (BZeroSSChartRing c) (((overlapSign c d)⁻¹ : ℂˣ) : ℂ) * ssG c d := by
  apply legacyEmbedding_injective c
  rw [legacyEmbedding_chart, newSeparator_image, map_mul, legacyEmbedding_scalar, oldSeparator_image,
    ← mul_assoc, scalar_inv_mul, one_mul]

theorem chartIso_inverse_separator (c d : BZeroSSChart) :
    (chartIso c).symm (ssG c d) =
      algebraMap ℂ (OriginalSectorGlued.ChartRing 3 (index c)) (overlapSign c d) * newSeparator c d := by
  apply (chartIso c).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, (chartIso c).commutes, chartIso_separator,
    ← mul_assoc, scalar_mul_inv, one_mul]

def localizedChartIso (c : BZeroSSChart) :
    Localization.Away (1 : OriginalSectorGlued.ChartRing 3 (index c)) ≃+*
      Localization.Away (1 : BZeroSSChartRing c) :=
  (((RetainedReesSparse.oneRingIso _).symm.trans (chartIso c).toRingEquiv).trans
    (RetainedReesSparse.oneRingIso _))

theorem localizedChartIso_base (c : BZeroSSChart) (a : OriginalSectorGlued.ChartRing 3 (index c)) :
    localizedChartIso c (algebraMap _ _ a) = algebraMap _ _ (chartIso c a) := by
  change RetainedReesSparse.oneRingIso _
    (chartIso c ((RetainedReesSparse.oneRingIso _).symm (algebraMap _ _ a))) = _
  rw [← RetainedReesSparse.oneRingIso_apply, RingEquiv.symm_apply_apply, RetainedReesSparse.oneRingIso_apply]

theorem localizedChartIso_inverse_base (c : BZeroSSChart) (a : BZeroSSChartRing c) :
    (localizedChartIso c).symm (algebraMap _ _ a) = algebraMap _ _ ((chartIso c).symm a) := by
  apply (localizedChartIso c).injective
  rw [RingEquiv.apply_symm_apply, localizedChartIso_base, AlgEquiv.apply_symm_apply]

theorem localizedChart_common (c : BZeroSSChart) :
    (kLoc (torusEmbedding.comp (ssPhi c).toRingHom)
      (1 : BZeroSSChartRing c) (by rw [map_one]; exact isUnit_one)).comp
      (localizedChartIso c).toRingHom =
    kLoc ((RingHom.id Common).comp (embedding 3 (index c)))
      (1 : OriginalSectorGlued.ChartRing 3 (index c)) (by rw [map_one]; exact isUnit_one) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (RetainedReesSparse.oneRingIso (OriginalSectorGlued.ChartRing 3 (index c))).surjective x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RetainedReesSparse.oneRingIso_apply, localizedChartIso_base, kLoc_algebraMap]
  change torusEmbedding (ssPhi c (chartIso c a)) = embedding 3 (index c) a
  have h := RingHom.congr_fun (torusEmbedding_chart c) (chartIso c a)
  change torusEmbedding (ssPhi c (chartIso c a)) = legacyEmbedding c (chartIso c a) at h
  exact h.trans (legacyEmbedding_chart c a)

def pieceData : KCommonPieceIsoData bZeroSSGlueInput (input 3) Common where
  ε := torusEmbedding
  ε' := RingHom.id Common
  ε_inj := torusEmbedding_injective
  ε'_inj := Function.injective_id
  I := BZeroSSChart
  c := fun c => c
  d := index
  f c := (1 : BZeroSSChartRing c)
  f' c := (1 : OriginalSectorGlued.ChartRing 3 (index c))
  F := 1
  F' := 1
  hF c := map_one (ssPhi c)
  hF' c := map_one (embedding 3 (index c))
  hFu := isUnit_one
  hF'u := isUnit_one
  e := localizedChartIso
  hθ := localizedChart_common
  hu c d := by
    change IsUnit (kRes 1 (ssG c d) (localizedChartIso c (algebraMap _ _ (newSeparator c d))))
    rw [localizedChartIso_base, chartIso_separator]
    simp only [map_mul, kRes_algebraMap]
    apply IsUnit.mul
    · exact ((((overlapSign c d)⁻¹).isUnit.map (algebraMap ℂ (BZeroSSChartRing c))).map
        (algebraMap (BZeroSSChartRing c) _))
    · exact IsLocalization.Away.isUnit_of_dvd (1 * ssG c d) (by simp)
  hu' c d := by
    change IsUnit (kRes 1 (newSeparator c d)
      ((localizedChartIso c).symm (algebraMap _ _ (ssG c d))))
    rw [localizedChartIso_inverse_base, chartIso_inverse_separator]
    simp only [map_mul, kRes_algebraMap]
    apply IsUnit.mul
    · exact (((overlapSign c d).isUnit.map (algebraMap ℂ (OriginalSectorGlued.ChartRing 3 (index c)))).map
        (algebraMap (OriginalSectorGlued.ChartRing 3 (index c)) _))
    · exact IsLocalization.Away.isUnit_of_dvd (1 * newSeparator c d) (by simp)

end RetainedReesP
end
end E11Paper1.Chart4

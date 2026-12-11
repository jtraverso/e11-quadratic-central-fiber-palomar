module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSparseCommon
public import E11Paper1.KCommonPieceIso

@[expose] public section

/-! Actual sparse overlap separators and the resulting isomorphism of
piece-covered opens, using the retained sparse resolution as source. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSparse
open OriginalSectorSparseLattice OriginalSectorGraphEmbeddings
attribute [local instance] legacyCommRing legacySelfAction

theorem sparseSeparator_character (c d : Fin 8) :
    UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d)) =
      character (∑ l ∈ spOut (chart c) (chart d), spDual (chart c) l) := by
  exact (by decide +kernel : ∀ c d : Fin 8,
    UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d)) =
      character (∑ l ∈ spOut (chart c) (chart d), spDual (chart c) l)) c d

abbrev newSeparator (c d : Fin 8) : OriginalSectorGlued.ChartRing 3 (index c) :=
  (input 3).g (index c) (index d)

theorem newSeparator_image (c d : Fin 8) :
    embedding 3 (index c) (newSeparator c d) =
      (commonCharacter (∑ l ∈ spOut (chart c) (chart d), spDual (chart c) l) : Common) := by
  change embedding 3 (index c) (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator (index c)
      (UniversalSectorFan.weight (index c) (index d)))) = _
  rw [embedding_mk, UniversalSectorFan.monomialDenominator, UniversalSectorFan.embed_single]
  change quotientLocal 3 (AddMonoidAlgebra.single
    (UniversalSectorFan.separator (index c) (UniversalSectorFan.weight (index c) (index d))) 1) = _
  rw [sparseSeparator_character]
  rfl

theorem legacySeparator_image (c d : Fin 8) :
    legacyEmbedding c (spG (chart c) (chart d)) =
      embedding 3 (index c) (newSeparator c d) := by
  have h := RingHom.congr_fun (torusEmbedding_chart c) (spG (chart c) (chart d))
  change torusEmbedding (spPhi (chart c) (spH (chart c) (spOut (chart c) (chart d)))) =
    legacyEmbedding c (spG (chart c) (chart d)) at h
  rw [spPhi_spH, torusEmbedding_character] at h
  exact h.symm.trans (newSeparator_image c d).symm

theorem chartIso_separator (c d : Fin 8) :
    chartIso c (newSeparator c d) = spG (chart c) (chart d) := by
  apply legacyEmbedding_injective c
  change embedding 3 (index c) ((chartIso c).symm (chartIso c (newSeparator c d))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (legacySeparator_image c d).symm

def oneRingIso (A : Type) [CommRing A] : A ≃+* Localization.Away (1 : A) :=
  (IsLocalization.atOne A (Localization.Away (1 : A))).toRingEquiv

theorem oneRingIso_apply (A : Type) [CommRing A] (a : A) :
    oneRingIso A a = algebraMap A (Localization.Away (1 : A)) a := rfl

def localizedChartIso (c : Fin 8) :
    Localization.Away (1 : OriginalSectorGlued.ChartRing 3 (index c)) ≃+*
      Localization.Away (1 : BZeroSpChartRing (chart c)) :=
  ((oneRingIso _).symm.trans (chartIso c).toRingEquiv).trans (oneRingIso _)

theorem localizedChartIso_base (c : Fin 8) (a : OriginalSectorGlued.ChartRing 3 (index c)) :
    localizedChartIso c (algebraMap _ _ a) = algebraMap _ _ (chartIso c a) := by
  change oneRingIso _ (chartIso c ((oneRingIso _).symm (algebraMap _ _ a))) = _
  rw [← oneRingIso_apply, RingEquiv.symm_apply_apply, oneRingIso_apply]

theorem localizedChartIso_inverse_base (c : Fin 8) (a : BZeroSpChartRing (chart c)) :
    (localizedChartIso c).symm (algebraMap _ _ a) = algebraMap _ _ ((chartIso c).symm a) := by
  apply (localizedChartIso c).injective
  rw [RingEquiv.apply_symm_apply, localizedChartIso_base, AlgEquiv.apply_symm_apply]

theorem localizedChart_common (c : Fin 8) :
    (kLoc (torusEmbedding.comp (spPhi (chart c)).toRingHom)
      (1 : BZeroSpChartRing (chart c)) (by rw [map_one]; exact isUnit_one)).comp
      (localizedChartIso c).toRingHom =
    kLoc ((RingHom.id Common).comp (embedding 3 (index c)))
      (1 : OriginalSectorGlued.ChartRing 3 (index c)) (by rw [map_one]; exact isUnit_one) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (oneRingIso (OriginalSectorGlued.ChartRing 3 (index c))).surjective x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    oneRingIso_apply, localizedChartIso_base, kLoc_algebraMap]
  change torusEmbedding (spPhi (chart c) (chartIso c a)) = embedding 3 (index c) a
  have h := RingHom.congr_fun (torusEmbedding_chart c) (chartIso c a)
  change torusEmbedding (spPhi (chart c) (chartIso c a)) =
    embedding 3 (index c) ((chartIso c).symm (chartIso c a)) at h
  simpa only [AlgEquiv.symm_apply_apply] using h

def pieceData : KCommonPieceIsoData bZeroSpGlueInput (input 3) Common where
  ε := torusEmbedding
  ε' := RingHom.id Common
  ε_inj := torusEmbedding_injective
  ε'_inj := Function.injective_id
  I := Fin 8
  c := chart
  d := index
  f c := (1 : BZeroSpChartRing (chart c))
  f' c := (1 : OriginalSectorGlued.ChartRing 3 (index c))
  F := 1
  F' := 1
  hF c := map_one (spPhi (chart c))
  hF' c := map_one (embedding 3 (index c))
  hFu := isUnit_one
  hF'u := isUnit_one
  e := localizedChartIso
  hθ := localizedChart_common
  hu c d := by
    change IsUnit (kRes 1 (spG (chart c) (chart d))
      (localizedChartIso c (algebraMap _ _ (newSeparator c d))))
    rw [localizedChartIso_base, chartIso_separator, kRes_algebraMap]
    exact IsLocalization.Away.isUnit_of_dvd (1 * spG (chart c) (chart d)) (by simp)
  hu' c d := by
    change IsUnit (kRes 1 (newSeparator c d)
      ((localizedChartIso c).symm (algebraMap _ _ (spG (chart c) (chart d)))))
    rw [localizedChartIso_inverse_base, ← chartIso_separator, AlgEquiv.symm_apply_apply,
      kRes_algebraMap]
    exact IsLocalization.Away.isUnit_of_dvd (1 * newSeparator c d) (by simp)

def sparseOpenIso : pieceData.W.toScheme ≅ pieceData.W'.toScheme := pieceData.iso

theorem chart_surjective : Function.Surjective chart := by
  intro c
  cases c <;> first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩
    | exact ⟨6, rfl⟩
    | exact ⟨7, rfl⟩

end RetainedReesSparse
end
end E11Paper1.Chart4

module

public import E11Paper1.OriginalExceptionalLaurentComparison
public import E11Paper1.OriginalExceptionalRestrictionInjective
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public section

namespace E11Paper1
open CategoryTheory AlgebraicGeometry Limits
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 65000

namespace OriginalExceptionalLaurentInjective
open OriginalSectorGraphEmbeddings (Common embedding embedding_injective)
open OriginalCrossedWholeGlue (smoothUnion wholeIso)
open OriginalExceptionalLaurentComparison (torusToExceptional torusToExceptional_over_smooth sectionsToLaurent)
open OriginalFinalLaurentSections (torus torus_chart)

private theorem app_injective_of_factor {T Y Z : Scheme} (g : T ⟶ Z) (j : Z ⟶ Y)
    [IsOpenImmersion j] (hg : Function.Injective g.appTop) :
    Function.Injective ((g ≫ j).app j.opensRange) := by
  let U := j ''ᵁ (⊤ : Z.Opens)
  have ht : (⊤ : T.Opens) ≤ (g ≫ j) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
    exact le_rfl
  have hg' : g.appTop = g.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE g
  have h : (j.appIso ⊤).hom ≫ g.appTop = (g ≫ j).appLE U ⊤ ht := by
    exact (congrArg₂ (· ≫ ·) (Scheme.Hom.appIso_hom' j ⊤) hg').trans
      (Scheme.Hom.appLE_comp_appLE g j U ⊤ ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge
        (show ⊤ ≤ g ⁻¹ᵁ ⊤ from le_rfl))
  rw [← Scheme.Hom.image_top_eq_opensRange]
  intro a b hab
  apply (hg.comp (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).hom).injective)
  change ((j.appIso ⊤).hom ≫ g.appTop) a = ((j.appIso ⊤).hom ≫ g.appTop) b
  rw [h]
  exact congrArg (T.presheaf.map (homOfLE ht).op) hab

private theorem torus_app_injective (j : Fin 10) (c : Fin 15) :
    Function.Injective ((torus j).app (OriginalSectorGlued.chart j c).opensRange) := by
  let e := CommRingCat.ofHom (embedding j c)
  have h : Function.Injective (Spec.map e).appTop := by
    have hh : Function.Injective ((Spec.map e).appTop ≫ (Scheme.ΓSpecIso _).hom) := by
      rw [Scheme.ΓSpecIso_naturality]
      exact (embedding_injective j c).comp
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective
    exact Function.Injective.of_comp hh
  rw [torus_chart j c]
  exact app_injective_of_factor (Spec.map e) (OriginalSectorGlued.chart j c) h

private theorem torus_quasiCompact (j : Fin 10) : QuasiCompact (torus j) := by
  letI : IsNoetherian (OriginalFinalSectors.Model (some j)) :=
    OriginalFinalNormalizationRestrictions.sectorNoetherian (some j)
  letI : IsLocallyNoetherian (OriginalSectorGlued.Model j) :=
    isLocallyNoetherian_of_isOpenImmersion (OriginalFinalSectorGraphTransport.modelIso j).inv
  letI : CompactSpace (Spec (CommRingCat.of Common)) := PrimeSpectrum.compactSpace
  exact quasiCompact_of_compactSpace (torus j)

private theorem torus_dominant (j : Fin 10) : IsSchemeTheoreticallyDominant (torus j) := by
  let C := OriginalSectorGlued.cover j
  letI := torus_quasiCompact j
  constructor
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun c : Fin 15 => ⟨(OriginalSectorGlued.chart j c).opensRange,
      isAffineOpen_opensRange (OriginalSectorGlued.chart j c)⟩) C.iSup_opensRange
  intro c
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (torus_app_injective j c)

/-- The Laurent comparison detects sections on every open of the exceptional overlap. -/
theorem overlap_dominance (k : Fin 4) :
    QuasiCompact (torusToExceptional k) ∧ IsSchemeTheoreticallyDominant (torusToExceptional k) := by
  let j := originalExceptionalNeighbor k
  let ι' := (wholeIso k).hom ≫ (smoothUnion k).ι
  letI : IsOpenImmersion ι' := inferInstance
  letI := torus_quasiCompact j
  letI := torus_dominant j
  have sq : IsPullback (𝟙 _) (torusToExceptional k) (torus j) ι' :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans
      (torusToExceptional_over_smooth k).symm⟩
  letI : QuasiCompact (torusToExceptional k) :=
    MorphismProperty.of_isPullback sq inferInstance
  letI : IsSchemeTheoreticallyDominant (torusToExceptional k) :=
    IsSchemeTheoreticallyDominant.of_isPullback sq
  exact ⟨inferInstance, inferInstance⟩

private theorem overlap_app_injective (k : Fin 4) :
    Function.Injective (torusToExceptional k).appTop := by
  letI : QuasiCompact (torusToExceptional k) := (overlap_dominance k).1
  letI : IsSchemeTheoreticallyDominant (torusToExceptional k) := (overlap_dominance k).2
  exact (torusToExceptional k).app_injective ⊤

/-- Exceptional normalization input sections embed in each neighboring
common Laurent chart through the actual glued overlap. -/
theorem sectionsToLaurent_injective (k : Fin 4) : Function.Injective (sectionsToLaurent k) :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).injective.comp
    ((overlap_app_injective k).comp
      (OriginalExceptionalRestrictionInjective.sectionRestriction_injective k))

end OriginalExceptionalLaurentInjective
end
end E11Paper1

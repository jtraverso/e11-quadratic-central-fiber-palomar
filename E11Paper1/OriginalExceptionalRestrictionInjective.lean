module

public import E11Paper1.OriginalExceptionalRootRegular

@[expose] public section

namespace E11Paper1
open CategoryTheory AlgebraicGeometry Polynomial
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 45000
set_option synthInstance.maxHeartbeats 12000

namespace OriginalExceptionalRestrictionInjective

private theorem appTop_injective_of_regular_cover {Y : Scheme} (C : Y.OpenCover)
    (hAffine : ∀ j, IsAffine (C.X j)) (a : Γ(Y, ⊤)) (W : Y.Opens)
    (ha : ∀ j, IsRegular ((C.f j).appTop a)) (hW : Y.basicOpen a ≤ W) :
    Function.Injective W.ι.appTop := by
  intro x y hxy
  apply C.ext_elem x y
  intro j
  letI := hAffine j
  let b := (C.f j).appTop a
  let V := (C.X j).basicOpen b
  have hV : V ≤ (C.f j) ⁻¹ᵁ W := by
    change (C.X j).basicOpen ((C.f j).appTop a) ≤ _
    rw [← Scheme.preimage_basicOpen_top]
    exact ((TopologicalSpace.Opens.map (C.f j).base).map (homOfLE hW)).le
  have hr : Set.range (V.ι ≫ C.f j) ⊆ W := by
    rintro _ ⟨v, rfl⟩
    exact hV v.property
  let u := opensLift W (V.ι ≫ C.f j) hr
  have he : u ≫ W.ι = V.ι ≫ C.f j := opensLift_ι _ _ _
  have hinj : Function.Injective V.ι.appTop := by
    change Function.Injective (algebraMap Γ(C.X j, ⊤) Γ(V.toScheme, ⊤))
    apply (IsLocalization.injective_iff_isRegular
      (S := Γ(V.toScheme, ⊤)) (Submonoid.powers b)).mpr
    rintro ⟨_, n, rfl⟩
    exact (ha j).pow n
  apply hinj
  have hs := congrArg (fun f : V.toScheme ⟶ Y => f.appTop) he
  simp only [Scheme.Hom.comp_appTop] at hs
  change ((C.f j).appTop ≫ V.ι.appTop) x = ((C.f j).appTop ≫ V.ι.appTop) y
  rw [← hs]
  exact congrArg u.appTop hxy

private theorem section_comp {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
    (p : Y ⟶ Spec (CommRingCat.of B)) (f : A →+* B) (a : A) :
    affineSchemePullbackSectionHom (p ≫ Spec.map (CommRingCat.ofHom f)) a =
      affineSchemePullbackSectionHom p (f a) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (p ≫ Spec.map (CommRingCat.ofHom f)).appTop =
      CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ p.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun t : CommRingCat.of A ⟶ Γ(Y, ⊤) => t a) h

private theorem basicOpen_section {R : CommRingCat} {Y : Scheme} (p : Y ⟶ Spec R) (r : R) :
    Y.basicOpen (affineSchemePullbackSectionHom p r) = p ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
  rw [← basicOpen_eq_of_affine, Scheme.preimage_basicOpen_top]
  rfl

open OriginalExceptionalFinal (Model chart parameter toQuadraticSpec)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalExceptionalFractionOpen (denominator)

private def modelRoot : Γ(Model, ⊤) := affineSchemePullbackSectionHom parameter X

set_option maxHeartbeats 40000 in
private theorem chart_regular (i : Fin 16) : IsRegular ((chart i).appTop modelRoot) := by
  have he := congrArg
    (fun f : OriginalExceptionalFinal.Chart i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) =>
      affineSchemePullbackSectionHom f X) (OriginalExceptionalFinal.chart_parameter i)
  change (chart i).appTop modelRoot = _ at he
  rw [he]
  exact OriginalExceptionalRootRegular.chart_root_regular i

set_option maxHeartbeats 40000 in
private theorem modelRoot_eq :
    modelRoot = affineSchemePullbackSectionHom toQuadraticSpec (originalPencilQuadraticRoot 0) := by
  unfold modelRoot
  rw [← OriginalExceptionalFinal.toQuadraticSpec_parameter, section_comp,
    quadraticRootParameterHom_X]
  rfl

private theorem denominator_open (k : Fin 4) :
    toQuadraticSpec ⁻¹ᵁ PrimeSpectrum.basicOpen (denominator k) = commonOpen k := by
  let B := CommRingCat.of (OriginalPencilOpenCoefficients 0)
  let T := CommRingCat.of OriginalExceptionalFractionOpen.Target
  let a : B := OriginalExceptionalCommonPrincipalOpen.gammaBase k
  let f : B ⟶ T := CommRingCat.ofHom
    (AdjoinRoot.of (X^2 - C (originalPencilOpenParameter 0)))
  let U : (Spec B).Opens := PrimeSpectrum.basicOpen a
  have hp : Spec.map f ⁻¹ᵁ U = PrimeSpectrum.basicOpen (denominator k) :=
    SpecMap_preimage_basicOpen f a
  have hc : toQuadraticSpec ≫ Spec.map f = OriginalExceptionalDescendedWholeFaceCover.base :=
    OriginalExceptionalNeighborWholeFaceCover.base_identification
  calc
    _ = toQuadraticSpec ⁻¹ᵁ Spec.map f ⁻¹ᵁ U :=
      congrArg (fun V : (Spec T).Opens => toQuadraticSpec ⁻¹ᵁ V) hp.symm
    _ = (toQuadraticSpec ≫ Spec.map f) ⁻¹ᵁ U := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = _ := congrArg (fun g : Model ⟶ Spec B => g ⁻¹ᵁ U) hc

private theorem basicOpen_le_of_dvd_pow {R : Type} [CommRing R] {x y : R}
    (h : x ∣ y ^ 4) : PrimeSpectrum.basicOpen y ≤ PrimeSpectrum.basicOpen x := by
  obtain ⟨b, hb⟩ := h
  rw [← PrimeSpectrum.basicOpen_pow y 4 (by decide), hb]
  exact PrimeSpectrum.basicOpen_mul_le_left _ _

private theorem rootOpen_le (k : Fin 4) : Model.basicOpen modelRoot ≤ commonOpen k := by
  rw [modelRoot_eq, basicOpen_section, ← denominator_open k]
  exact ((TopologicalSpace.Opens.map toQuadraticSpec.base).map
    (homOfLE (basicOpen_le_of_dvd_pow (OriginalExceptionalRootRegular.denominator_dvd_root_four k)))).le

/-- Every exceptional overlap detects equality of global sections on the
actual normalization input. -/
theorem sectionRestriction_injective (k : Fin 4) :
    Function.Injective (OriginalExceptionalFractionModel.sectionRestriction k) := by
  have affine (i : Fin 16) : IsAffine (OriginalExceptionalFinal.Chart i) := inferInstance
  have h : Function.Injective (commonOpen k).ι.appTop :=
    appTop_injective_of_regular_cover OriginalExceptionalFinal.cover
      (fun i => affine (show Fin 16 from i)) modelRoot _
      chart_regular (rootOpen_le k)
  exact h.comp (ConcreteCategory.bijective_of_isIso
    (OriginalFinalLaurentSections.sectorSections none).hom).injective

end OriginalExceptionalRestrictionInjective
end
end E11Paper1

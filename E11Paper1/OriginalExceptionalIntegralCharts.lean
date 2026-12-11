module

public import E11Paper1.OriginalExceptionalLaurentLocalization
public import E11Paper1.NormalizationSectionCriterion

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 65000

namespace OriginalExceptionalIntegralCharts

open OriginalExceptionalFinal (Model Chart chart cover parameter toQuadraticSpec unit coefficientHom)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalExceptionalFractionOpen (Target denominator)
open OriginalExceptionalFractionModel (inclusion model_isPullback)

private abbrev chartRing (i : Fin 16) :=
  quadraticFixedSubring (quadraticSchemeSectionAction
    (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom i))

private def ground (i : Fin 16) : ℂ →+* chartRing i :=
  (quadraticAffineSchemeDescendedBaseHom unit
    (e11UnitTwistedExceptionalChartCoverProjection unit ℂ coefficientHom i)
    (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom i)
    (e11UnitTwistedExceptionalChartDeck_over_cover unit ℂ coefficientHom i)).comp
    (coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ)))

private theorem chartRing_awayIntegrallyClosed (i : Fin 16) : AwayIntegrallyClosed (chartRing i) := by
  letI : Algebra ℂ (chartRing i) := (ground i).toAlgebra
  let β := coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))
  let κ := quadraticAffineSchemeDescendedBaseHom unit
    (e11UnitTwistedExceptionalChartCoverProjection unit ℂ coefficientHom i)
    (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom i)
    (e11UnitTwistedExceptionalChartDeck_over_cover unit ℂ coefficientHom i)
  have h : Smooth (Spec.map (CommRingCat.ofHom κ) ≫ Spec.map (CommRingCat.ofHom β)) :=
    e11UnitDescendedExceptionalChartGroundMap_smooth ℂ unit coefficientHom i
  have hcomp : Spec.map (CommRingCat.ofHom (ground i)) =
      Spec.map (CommRingCat.ofHom κ) ≫ Spec.map (CommRingCat.ofHom β) :=
    Spec.map_comp (CommRingCat.ofHom β) (CommRingCat.ofHom κ)
  have h : Smooth (Spec.map (CommRingCat.ofHom (ground i))) := hcomp.symm ▸ h
  haveI : Algebra.Smooth ℂ (chartRing i) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  exact awayIntegrallyClosed_of_smooth ℂ _

private theorem away_of_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : AwayIntegrallyClosed A) : AwayIntegrallyClosed B := by
  intro b hb z hz
  let K := Localization.Away b
  letI : Algebra A K := ((algebraMap B K).comp e.toRingHom).toAlgebra
  let M := (Submonoid.powers b).map e.symm.toRingHom
  haveI : IsLocalization M K := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers b) K e.symm
  have hM : M ≤ nonZeroDivisors A := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← MulEquivClass.map_nonZeroDivisors e.symm]
    exact ⟨x, Submonoid.powers_le.mpr hb hx, rfl⟩
  have hz' : IsIntegral A z := isIntegralElem_of_base_ringEquiv e (algebraMap B K) hz
  obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp (h.isIntegrallyClosedIn K M hM)).2 hz'
  exact ⟨e a, ha⟩

/-- The actual sixteen chart opens in the descended exceptional model. -/
abbrev chartOpen (i : Fin 16) : Model.Opens := chart i ''ᵁ ⊤

private theorem chartOpen_iSup : ⨆ (i : Fin 16), chartOpen i = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, y, rfl⟩ := OriginalExceptionalFinal.chart_cover x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, y, trivial, rfl⟩

/-- Every actual exceptional chart has integral extension across any
regular denominator, in its own section ring. -/
theorem chartOpen_awayIntegrallyClosed (i : Fin 16) : AwayIntegrallyClosed Γ(Model, chartOpen i) := by
  let e : CommRingCat.of (chartRing i) ≅ Γ(Model, chartOpen i) :=
    (Scheme.ΓSpecIso _).symm ≪≫ ((chart i).appIso ⊤).symm
  exact away_of_equiv e.commRingCatIsoToRingEquiv (chartRing_awayIntegrallyClosed i)

private def modelRoot : Γ(Model, ⊤) := affineSchemePullbackSectionHom parameter X

private theorem chartRoot_regular (i : Fin 16) : IsRegular ((chart i).appTop modelRoot) := by
  have h := congrArg
    (fun f : Chart i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) => affineSchemePullbackSectionHom f X)
    (OriginalExceptionalFinal.chart_parameter i)
  change (chart i).appTop modelRoot = _ at h
  rw [h]
  exact OriginalExceptionalRootRegular.chart_root_regular i

private theorem section_comp {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
    (p : Y ⟶ Spec (CommRingCat.of B)) (f : A →+* B) (a : A) :
    affineSchemePullbackSectionHom (p ≫ Spec.map (CommRingCat.ofHom f)) a =
      affineSchemePullbackSectionHom p (f a) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (p ≫ Spec.map (CommRingCat.ofHom f)).appTop = CommRingCat.ofHom f ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ p.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun t : CommRingCat.of A ⟶ Γ(Y, ⊤) => t a) h

private theorem basicOpen_section {R : CommRingCat} {Y : Scheme} (p : Y ⟶ Spec R) (r : R) :
    Y.basicOpen (affineSchemePullbackSectionHom p r) = p ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
  rw [← basicOpen_eq_of_affine, Scheme.preimage_basicOpen_top]
  rfl

private theorem modelRoot_eq :
    modelRoot = affineSchemePullbackSectionHom toQuadraticSpec (originalPencilQuadraticRoot 0) := by
  unfold modelRoot
  rw [← OriginalExceptionalFinal.toQuadraticSpec_parameter, section_comp,
    quadraticRootParameterHom_X]
  rfl

private theorem denominator_open (k : Fin 4) :
    toQuadraticSpec ⁻¹ᵁ PrimeSpectrum.basicOpen (denominator k) = commonOpen k := by
  let B := CommRingCat.of (OriginalPencilOpenCoefficients 0)
  let T := CommRingCat.of Target
  let a : B := OriginalExceptionalCommonPrincipalOpen.gammaBase k
  let f : B ⟶ T := CommRingCat.ofHom
    (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0)))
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

private theorem root_open_le (k : Fin 4) : Model.basicOpen modelRoot ≤ commonOpen k := by
  rw [modelRoot_eq, basicOpen_section, ← denominator_open]
  obtain ⟨v, hv⟩ := OriginalExceptionalRootRegular.denominator_dvd_root_four k
  have h : PrimeSpectrum.basicOpen (originalPencilQuadraticRoot 0) ≤
      PrimeSpectrum.basicOpen (denominator k) := by
    rw [← PrimeSpectrum.basicOpen_pow _ 4 (by decide), hv]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _
  exact ((TopologicalSpace.Opens.map toQuadraticSpec.base).map (homOfLE h)).le

private theorem root_restriction_regular (i : Fin 16) :
    IsRegular (Model.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op modelRoot) := by
  let e := (chart i).appIso ⊤
  apply isRegular_of_injective_ringHom e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).injective
  let res := Model.presheaf.map (homOfLE (le_top : chartOpen i ≤ ⊤)).op
  have hr : (𝟙 Model : Model ⟶ Model).appLE ⊤ (chartOpen i) (by simp) = res := by
    simp [Scheme.Hom.appLE, res]
  have h : res ≫ e.hom = (chart i).appTop := by
    rw [← hr, Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE, Category.comp_id]
    exact (Scheme.Hom.app_eq_appLE (chart i)).symm
  change IsRegular ((res ≫ e.hom) modelRoot)
  rw [h]
  exact chartRoot_regular i

private theorem commonOpen_qc (k : Fin 4) : QuasiCompact (commonOpen k).ι := by
  letI : IsAffine (OriginalExceptionalFractionModel.commonTarget k) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))))
  letI : IsAffineHom (OriginalExceptionalFractionModel.inclusion k) :=
    isAffineHom_of_isAffine _
  haveI : QuasiCompact (OriginalExceptionalFractionModel.inclusion k) := inferInstance
  exact MorphismProperty.of_isPullback (P := @QuasiCompact) (model_isPullback k) inferInstance

/-- The actual exceptional overlap detects equality on every open, by
regularity of the original parameter on the full affine chart cover. -/
theorem commonOpen_schemeDominant (k : Fin 4) : IsSchemeTheoreticallyDominant (commonOpen k).ι := by
  letI := commonOpen_qc k
  constructor
  have hc := chartOpen_iSup
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun i : Fin 16 => ⟨chartOpen i, (isAffineOpen_top (Chart i)).image_of_isOpenImmersion (chart i)⟩) hc
  intro i
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  apply (RingHom.injective_iff_ker_eq_bot _).mp
  let U := chartOpen i
  let W := commonOpen k
  let r := Model.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op modelRoot
  let V := Model.basicOpen r
  have hv : V ≤ U ⊓ W := by
    apply le_inf (Model.basicOpen_le r)
    exact (Model.basicOpen_restrict (homOfLE le_top) modelRoot).trans (root_open_le k)
  letI := ((isAffineOpen_top (Chart i)).image_of_isOpenImmersion (chart i)).isLocalization_basicOpen r
  have hi : Function.Injective (Model.presheaf.map (homOfLE (Model.basicOpen_le r)).op) := by
    change Function.Injective (algebraMap Γ(Model, U) Γ(Model, V))
    apply (IsLocalization.injective_iff_isRegular (S := Γ(Model, V)) (Submonoid.powers r)).mpr
    rintro ⟨_, n, rfl⟩
    exact (root_restriction_regular i).pow n
  intro x y hxy
  apply hi
  rw [Scheme.Opens.ι_app] at hxy
  have hw : V ≤ W.ι ''ᵁ W.ι ⁻¹ᵁ U := by
    intro x hx
    have hx' := hv hx
    change x ∈ U ∧ x ∈ W at hx'
    exact ⟨⟨x, hx'.2⟩, hx'.1, rfl⟩
  have hWU : W.ι ''ᵁ W.ι ⁻¹ᵁ U ≤ U :=
    Set.image_preimage_subset (fun x : W.toScheme => W.ι x) (U : Set Model)
  let g : Γ(Model, U) ⟶ Γ(Model, W.ι ''ᵁ W.ι ⁻¹ᵁ U) :=
    Model.presheaf.map (homOfLE hWU).op
  let f : Γ(Model, W.ι ''ᵁ W.ι ⁻¹ᵁ U) ⟶ Γ(Model, V) := Model.presheaf.map (homOfLE hw).op
  change g x = g y at hxy
  have hh : (g ≫ f) x = (g ≫ f) y := congrArg f hxy
  have he : g ≫ f = Model.presheaf.map (homOfLE (Model.basicOpen_le r)).op :=
    (Model.presheaf.map_comp (homOfLE hWU).op (homOfLE hw).op).symm
  exact (congrArg (fun t : Γ(Model, U) ⟶ Γ(Model, V) => t x) he).symm.trans
    (hh.trans (congrArg (fun t : Γ(Model, U) ⟶ Γ(Model, V) => t y) he))

/-- Integral fractions have unique chartwise lifts once the original base
denominators remain regular on that chart. -/
theorem chart_lift_of_regular {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (hR : AwayIntegrallyClosed R)
    (hreg : ∀ b : nonZeroDivisors A, algebraMap A R b ∈ nonZeroDivisors R)
    (z : FractionRing A) (hz : IsIntegral A z)
    (a : A) (b : nonZeroDivisors A)
    (hab : z * algebraMap A (FractionRing A) b = algebraMap A (FractionRing A) a) :
    ∃! c : R, c * algebraMap A R b = algebraMap A R a := by
  let S := FractionRing R
  letI : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have hu (t : nonZeroDivisors A) : IsUnit (algebraMap A S t) :=
    IsLocalization.map_units S (⟨algebraMap A R t, hreg t⟩ : nonZeroDivisors R)
  let f : FractionRing A →ₐ[A] S :=
    ⟨IsLocalization.lift hu, IsLocalization.lift_eq hu⟩
  have hmap := RingHom.IsIntegralElem.map hz f.toRingHom
  have heq : f.toRingHom.comp (algebraMap A (FractionRing A)) = algebraMap A S :=
    RingHom.ext f.commutes
  rw [heq] at hmap
  have hf : IsIntegral R (f z) :=
    RingHom.IsIntegralElem.of_comp (f := algebraMap A R) (g := algebraMap R S) hmap
  obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_iff.mp
    (hR.isIntegrallyClosedIn S (nonZeroDivisors R) le_rfl)).2 hf
  have he : c * algebraMap A R b = algebraMap A R a := by
    apply IsFractionRing.injective R S
    rw [map_mul, hc]
    have h := congrArg f hab
    simpa only [map_mul, AlgHom.commutes, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] using h
  refine ⟨c, he, fun d hd => ?_⟩
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff_right.mp (hreg b)) _ (by rw [sub_mul, hd, he, sub_self])

def restrictGlobal (U : Model.Opens) : Γ(Model, ⊤) ⟶ Γ(Model, U) :=
  Model.presheaf.map (homOfLE le_top).op

private theorem restrictGlobal_comp {U V : Model.Opens} (h : V ≤ U) :
    restrictGlobal U ≫ Model.presheaf.map (homOfLE h).op = restrictGlobal V := by
  rw [restrictGlobal, ← Functor.map_comp]
  rfl

/-- Compatible chartwise division by a denominator regular on the actual
intersections gives a global section of the exceptional model. -/
theorem glue_chart_division (a b : Γ(Model, ⊤))
    (hb : ∀ i j, IsRegular (restrictGlobal (chartOpen i ⊓ chartOpen j) b))
    (h : ∀ i, ∃ c : Γ(Model, chartOpen i), c * restrictGlobal (chartOpen i) b =
        restrictGlobal (chartOpen i) a) :
    ∃ c : Γ(Model, ⊤), c * b = a := by
  choose c hc using h
  have compat : TopCat.Presheaf.IsCompatible Model.presheaf chartOpen c := by
    intro i j
    let W := chartOpen i ⊓ chartOpen j
    let f := Model.presheaf.map (homOfLE (inf_le_left : W ≤ chartOpen i)).op
    let g := Model.presheaf.map (homOfLE (inf_le_right : W ≤ chartOpen j)).op
    change f (c i) = g (c j)
    apply (hb i j).right
    have hleft := congrArg f (hc i)
    have hright := congrArg g (hc j)
    simp only [map_mul, ← CommRingCat.comp_apply] at hleft hright
    have ef : restrictGlobal (chartOpen i) ≫ f = restrictGlobal W :=
      restrictGlobal_comp inf_le_left
    have eg : restrictGlobal (chartOpen j) ≫ g = restrictGlobal W :=
      restrictGlobal_comp inf_le_right
    rw [ef] at hleft
    rw [eg] at hright
    exact hleft.trans hright.symm
  have hcover := chartOpen_iSup
  obtain ⟨x, hx, -⟩ := Model.sheaf.existsUnique_gluing' chartOpen ⊤
    (fun _ => homOfLE le_top) hcover.ge c compat
  let z : Γ(Model, ⊤) := x
  refine ⟨z, Model.IsSheaf.section_ext fun p _ => ?_⟩
  obtain ⟨i, y, rfl⟩ := OriginalExceptionalFinal.chart_cover p
  refine ⟨chartOpen i, le_top, ⟨y, trivial, rfl⟩, ?_⟩
  change restrictGlobal (chartOpen i) (z * b) = restrictGlobal (chartOpen i) a
  rw [map_mul, show restrictGlobal (chartOpen i) z = c i from hx i, hc i]

end OriginalExceptionalIntegralCharts
end
end E11Paper1

module

public import E11Paper1.OriginalExceptionalIntegralCharts

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 75000

namespace OriginalExceptionalIntegralLift

open OriginalExceptionalFinal (Model toQuadraticSpec)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalExceptionalLaurentComparison (torusToExceptional)
open OriginalExceptionalFractionOpen (Target)
open OriginalExceptionalFractionModel (model_isPullback toCommonTarget sectionRestriction)
open OriginalExceptionalLaurentTarget (projection)
open OriginalExceptionalIntegralCharts (chartOpen chartOpen_awayIntegrallyClosed
  chart_lift_of_regular glue_chart_division commonOpen_schemeDominant restrictGlobal)
open OriginalFinalNormalizationCharts (Base Source targetSections targetOpen ChartRing)
open OriginalExceptionalLaurentLocalization (sectionEmbedding sectionEmbedding_injective)

private abbrev LaurentSpec := Spec (CommRingCat.of OriginalSectorGraphEmbeddings.Common)
private abbrev TargetSpec := Spec (CommRingCat.of Target)
private abbrev inc := OriginalExceptionalFractionModel.inclusion

private def torusMap (k : Fin 4) : LaurentSpec ⟶ Model :=
  torusToExceptional k ≫ (commonOpen k).ι

private def toTarget (k : Fin 4) : LaurentSpec ⟶ TargetSpec := torusMap k ≫ toQuadraticSpec

private theorem toTarget_eq (k : Fin 4) : toTarget k = projection k ≫ inc k := by
  rw [toTarget, torusMap, projection, Category.assoc, Category.assoc,
    OriginalExceptionalFractionModel.toCommonTarget_over_target]

private instance toTarget_flat (k : Fin 4) : Flat (toTarget k) := by
  letI : IsLocalization.Away (OriginalExceptionalFractionOpen.denominator k)
      (OriginalExceptionalFractionOpen.Common k) := OriginalExceptionalFractionOpen.isLocalization k
  letI : IsOpenImmersion (inc k) :=
    IsOpenImmersion.of_isLocalization (OriginalExceptionalFractionOpen.denominator k)
  rw [toTarget_eq]
  infer_instance

private theorem torusMap_app_injective (k : Fin 4) (U : Model.Opens) :
    Function.Injective ((torusMap k).app U) := by
  letI : IsAffine (OriginalExceptionalFractionModel.commonTarget k) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))))
  letI : IsAffineHom (inc k) := isAffineHom_of_isAffine _
  letI : QuasiCompact (inc k) := inferInstance
  letI : QuasiCompact (commonOpen k).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (model_isPullback k) inferInstance
  letI : IsSchemeTheoreticallyDominant (commonOpen k).ι := commonOpen_schemeDominant k
  letI : QuasiCompact (torusToExceptional k) := (OriginalExceptionalLaurentInjective.overlap_dominance k).1
  letI : IsSchemeTheoreticallyDominant (torusToExceptional k) :=
    (OriginalExceptionalLaurentInjective.overlap_dominance k).2
  unfold torusMap
  exact Scheme.Hom.app_injective _ U

private theorem appLE_regular_of_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f]
    {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : V ≤ f ⁻¹ᵁ U)
    (a : Γ(Y, U)) (ha : a ∈ nonZeroDivisors Γ(Y, U)) :
    IsRegular (f.appLE U V hV a) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  apply X.IsSheaf.section_ext
  intro p hp
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hp V.isOpen
  refine ⟨W, hWV, hpW, ?_⟩
  let ρ := X.presheaf.map (homOfLE hWV).op
  let φ := f.appLE U W (hWV.trans hV)
  have hφ : f.appLE U V hV ≫ ρ = φ := f.appLE_map hV (homOfLE hWV).op
  letI : Algebra Γ(Y, U) Γ(X, W) := φ.hom.toAlgebra
  haveI : Module.Flat Γ(Y, U) Γ(X, W) :=
    RingHom.flat_algebraMap_iff.mp (f.flat_appLE hU hW (hWV.trans hV))
  have hreg : IsLeftRegular (φ a) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, W)) ha
  apply hreg
  have hρ := congrArg ρ h
  simp only [map_mul, ← CommRingCat.comp_apply] at hρ
  rwa [hφ] at hρ

def modelSectionIso : Source none ≅ Γ(Model, ⊤) :=
  OriginalFinalLaurentSections.sectorSections none

def baseToModel : Base none ⟶ Γ(Model, ⊤) :=
  OriginalFinalGlobalGlue.toGlobalQuadratic.app (targetOpen none) ≫ modelSectionIso.hom

private def baseSpecIso : Base none ≅ Γ(TargetSpec, ⊤) :=
  (targetSections none).symm ≪≫ (Scheme.ΓSpecIso (CommRingCat.of Target)).symm

private theorem baseToModel_over_torus (k : Fin 4) :
    baseToModel ≫ (torusMap k).appTop = baseSpecIso.hom ≫ (toTarget k).appTop := by
  let e := targetSections none
  apply (cancel_epi e.hom).mp
  let s := OriginalFinalGlobalGlue.toGlobalQuadratic.app (targetOpen none)
  let m := modelSectionIso.hom
  let w := (commonOpen k).ι.appTop
  let b := (torusToExceptional k).appTop
  let f := CommRingCat.ofHom (OriginalExceptionalFractionOpen.toCommon k)
  let v := Scheme.ΓSpecIso (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))
  let a := (toCommonTarget k).appTop
  have h := congrArg (fun n => n ≫ b) (OriginalExceptionalFractionModel.sectionRestriction_over_target k)
  change (e.hom ≫ s ≫ m ≫ w) ≫ b = (f ≫ v.inv ≫ a) ≫ b at h
  have ht : (torusMap k).appTop = w ≫ b := Scheme.Hom.comp_appTop _ _
  have hbase : e.hom ≫ baseToModel ≫ (torusMap k).appTop = (f ≫ v.inv ≫ a) ≫ b := by
    change e.hom ≫ (s ≫ m) ≫ (torusMap k).appTop = _
    rw [ht]
    have h₁ : e.hom ≫ (s ≫ m) ≫ w ≫ b = e.hom ≫ s ≫ m ≫ w ≫ b :=
      congrArg (fun n => e.hom ≫ n) (Category.assoc s m (w ≫ b))
    have h₂ : (e.hom ≫ s ≫ m ≫ w) ≫ b = e.hom ≫ s ≫ m ≫ w ≫ b := by
      rw [Category.assoc e.hom, Category.assoc s, Category.assoc m]
    exact h₁.trans (h₂.symm.trans h)
  rw [hbase]
  let u := Scheme.ΓSpecIso (CommRingCat.of Target)
  let d := (toTarget k).appTop
  have he : e.hom ≫ baseSpecIso.hom = u.inv := e.hom_inv_id_assoc u.inv
  have hd : d = (Spec.map f).appTop ≫ a ≫ b := by
    unfold d
    rw [toTarget_eq, Scheme.Hom.comp_appTop, projection, Scheme.Hom.comp_appTop] <;> rfl
  have h₁ : (f ≫ v.inv ≫ a) ≫ b = u.inv ≫ (Spec.map f).appTop ≫ a ≫ b :=
    (Category.assoc f (v.inv ≫ a) b).trans
      ((congrArg (fun n => f ≫ n) (Category.assoc v.inv a b)).trans
        ((Category.assoc f v.inv (a ≫ b)).symm.trans
          ((congrArg (fun n => n ≫ a ≫ b) (Scheme.ΓSpecIso_inv_naturality f)).trans
            (Category.assoc u.inv (Spec.map f).appTop (a ≫ b)))))
  have h₂ : e.hom ≫ baseSpecIso.hom ≫ d = u.inv ≫ d :=
    (Category.assoc e.hom baseSpecIso.hom d).symm.trans (congrArg (fun m => m ≫ d) he)
  exact h₁.trans ((congrArg (fun m => u.inv ≫ m) hd.symm).trans h₂.symm)

private theorem baseToOpen_over_torus (k : Fin 4) (U : Model.Opens) :
    baseToModel ≫ restrictGlobal U ≫ (torusMap k).app U =
      baseSpecIso.hom ≫ (toTarget k).appLE ⊤ ((torusMap k) ⁻¹ᵁ U) (by simp) := by
  let t := torusMap k
  let V := t ⁻¹ᵁ U
  let r : Γ(LaurentSpec, t ⁻¹ᵁ ⊤) ⟶ Γ(LaurentSpec, V) :=
    LaurentSpec.presheaf.map (homOfLE (show V ≤ t ⁻¹ᵁ ⊤ by simp [V])).op
  let tTop := t.app ⊤
  let qTop : Γ(TargetSpec, ⊤) ⟶ Γ(LaurentSpec, t ⁻¹ᵁ ⊤) := (toTarget k).app ⊤
  have hn : restrictGlobal U ≫ t.app U = tTop ≫ r := by
    change Model.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ t.app U = _
    rw [← Scheme.Hom.appLE_eq_app t, Scheme.Hom.map_appLE] <;> rfl
  have h := baseToModel_over_torus k
  change baseToModel ≫ tTop = baseSpecIso.hom ≫ qTop at h
  change baseToModel ≫ restrictGlobal U ≫ t.app U = baseSpecIso.hom ≫ (qTop ≫ r)
  calc
    _ = baseToModel ≫ tTop ≫ r := congrArg (fun n => baseToModel ≫ n) hn
    _ = (baseToModel ≫ tTop) ≫ r := (Category.assoc baseToModel tTop r).symm
    _ = (baseSpecIso.hom ≫ qTop) ≫ r := congrArg (fun n => n ≫ r) h
    _ = baseSpecIso.hom ≫ qTop ≫ r := Category.assoc baseSpecIso.hom qTop r

/-- Every regular denominator on the original exceptional base stays
regular after restriction to any open of the exceptional model. -/
theorem base_regular_on_open (U : Model.Opens) (b : nonZeroDivisors (Base none)) :
    IsRegular ((baseToModel ≫ restrictGlobal U) b) := by
  let k : Fin 4 := 0
  let t := torusMap k
  let x := baseSpecIso.hom (b : Base none)
  have hx : x ∈ nonZeroDivisors Γ(TargetSpec, ⊤) := by
    let e := baseSpecIso.commRingCatIsoToRingEquiv
    change e (b : Base none) ∈ nonZeroDivisors Γ(TargetSpec, ⊤)
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨b, b.property, rfl⟩
  apply isRegular_of_injective_ringHom (t.app U).hom (torusMap_app_injective k U)
  change IsRegular (((baseToModel ≫ restrictGlobal U) ≫ t.app U) b)
  rw [Category.assoc, baseToOpen_over_torus]
  exact appLE_regular_of_flat (toTarget k) (isAffineOpen_top _) (by simp) x hx

/-- Every integral fraction over the original exceptional base lifts to
a global section, under the actual R186 embedding. -/
theorem integral_fraction_lifts (k : Fin 4) (z : FractionRing (Base none))
    (hz : IsIntegral (Base none) z) : z ∈ Set.range (sectionEmbedding k) := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Base none)) z
  have hcharts (i : Fin 16) :
      ∃ c : Γ(Model, chartOpen i), c * restrictGlobal (chartOpen i) (baseToModel b) =
        restrictGlobal (chartOpen i) (baseToModel a) := by
    letI : Algebra (Base none) Γ(Model, chartOpen i) := (baseToModel ≫ restrictGlobal (chartOpen i)).hom.toAlgebra
    exact (chart_lift_of_regular (chartOpen_awayIntegrallyClosed i)
      (fun d => (base_regular_on_open (chartOpen i) d).mem_nonZeroDivisors) z hz a b hab).exists
  obtain ⟨v, hv⟩ := glue_chart_division (baseToModel a) (baseToModel b)
    (fun i j => base_regular_on_open (chartOpen i ⊓ chartOpen j) b) hcharts
  obtain ⟨u, rfl⟩ := (ConcreteCategory.bijective_of_isIso modelSectionIso.hom).surjective v
  have he : u * algebraMap (Base none) (Source none) b = algebraMap (Base none) (Source none) a := by
    apply (ConcreteCategory.bijective_of_isIso modelSectionIso.hom).injective
    rw [map_mul]
    exact hv
  refine ⟨u, ?_⟩
  have hm := congrArg (sectionEmbedding k) he
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at hm
  exact (IsLocalization.map_units (FractionRing (Base none)) b).mul_left_inj.mp (hm.trans hab.symm)

/-- The exceptional chart of relative normalization is the integral closure
in the original total fraction ring. -/
def absoluteSections :=
  OriginalFinalNormalizationCharts.absoluteSections none (sectionEmbedding 0)
    (sectionEmbedding_injective 0) (integral_fraction_lifts 0)

theorem absoluteSections_over_base :
    OriginalFinalRelativeNormalization.toQuadratic.app (targetOpen none) ≫ absoluteSections.hom =
      CommRingCat.ofHom (algebraMap (Base none) (integralClosure (Base none) (FractionRing (Base none)))) :=
  OriginalFinalNormalizationCharts.absoluteSections_over_base none (sectionEmbedding 0)
    (sectionEmbedding_injective 0) (integral_fraction_lifts 0)

end OriginalExceptionalIntegralLift
end
end E11Paper1

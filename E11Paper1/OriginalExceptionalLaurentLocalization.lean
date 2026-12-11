module

public import E11Paper1.OriginalExceptionalLaurentTarget
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

namespace OriginalExceptionalLaurentLocalization

open OriginalFinalNormalizationCharts (ChartRing chart specIso)
open OriginalExceptionalFractionModel (commonTarget inclusion)
open OriginalExceptionalCommonRoot (Coefficients rightHom)
open OriginalExceptionalLaurentTarget (projection overlapToLaurent)
open OriginalSmoothLaurentReverse (toQuotient)

abbrev neigh (k : Fin 4) := originalExceptionalNeighbor k
abbrev Overlap (k : Fin 4) := OriginalExceptionalFractionOpen.Common k
abbrev Laurent := OriginalSectorGraphEmbeddings.Common
abbrev pr := originalPencilGlobalQuadraticProjection

def coeff (k : Fin 4) : commonTarget k ⟶ Spec (CommRingCat.of (Coefficients k)) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of
    (X ^ 2 - C (OriginalExceptionalCommonRoot.leftHom k (originalPencilOpenParameter 0)))))

theorem exceptional_projection :
    chart none ≫ pr =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0)))) ≫
        originalPencilGlobalGraphOpen 0 := by
  let a := originalPencilGlobalFamilyParameter
  let b := bZeroIncidenceSquareParameter
  let g := originalPencilGlobalGraphOpen 0
  change originalReducedExceptionalQuadraticIso.hom ≫
    (pullback.snd g (pullback.fst a b) ≫ pullback.fst a b) = _
  let p := polynomialParameterValueHom (originalPencilOpenComplexHom 0) (originalPencilOpenParameter 0)
  let u := Spec.map (CommRingCat.ofHom p)
  let e := (originalPencilQuadratic_isPullback 0).isoPullback
  let c : pullback u b ≅ pullback (g ≫ a) b :=
    pullback.congrHom (originalPencilGlobalGraphOpen_over_complex_parameter 0).symm rfl
  let d := pullbackRightPullbackFstIso a b g
  have hc : c.hom ≫ pullback.fst (g ≫ a) b = pullback.fst u b := by
    unfold c
    erw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  change (e ≪≫ c ≪≫ d.symm).hom ≫
    (pullback.snd g (pullback.fst a b) ≫ pullback.fst a b) = _
  calc
    _ = e.hom ≫ c.hom ≫ d.inv ≫ pullback.snd g (pullback.fst a b) ≫ pullback.fst a b := by
      let m := pullback.snd g (pullback.fst a b) ≫ pullback.fst a b
      change (e.hom ≫ (c.hom ≫ d.inv)) ≫ m = _
      exact (Category.assoc e.hom (c.hom ≫ d.inv) m).trans
        (congrArg (fun n => e.hom ≫ n) (Category.assoc c.hom d.inv m))
    _ = e.hom ≫ c.hom ≫ pullback.fst (g ≫ a) b ≫ g :=
      congrArg (fun m => e.hom ≫ c.hom ≫ m) (pullbackRightPullbackFstIso_inv_snd_fst a b g)
    _ = e.hom ≫ pullback.fst u b ≫ g :=
      congrArg (fun m => e.hom ≫ m) ((Category.assoc c.hom (pullback.fst (g ≫ a) b) g).symm.trans
        (congrArg (fun m => m ≫ g) hc))
    _ = _ := (originalPencilQuadratic_isPullback 0).isoPullback_hom_fst_assoc g

def underlyingSmooth (k : Fin 4) : commonTarget k ⟶ OriginalPencilSchemeChart (neigh k).succ :=
  coeff k ≫ Spec.map (CommRingCat.ofHom (rightHom k)) ≫ originalPencilOpenGraphSpec (neigh k).succ

theorem underlyingSmooth_over_pencil (k : Fin 4) :
    underlyingSmooth k ≫ originalPencilGlobalFamilyChart (neigh k).succ =
      (inclusion k ≫ chart none) ≫ pr := by
  have h := (quadraticEquation_isPullback
    (OriginalExceptionalCommonRoot.leftHom k) (originalPencilOpenParameter 0)).w
  change coeff k ≫ OriginalExceptionalCommonPrincipalOpen.toBase k =
      inclusion k ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of
        (X ^ 2 - C (originalPencilOpenParameter 0)))) at h
  let a := coeff k
  let b := Spec.map (CommRingCat.ofHom (rightHom k))
  let c : Spec (CommRingCat.of (OriginalPencilOpenCoefficients
      (OriginalExceptionalCartier.neighbor k))) ⟶ OriginalPencilSchemeChart (neigh k).succ :=
    originalPencilOpenGraphSpec (neigh k).succ
  let d := originalPencilGlobalFamilyChart (neigh k).succ
  let g := originalPencilGlobalGraphOpen 0
  let q := Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (originalPencilOpenParameter 0))))
  change (a ≫ b ≫ c) ≫ d = _
  calc
    _ = a ≫ b ≫ c ≫ d := (Category.assoc a (b ≫ c) d).trans
      (congrArg (fun m => a ≫ m) (Category.assoc b c d))
    _ = a ≫ (OriginalExceptionalCommonPrincipalOpen.toBase k ≫ g) :=
      congrArg (fun m => a ≫ m) (OriginalCrossedWholeTriangles.graph_glued k).symm
    _ = (a ≫ OriginalExceptionalCommonPrincipalOpen.toBase k) ≫ g :=
      (Category.assoc _ _ _).symm
    _ = (inclusion k ≫ q) ≫ g := congrArg (fun m => m ≫ g) h
    _ = inclusion k ≫ chart none ≫ pr :=
      (Category.assoc _ _ _).trans (congrArg (fun m => inclusion k ≫ m) exceptional_projection.symm)
    _ = _ := (Category.assoc _ _ _).symm

/-- The exceptional quadratic overlap maps to the actual neighboring smooth
chart over the original global quadratic pencil. -/
def toSmooth (k : Fin 4) : commonTarget k ⟶ Spec (ChartRing (some (neigh k))) :=
  pullback.lift (underlyingSmooth k) (inclusion k ≫ chart none)
    (underlyingSmooth_over_pencil k) ≫ (specIso (some (neigh k))).inv

@[reassoc] theorem toSmooth_over_pencil (k : Fin 4) :
    toSmooth k ≫ chart (some (neigh k)) = inclusion k ≫ chart none := by
  let i : OriginalReducedCoverIndex := some (neigh k)
  let p : commonTarget k ⟶ OriginalReducedQuadraticChart i :=
    pullback.lift (underlyingSmooth k) (inclusion k ≫ chart none)
      (underlyingSmooth_over_pencil k)
  let e := specIso i
  let c := originalReducedQuadraticChartι i
  change (p ≫ e.inv) ≫ (e.hom ≫ c) = _
  calc
    _ = p ≫ e.inv ≫ e.hom ≫ c := Category.assoc _ _ _
    _ = p ≫ c := congrArg (fun m => p ≫ m) (e.inv_hom_id_assoc c)
    _ = _ := pullback.lift_snd _ _ _

private instance toSmooth_open (k : Fin 4) : IsOpenImmersion (toSmooth k) := by
  letI : IsLocalization.Away (OriginalExceptionalFractionOpen.denominator k)
      (Overlap k) := OriginalExceptionalFractionOpen.isLocalization k
  have hInclusion : IsOpenImmersion (inclusion k) :=
    IsOpenImmersion.of_isLocalization (OriginalExceptionalFractionOpen.denominator k)
  have hChart (i : OriginalReducedCoverIndex) : IsOpenImmersion (chart i) := by
    unfold OriginalFinalNormalizationCharts.chart
    infer_instance
  have hComp : IsOpenImmersion (inclusion k ≫ chart none) :=
    @IsOpenImmersion.comp _ _ _ (inclusion k) (chart none) hInclusion (hChart none)
  exact @IsOpenImmersion.of_comp _ _ _ (toSmooth k) (chart (some (neigh k)))
    (hChart _) ((toSmooth_over_pencil k).symm ▸ hComp)

theorem projection_toSmooth (k : Fin 4) :
    projection k ≫ toSmooth k = Spec.map (CommRingCat.ofHom (toQuotient (neigh k))) := by
  apply (cancel_mono (chart (some (neigh k)))).mp
  rw [Category.assoc, toSmooth_over_pencil, OriginalExceptionalLaurentTarget.projection_over_pencil]

def smoothRingHom (k : Fin 4) : ChartRing (some (neigh k)) →+* Overlap k :=
  (Spec.preimage (toSmooth k)).hom

/-- The smooth denominator pulled back to the actual exceptional overlap. -/
def denominator (k : Fin 4) : Overlap k :=
  smoothRingHom k (OriginalSmoothTargetDenominator.denominator (neigh k))

theorem denominator_regular (k : Fin 4) : IsRegular (denominator k) := by
  letI := (smoothRingHom k).toAlgebra
  have hf : (Spec.preimage (toSmooth k)).hom.Flat := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mp
    let f : Spec (CommRingCat.of (Overlap k)) ⟶ Spec (ChartRing (some (neigh k))) := toSmooth k
    have hf : IsOpenImmersion f := toSmooth_open k
    have hFlat : Flat f := inferInstance
    exact (Spec.map_preimage f).symm ▸ hFlat
  haveI : Module.Flat (ChartRing (some (neigh k))) (Overlap k) :=
    RingHom.flat_algebraMap_iff.mp hf
  have h := (OriginalSmoothTargetDenominator.denominator_regular (neigh k)).mem_nonZeroDivisors
  apply isLeftRegular_iff_isRegular.mp
  exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Overlap k) h

theorem projection_range (k : Fin 4) :
    Set.range (projection k) =
      (PrimeSpectrum.basicOpen (denominator k) : Set (PrimeSpectrum (Overlap k))) := by
  have h (x : commonTarget k) : x ∈ Set.range (projection k) ↔
      toSmooth k x ∈ Set.range (Spec.map (CommRingCat.ofHom (toQuotient (neigh k)))) := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, (congrArg (fun f => f y) (projection_toSmooth k)).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, (toSmooth k).isOpenEmbedding.injective ?_⟩
      change (projection k ≫ toSmooth k) y = _
      rwa [projection_toSmooth]
  ext x
  rw [h, OriginalExceptionalLaurentTarget.smooth_range]
  have hs : toSmooth k = Spec.map (Spec.preimage (toSmooth k)) := (Spec.map_preimage _).symm
  change toSmooth k x ∈ PrimeSpectrum.basicOpen _ ↔ _
  rw [hs]
  rfl

private def localizationIso (k : Fin 4) :
    Spec (CommRingCat.of Laurent) ≅ LocalizationAwaySpec (Overlap k) (denominator k) := by
  let p : Spec (CommRingCat.of Laurent) ⟶ Spec (CommRingCat.of (Overlap k)) := projection k
  let q := localizationAwaySpecι (Overlap k) (denominator k)
  letI : IsOpenImmersion p := OriginalExceptionalLaurentTarget.projection_open k
  letI : IsOpenImmersion q := localizationAwaySpecι_isOpenImmersion (Overlap k) (denominator k)
  exact IsOpenImmersion.isoOfRangeEq p q
    ((projection_range k).trans (range_localizationAwaySpecι (denominator k)).symm)

instance (k : Fin 4) : Algebra (Overlap k) Laurent := (overlapToLaurent k).toAlgebra

/-- The actual Laurent restriction is localization at a regular element
of the exceptional quadratic overlap. -/
theorem isLocalization (k : Fin 4) : IsLocalization.Away (denominator k) Laurent := by
  let p : Spec (CommRingCat.of Laurent) ⟶ Spec (CommRingCat.of (Overlap k)) := projection k
  let q := localizationAwaySpecι (Overlap k) (denominator k)
  have hp : IsOpenImmersion p := OriginalExceptionalLaurentTarget.projection_open k
  have hq : IsOpenImmersion q := localizationAwaySpecι_isOpenImmersion (Overlap k) (denominator k)
  let e := ((Scheme.Spec.preimageIso (localizationIso k)).unop).commRingCatIsoToRingEquiv
  have he : CommRingCat.ofHom (e.toRingHom.comp
      (algebraMap (Overlap k) (Localization.Away (denominator k)))) =
      CommRingCat.ofHom (overlapToLaurent k) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, OriginalExceptionalLaurentTarget.projection_eq_Spec_map]
    change Spec.map (Spec.preimage (localizationIso k).hom) ≫ q = p
    rw [Spec.map_preimage]
    exact @IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ p q hp hq
      ((projection_range k).trans (range_localizationAwaySpecι (denominator k)).symm)
  let a : Localization.Away (denominator k) ≃ₐ[Overlap k] Laurent :=
    { e with commutes' := fun x => congrArg (fun f => f x) he }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (denominator k)) a

open OriginalFinalNormalizationCharts (Base Source targetSections targetOpen)
open OriginalExceptionalFractionOpen (Target toCommon)

local instance overlapFractionsAlgebra (k : Fin 4) :
    Algebra (Overlap k) (FractionRing Target) :=
  (OriginalExceptionalFractionOpen.toFractions k).toRingHom.toAlgebra

private theorem overlap_regular_maps_to_unit (k : Fin 4) (x : Overlap k)
    (hx : x ∈ nonZeroDivisors (Overlap k)) :
    IsUnit (OriginalExceptionalFractionOpen.toFractions k x) := by
  let M := Submonoid.powers (OriginalExceptionalFractionOpen.denominator k)
  letI := OriginalExceptionalFractionOpen.isLocalization k
  have hM : M ≤ nonZeroDivisors Target :=
    Submonoid.powers_le.mpr (OriginalExceptionalFractionOpen.denominator_regular k).mem_nonZeroDivisors
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj M x
  have hi : Function.Injective (toCommon k) := IsLocalization.injective (Overlap k) hM
  change x * toCommon k b = toCommon k a at hb
  have hu : IsUnit (toCommon k b) := IsLocalization.map_units (Overlap k) b
  have ha : a ∈ nonZeroDivisors Target := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro z hz
    apply hi
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff_right.mp hx)
    apply hu.mul_left_inj.mp
    calc
      (toCommon k z * x) * toCommon k b = toCommon k z * (x * toCommon k b) := mul_assoc _ _ _
      _ = 0 := by rw [hb, ← map_mul, hz, map_zero]
      _ = 0 * toCommon k b := (zero_mul _).symm
  have h : OriginalExceptionalFractionOpen.toFractions k x *
      algebraMap Target (FractionRing Target) b = algebraMap Target (FractionRing Target) a := by
    have hc := congrArg (OriginalExceptionalFractionOpen.toFractions k) hb
    simp only [map_mul] at hc
    exact (by
      change OriginalExceptionalFractionOpen.toFractions k x *
        OriginalExceptionalFractionOpen.toFractions k (algebraMap Target (Overlap k) b) =
          OriginalExceptionalFractionOpen.toFractions k (algebraMap Target (Overlap k) a) at hc
      rwa [AlgHom.commutes, AlgHom.commutes] at hc)
  exact isUnit_of_mul_isUnit_left (h.symm ▸ (IsLocalization.map_units (FractionRing Target)
    (⟨a, ha⟩ : nonZeroDivisors Target)))

private theorem powers_regular (k : Fin 4) :
    Submonoid.powers (denominator k) ≤ nonZeroDivisors (Overlap k) :=
  Submonoid.powers_le.mpr (denominator_regular k).mem_nonZeroDivisors

theorem fractions_units (k : Fin 4) (x : Submonoid.powers (denominator k)) :
    IsUnit (algebraMap (Overlap k) (FractionRing Target) x) := by
  exact overlap_regular_maps_to_unit k x (powers_regular k x.property)

def laurentToFractions (k : Fin 4) : Laurent →+* FractionRing Target :=
  letI := isLocalization k
  IsLocalization.lift (fractions_units k)

private theorem laurentToFractions_on_overlap (k : Fin 4) (x : Overlap k) :
    laurentToFractions k (overlapToLaurent k x) = OriginalExceptionalFractionOpen.toFractions k x := by
  letI := isLocalization k
  exact IsLocalization.lift_eq (fractions_units k) x

private theorem laurentToFractions_injective (k : Fin 4) : Function.Injective (laurentToFractions k) := by
  letI := isLocalization k
  unfold laurentToFractions
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact ⟨fun h => congrArg (algebraMap (Overlap k) (FractionRing Target))
    (IsLocalization.injective Laurent (powers_regular k) h),
    fun h => congrArg (algebraMap (Overlap k) Laurent) (OriginalExceptionalFractionOpen.toFractions_injective k h)⟩

def fractionSections : FractionRing Target ≃+* FractionRing (Base none) :=
  IsFractionRing.ringEquivOfRingEquiv
    (show Target ≃+* Base none from (targetSections none).commRingCatIsoToRingEquiv)

def toBaseFractions (k : Fin 4) : Laurent →+* FractionRing (Base none) :=
  fractionSections.toRingHom.comp (laurentToFractions k)

theorem toBaseFractions_on_overlap (k : Fin 4) (x : Overlap k) :
    toBaseFractions k (overlapToLaurent k x) = OriginalExceptionalFractionOpen.toBaseFractions k x := by
  change fractionSections (laurentToFractions k (overlapToLaurent k x)) = _
  rw [laurentToFractions_on_overlap]
  rfl

/-- The exceptional source sections embed over the actual original base
into its total fraction ring, via any of the four Laurent comparisons. -/
def sectionEmbedding (k : Fin 4) : Source none →ₐ[Base none] FractionRing (Base none) where
  toRingHom := (toBaseFractions k).comp (OriginalExceptionalLaurentComparison.sectionsToLaurent k).hom
  commutes' b := by
    let e := targetSections none
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective b
    have h := congrArg (fun f => f x)
      (OriginalExceptionalLaurentTarget.sectionsToLaurent_over_overlap k)
    change (OriginalExceptionalLaurentComparison.sectionsToLaurent k)
      (algebraMap (Base none) (Source none) (e.hom x)) = overlapToLaurent k (toCommon k x) at h
    change toBaseFractions k ((OriginalExceptionalLaurentComparison.sectionsToLaurent k)
      (algebraMap (Base none) (Source none) (e.hom x))) = _
    rw [h, toBaseFractions_on_overlap]
    exact OriginalExceptionalFractionOpen.toBaseFractions_on_target k x

theorem sectionEmbedding_injective (k : Fin 4) : Function.Injective (sectionEmbedding k) :=
  fractionSections.injective.comp
    ((laurentToFractions_injective k).comp (OriginalExceptionalLaurentInjective.sectionsToLaurent_injective k))

/-- All four local comparisons give the same embedding of exceptional sections. -/
theorem sectionEmbedding_eq (k l : Fin 4) : sectionEmbedding k = sectionEmbedding l := by
  ext x
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors (Base none)) (sectionEmbedding k x)
  have h : x * algebraMap (Base none) (Source none) (b : Base none) =
      algebraMap (Base none) (Source none) a := by
    apply sectionEmbedding_injective k
    rw [map_mul, AlgHom.commutes, AlgHom.commutes]
    exact hb
  have hl := congrArg (sectionEmbedding l) h
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at hl
  exact (IsLocalization.map_units (FractionRing (Base none)) b).mul_left_inj.mp (hb.trans hl.symm)

end OriginalExceptionalLaurentLocalization
end
end E11Paper1

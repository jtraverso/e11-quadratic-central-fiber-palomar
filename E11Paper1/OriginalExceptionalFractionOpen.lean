module

public import E11Paper1.OriginalFinalNormalizationCharts
public import E11Paper1.QuadraticRootDivisor
public import E11Paper1.OriginalExceptionalCommonRootOpen

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option profiler true

namespace OriginalExceptionalFractionOpen
open OriginalExceptionalCommonPrincipalOpen (gamma gammaBase toBase base_range)
open OriginalExceptionalCommonRoot (Coefficients leftHom)

abbrev Target := OriginalPencilQuadraticAlgebra 0
abbrev q := originalPencilOpenParameter 0
abbrev Common (k : Fin 4) := QuadraticEquationAlgebra (leftHom k q)

def denominator (k : Fin 4) : Target := AdjoinRoot.of (X^2 - C q) (gammaBase k)

def toCommon (k : Fin 4) : Target →+* Common k := quadraticEquationBaseChangeHom (leftHom k) q

@[simp] theorem toCommon_root (k : Fin 4) :
    toCommon k (originalPencilQuadraticRoot 0) = AdjoinRoot.root _ :=
  quadraticEquationBaseChangeHom_root (leftHom k) q

private theorem gamma_regular (k : Fin 4) : IsRegular (gamma k) := by
  let f := originalPencilToTorus 0
  have hf : Function.Injective f := AddMonoidAlgebra.mapDomain_injective Subtype.val_injective
  let m : GlobalLatticePoint := (originalPencilDualGenerator 0 k).val
  have hu : IsUnit (f (gamma k)) := by
    rw [show f (gamma k) = AddMonoidAlgebra.single m (1 : ℂ) from
      originalPencilToTorus_single 0 (originalPencilDualGenerator 0 k) 1]
    refine ⟨⟨AddMonoidAlgebra.single m 1, AddMonoidAlgebra.single (-m) 1, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
      rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
      rfl
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  apply hf
  apply hu.mul_right_inj.mp
  simpa only [map_mul] using congrArg f hab

private theorem gammaBase_regular (k : Fin 4) : IsRegular (gammaBase k) := by
  apply isLeftRegular_iff_isRegular.mp
  have h : gammaBase k ∈ nonZeroDivisors (OriginalPencilOpenCoefficients 0) := IsLocalization.map_nonZeroDivisors_le
    (Submonoid.powers (originalPencilSparseSection 0)) (OriginalPencilOpenCoefficients 0)
    ⟨gamma k, (gamma_regular k).mem_nonZeroDivisors, rfl⟩
  intro a b hab
  change gammaBase k * a = gammaBase k * b at hab
  apply sub_eq_zero.mp
  exact (mem_nonZeroDivisors_iff.mp h).1 (a - b) (by rw [mul_sub, hab, sub_self])

theorem denominator_regular (k : Fin 4) : IsRegular (denominator k) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  change denominator k * x = denominator k * y at hxy
  obtain ⟨b, c, hbc⟩ := quadraticEquation_exists_linear q (x - y)
  let of : OriginalPencilOpenCoefficients 0 →+* Target := AdjoinRoot.of (X ^ 2 - C q)
  let root : Target := AdjoinRoot.root (X ^ 2 - C q)
  have hz : denominator k * (x - y) = 0 := (mul_sub _ _ _).trans (sub_eq_zero.mpr hxy)
  have h : of (gammaBase k * b) + of (gammaBase k * c) * root = 0 := by
    calc
      _ = of (gammaBase k) * of b + of (gammaBase k) * (of c * root) :=
        congrArg₂ (· + ·) (map_mul of _ _)
          ((congrArg (· * root) (map_mul of _ _)).trans (mul_assoc _ _ _))
      _ = of (gammaBase k) * (of b + of c * root) := (mul_add _ _ _).symm
      _ = denominator k * (x - y) := congrArg (fun z => of (gammaBase k) * z) hbc.symm
      _ = 0 := hz
  obtain ⟨hb, hc⟩ := quadraticEquation_linear_eq_zero q (gammaBase k * b) (gammaBase k * c) h
  have hb' : b = 0 := (gammaBase_regular k).left (hb.trans (mul_zero (gammaBase k)).symm)
  have hc' : c = 0 := (gammaBase_regular k).left (hc.trans (mul_zero (gammaBase k)).symm)
  have hb0 : of b = 0 := (congrArg of hb').trans (map_zero of)
  have hc0 : of c = 0 := (congrArg of hc').trans (map_zero of)
  apply sub_eq_zero.mp
  exact hbc.trans ((congrArg₂ (· + ·) hb0 (congrArg (· * root) hc0)).trans
    ((congrArg (0 + ·) (zero_mul root)).trans (zero_add 0)))

abbrev toSpec (k : Fin 4) : Spec (CommRingCat.of (Common k)) ⟶ Spec (CommRingCat.of Target) :=
  Spec.map (CommRingCat.ofHom (toCommon k))

private theorem common_pullback (k : Fin 4) :
    IsPullback (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C (leftHom k q)))))
      (toSpec k) (toBase k) (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C q)))) :=
  quadraticEquation_isPullback (leftHom k) q

instance toSpec_open (k : Fin 4) : IsOpenImmersion (toSpec k) :=
  MorphismProperty.of_isPullback (common_pullback k) inferInstance

theorem toSpec_range (k : Fin 4) :
    Set.range (toSpec k) = (PrimeSpectrum.basicOpen (denominator k) : Set (PrimeSpectrum Target)) := by
  rw [schemePullback_range_snd (common_pullback k), base_range]
  exact congrArg SetLike.coe (PrimeSpectrum.comap_basicOpen
    (AdjoinRoot.of (X^2 - C q)) (gammaBase k))

attribute [local instance] localizationAwaySpecι_isOpenImmersion

def specIso (k : Fin 4) : Spec (CommRingCat.of (Common k)) ≅
    Spec (CommRingCat.of (Localization.Away (denominator k))) :=
  IsOpenImmersion.isoOfRangeEq (toSpec k) (localizationAwaySpecι Target (denominator k))
    ((toSpec_range k).trans (range_localizationAwaySpecι (denominator k)).symm)

/-- The common quadratic equation on each original exceptional overlap is a
principal localization of the actual unlocalized quadratic target. -/
def equiv (k : Fin 4) : Localization.Away (denominator k) ≃+* Common k :=
  ((Scheme.Spec.preimageIso (specIso k)).unop).commRingCatIsoToRingEquiv

theorem equiv_on_target (k : Fin 4) :
    (equiv k).toRingHom.comp (algebraMap Target (Localization.Away (denominator k))) = toCommon k := by
  have h := IsOpenImmersion.isoOfRangeEq_hom_fac (toSpec k) (localizationAwaySpecι Target (denominator k))
    ((toSpec_range k).trans (range_localizationAwaySpecι (denominator k)).symm)
  suffices hh : CommRingCat.ofHom
      ((equiv k).toRingHom.comp (algebraMap Target (Localization.Away (denominator k)))) =
      CommRingCat.ofHom (toCommon k) from congrArg CommRingCat.Hom.hom hh
  apply Spec.map_injective
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  change Spec.map (Spec.preimage (specIso k).hom) ≫ localizationAwaySpecι Target (denominator k) = _
  rw [Spec.map_preimage]
  exact h

instance (k : Fin 4) : Algebra Target (Common k) := (toCommon k).toAlgebra

theorem isLocalization (k : Fin 4) : IsLocalization.Away (denominator k) (Common k) := by
  let e : Localization.Away (denominator k) ≃ₐ[Target] Common k :=
    { equiv k with
      commutes' := fun x => congrArg (fun f : Target →+* Common k => f x) (equiv_on_target k) }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (denominator k)) e

theorem powers_regular (k : Fin 4) : Submonoid.powers (denominator k) ≤ nonZeroDivisors Target :=
  Submonoid.powers_le.mpr (denominator_regular k).mem_nonZeroDivisors

/-- The actual quadratic overlap embeds in the fraction ring of the
exceptional target, with its original root unchanged. -/
def toFractions (k : Fin 4) : Common k →ₐ[Target] FractionRing Target := by
  letI := isLocalization k
  let h : ∀ x : Submonoid.powers (denominator k), IsUnit (algebraMap Target (FractionRing Target) x) :=
    fun x => IsLocalization.map_units _ (⟨x, powers_regular k x.property⟩ : nonZeroDivisors Target)
  exact ⟨IsLocalization.lift h, IsLocalization.lift_eq h⟩

theorem toFractions_injective (k : Fin 4) : Function.Injective (toFractions k) := by
  letI := isLocalization k
  change Function.Injective (IsLocalization.lift (M := Submonoid.powers (denominator k)) _ :
    Common k →+* FractionRing Target)
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact ⟨fun h => congrArg (algebraMap Target (FractionRing Target))
    (IsLocalization.injective (Common k) (powers_regular k) h),
    fun h => congrArg (algebraMap Target (Common k)) (IsFractionRing.injective _ _ h)⟩

theorem toFractions_root (k : Fin 4) :
    toFractions k (AdjoinRoot.root (X^2 - C (leftHom k q))) =
      algebraMap Target (FractionRing Target) (originalPencilQuadraticRoot 0) := by
  rw [← toCommon_root k]
  exact (toFractions k).commutes _

open OriginalFinalNormalizationCharts (Base targetSections)

def sectionEquiv : Target ≃+* Base none :=
  (targetSections none).commRingCatIsoToRingEquiv

def fractionSections : FractionRing Target ≃+* FractionRing (Base none) :=
  IsFractionRing.ringEquivOfRingEquiv sectionEquiv

/-- The comparison with the total fraction ring of the actual exceptional
base sections, using the section isomorphism of the original cover. -/
def toBaseFractions (k : Fin 4) : Common k →+* FractionRing (Base none) :=
  fractionSections.toRingHom.comp (toFractions k).toRingHom

theorem toBaseFractions_injective (k : Fin 4) : Function.Injective (toBaseFractions k) :=
  fractionSections.injective.comp (toFractions_injective k)

theorem toBaseFractions_on_target (k : Fin 4) (x : Target) :
    toBaseFractions k (toCommon k x) = algebraMap (Base none) (FractionRing (Base none)) (sectionEquiv x) := by
  change fractionSections (toFractions k (algebraMap Target (Common k) x)) = _
  rw [AlgHom.commutes]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap sectionEquiv x

theorem toBaseFractions_root (k : Fin 4) :
    toBaseFractions k (AdjoinRoot.root (X^2 - C (leftHom k q))) =
      algebraMap (Base none) (FractionRing (Base none)) (sectionEquiv (originalPencilQuadraticRoot 0)) := by
  rw [← toCommon_root k]
  exact toBaseFractions_on_target k _


end OriginalExceptionalFractionOpen
end
end E11Paper1

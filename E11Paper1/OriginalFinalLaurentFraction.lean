module

public import E11Paper1.OriginalFinalLaurentSections

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1100000

namespace OriginalFinalLaurentFraction
open OriginalFinalNormalizationCharts (Base Source targetOpen)
open OriginalFinalLaurentSections (smoothSections smoothSections_injective)
open OriginalSectorGraphEmbeddings (Common)

instance (i : Fin 10) : Algebra (Base (some i)) Common :=
  ((OriginalFinalGlobalGlue.toGlobalQuadratic.app (targetOpen (some i))) ≫
    smoothSections i).hom.toAlgebra

def smoothAlgHom (i : Fin 10) : Source (some i) →ₐ[Base (some i)] Common where
  toRingHom := (smoothSections i).hom
  commutes' _ := rfl

/-- Once the common Laurent ring is identified as a regular localization of
the actual target, the section embedding extends to its total fraction ring. -/
def toFractions (i : Fin 10) (M : Submonoid (Base (some i)))
    (hm : M ≤ nonZeroDivisors (Base (some i))) [IsLocalization M Common] :
    Common →ₐ[Base (some i)] FractionRing (Base (some i)) :=
  let h : ∀ x : M, IsUnit (algebraMap (Base (some i)) (FractionRing (Base (some i))) x) :=
    fun x => IsLocalization.map_units _ (⟨x, hm x.property⟩ : nonZeroDivisors (Base (some i)))
  ⟨IsLocalization.lift (M := M) h, IsLocalization.lift_eq h⟩

theorem toFractions_injective (i : Fin 10) (M : Submonoid (Base (some i)))
    (hm : M ≤ nonZeroDivisors (Base (some i))) [IsLocalization M Common] :
    Function.Injective (toFractions i M hm) := by
  change Function.Injective (IsLocalization.lift (M := M) _ : Common →+* FractionRing (Base (some i)))
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact ⟨fun h => congrArg (algebraMap _ _) (IsLocalization.injective Common hm h),
    fun h => congrArg (algebraMap _ Common) (IsFractionRing.injective _ _ h)⟩

def sectionEmbedding (i : Fin 10) (M : Submonoid (Base (some i)))
    (hm : M ≤ nonZeroDivisors (Base (some i))) [IsLocalization M Common] :
    Source (some i) →ₐ[Base (some i)] FractionRing (Base (some i)) :=
  (toFractions i M hm).comp (smoothAlgHom i)

theorem sectionEmbedding_injective (i : Fin 10) (M : Submonoid (Base (some i)))
    (hm : M ≤ nonZeroDivisors (Base (some i))) [IsLocalization M Common] :
    Function.Injective (sectionEmbedding i M hm) :=
  (toFractions_injective i M hm).comp (smoothSections_injective i)

end OriginalFinalLaurentFraction
end
end E11Paper1

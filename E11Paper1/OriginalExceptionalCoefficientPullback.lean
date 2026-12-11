module

public import E11Paper1.OriginalExceptionalActualCommonBase

@[expose] public section

/-! The fixed exceptional normalized face is the actual coefficient-only
pullback of its intrinsic toric face. The quadratic coordinate is eliminated
by its genuine Cartesian base-change square, without changing the source. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalCoefficientPullback
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace
  OriginalExceptionalActualDescent OriginalExceptionalActualCommonBase
  OriginalExceptionalActualCartierUnit

abbrev coefficientHom := (algebraMap C0 U0).comp OriginalExceptionalFinal.coefficientHom

def rawProjection (k f : Fin 4) := pullback.fst (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap

def oldCoefficient : Spec (CommRingCat.of U0) ⟶ Spec (CommRingCat.of (OriginalPencilConeAlgebra 0)) :=
  Spec.map (CommRingCat.ofHom ((algebraMap C0 U0).comp (algebraMap (OriginalPencilConeAlgebra 0) C0)))

theorem even_isPullback (k f : Fin 4) : IsPullback (rawProjection k f) (coverProjection k f)
    (normalizedToEquation k f ≫ Spec.map (CommRingCat.ofHom (algebraMap (E11EvenBaseAlgebra ℂ) _)))
    (Spec.map (CommRingCat.ofHom coefficientHom)) := by
  have h := (IsPullback.of_hasPullback (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap).paste_vert
    (quadraticEquation_isPullback coefficientHom (e11BaseQuarticMonomial ℂ)).flip
  change IsPullback (rawProjection k f)
    (pullback.snd (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap ≫ equationCoverCoefficients) _ _ at h
  rw [← coverProjection_eq] at h
  exact h

theorem even_to_original : Spec.map (CommRingCat.ofHom coefficientHom) ≫
    (Scheme.Spec.mapIso originalE11ConeAlgebraEquiv.toRingEquiv.toCommRingCatIso.op).hom = oldCoefficient := by
  change Spec.map (CommRingCat.ofHom coefficientHom) ≫ Spec.map (CommRingCat.ofHom originalE11ConeAlgebraEquiv.toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  change algebraMap C0 U0 (algebraMap _ C0 (originalE11ConeAlgebraEquiv.symm (originalE11ConeAlgebraEquiv a))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem original_isPullback (k f : Fin 4) : IsPullback (rawProjection k f) (coverProjection k f)
    (Spec.map (CommRingCat.ofHom (toricCoefficient k f))) oldCoefficient := by
  apply (even_isPullback k f).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Scheme.Spec.mapIso originalE11ConeAlgebraEquiv.toRingEquiv.toCommRingCatIso.op)
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc]
    change normalizedToEquation k f ≫ Spec.map (CommRingCat.ofHom (algebraMap (E11EvenBaseAlgebra ℂ) _)) ≫
      Spec.map (CommRingCat.ofHom originalE11ConeAlgebraEquiv.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact actual_coefficient_triangle k f
  · simpa only [Iso.refl_hom, Category.id_comp] using even_to_original

def commonCoefficient (k : Fin 4) := OriginalExceptionalCommonRootOpen.coverMap k ≫ oldCoefficient

/-- Exact Cartesian presentation over the SAME common root cover D(k). -/
theorem common_isPullback (k f : Fin 4) : IsPullback (rawProjection k f) (commonCoverProjection k f)
    (Spec.map (CommRingCat.ofHom (toricCoefficient k f))) (commonCoefficient k) := by
  have h := (commonBase_isPullback k f).flip.paste_horiz (original_isPullback k f)
  simpa only [Category.id_comp, commonCoefficient] using h

def commonCoefficientIso (k f : Fin 4) : NormalizedCoveredFace k f ≅
    pullback (Spec.map (CommRingCat.ofHom (toricCoefficient k f))) (commonCoefficient k) :=
  (common_isPullback k f).isoPullback

@[reassoc] theorem commonCoefficientIso_raw (k f : Fin 4) : (commonCoefficientIso k f).hom ≫ pullback.fst _ _ =
    rawProjection k f := (common_isPullback k f).isoPullback_hom_fst
@[reassoc] theorem commonCoefficientIso_coefficient (k f : Fin 4) : (commonCoefficientIso k f).hom ≫ pullback.snd _ _ =
    commonCoverProjection k f := (common_isPullback k f).isoPullback_hom_snd

end OriginalExceptionalCoefficientPullback
end
end E11Paper1

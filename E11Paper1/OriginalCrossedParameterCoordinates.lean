module

public import E11Paper1.OriginalExceptionalSmoothCoveredComparison

@[expose] public section

/-! Exact root and Cartier coordinates for the actual CROSS-MODEL map.
The original root is compared as an element, including its unit factor. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalCrossedParameterCoordinates
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace
  OriginalExceptionalActualCartierUnit OriginalCommonFaceCoefficientCharacters
  OriginalCommonFaceCoefficientSquares OriginalSmoothFaceNormalization
abbrev N (k f : Fin 4) := OriginalSmoothNormalizedCoefficientPullback.Ring k f
abbrev Q := QuadraticEquationAlgebra (e11BaseQuarticMonomial ℂ)

def localCharacter (k f : Fin 4) (m : E11OriginalLocalDualSemigroup) : exceptionalDual k f :=
  (globalFaceEquiv k f).symm (e11ExceptionalCharacterInFace (exceptionalIndex k f) boundaryFace m)

def equationHom (k f : Fin 4) : Q →+* FaceRing k f :=
  (actualRingIso k f).toRingHom.comp ((localizationHom k f).comp
    ((e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f)).comp
      (e11OriginalLocalConeEquationEquiv ℂ).symm.toRingHom))

theorem equationHom_spec (k f : Fin 4) : Spec.map (CommRingCat.ofHom (equationHom k f)) = normalizedToEquation k f := by
  unfold normalizedToEquation faceToEquation e11ExceptionalChartEquationMap
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone]
  simp only [e11ExceptionalSubdivisionMap_chart_assoc]
  change _ = Spec.map (CommRingCat.ofHom (actualRingIso k f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (localizationHom k f)) ≫
    Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f))) ≫
    Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv ℂ).symm.toRingHom)
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem local_single (k f : Fin 4) (m : E11OriginalLocalDualSemigroup) (c : ℂ) :
    actualRingIso k f (localizationHom k f (e11ExceptionalSubdivisionCoordinateHom ℂ
      (exceptionalIndex k f) (AddMonoidAlgebra.single m c))) = AddMonoidAlgebra.single (localCharacter k f m) c := by
  rw [localizationHom, actualRingIso, RingEquiv.trans_apply]
  exact (congrArg (fun q => (AddMonoidAlgebra.domCongr ℂ ℂ (globalFaceEquiv k f).symm).toRingEquiv q)
    (e11ExceptionalSubdivisionCoordinateHom_face_normalForm ℂ (exceptionalIndex k f) boundaryFace m c)).trans
      (AddMonoidAlgebra.domCongr_single (R := ℂ) (globalFaceEquiv k f).symm _ c)

theorem equationHom_root (k f : Fin 4) : equationHom k f (AdjoinRoot.root _) =
    AddMonoidAlgebra.single (localCharacter k f e11OriginalLocalHeightCharacter) 1 := by
  change actualRingIso k f (localizationHom k f (e11ExceptionalSubdivisionCoordinateHom ℂ (exceptionalIndex k f)
    ((e11OriginalLocalConeEquationEquiv ℂ).symm (AdjoinRoot.root _)))) = _
  rw [← e11OriginalLocalConeEquationEquiv_baseMonomial, AlgEquiv.symm_apply_apply]
  exact local_single k f e11OriginalLocalHeightCharacter 1

theorem height_split (k f : Fin 4) : faceEquiv k f (localCharacter k f e11OriginalLocalHeightCharacter) =
    faceCharacter f 4 + smoothCharacter k f (OriginalExceptionalCartier.halfExponent k) := by
  apply Subtype.ext
  change characterEquiv k (e11LocalToGlobalCharacter.symm
    (e11LocalToGlobalCharacter e11OriginalLocalHeightCharacter.val)) = _
  rw [AddEquiv.symm_apply_apply]
  change characterEquiv k (fun _ => 1) = spCharS + characterEquiv k
    (exceptionalCoefficientMatrix.mulVec (originalPencilDualGenerator 0 k).val)
  rw [height_character, cartier_character]
  rfl

theorem coefficient_square (k f : Fin 4) :
    (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f).comp (smoothHom k f) =
      (OriginalSmoothNormalizedCoefficientPullback.coefficient k f).comp (scalar k) := by
  have h := (smooth_isPullback k f).w
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem scalar_root (k : Fin 4) : scalar k (OriginalExceptionalCartier.rootUnit k : OriginalExceptionalCommonRoot.Face k) =
    algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k) (OriginalExceptionalCommonRoot.eta k : _) := rfl

theorem fromRaw_single (k f : Fin 4) (m : sparseDual f) :
    OriginalSmoothNormalizedCoefficientPullback.fromRaw k f (AddMonoidAlgebra.single m 1) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single m (1 : D k)) := by
  change MonoidPolynomialCoefficientBaseChange.fromSource _ _ (AddMonoidAlgebra.single m 1) = _
  rw [MonoidPolynomialCoefficientBaseChange.fromSource_single, map_one]
  rfl

theorem original_height (k f : Fin 4) : OriginalSmoothNormalizedCoefficientPullback.fromRaw k f
    (faceRingIso k f (equationHom k f (AdjoinRoot.root _))) =
      Ideal.Quotient.mk _ (monomial k f 4) *
        OriginalSmoothNormalizedCoefficientPullback.coefficient k f
          (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k) (OriginalExceptionalCommonRoot.eta k : _)) := by
  rw [equationHom_root, faceRingIso_single, height_split]
  have hm : AddMonoidAlgebra.single (faceCharacter f 4 + smoothCharacter k f (OriginalExceptionalCartier.halfExponent k)) (1 : ℂ) =
      AddMonoidAlgebra.single (faceCharacter f 4) 1 * AddMonoidAlgebra.single (smoothCharacter k f (OriginalExceptionalCartier.halfExponent k)) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hm, map_mul]
  congr 1
  · exact fromRaw_single k f (faceCharacter f 4)
  · have h := RingHom.congr_fun (coefficient_square k f)
      (OriginalExceptionalCartier.rootUnit k : OriginalExceptionalCommonRoot.Face k)
    change OriginalSmoothNormalizedCoefficientPullback.fromRaw k f
      (smoothHom k f (AddMonoidAlgebra.single (OriginalExceptionalCartier.halfExponent k) 1)) = _ at h
    rw [smoothHom_single, RingHom.comp_apply, scalar_root] at h
    exact h

theorem delta_root (k : Fin 4) : (delta k : D k) =
    algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k) (OriginalExceptionalCommonRoot.eta k : _) *
      AdjoinRoot.root (quadraticUnitPolynomial (OriginalExceptionalCommonRoot.leftUnit k)) := by
  change OriginalExceptionalCommonRoot.unitCoverEquiv k (AdjoinRoot.root _) = _
  exact OriginalExceptionalCommonRoot.unitCover_root k

end OriginalCrossedParameterCoordinates
end
end E11Paper1

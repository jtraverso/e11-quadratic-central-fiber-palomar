module

public import E11Paper1.OriginalMixedActualBranch
public import E11Paper1.OriginalMixedCoveredFace

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

namespace OriginalMixedCoveredUnits
open OriginalMixedActualBranch (eval eval_spec)
open OriginalExceptionalActualFace (NormalizedCoveredFace)
open OriginalExceptionalActualDescent (coverProjection)
open OriginalExceptionalActualCommonBase (commonCoverProjection commonCoverProjection_fac U0)
open OriginalExceptionalCoveredWholeFaceCover (coefficientProjection normalized_coefficient)
open OriginalExceptionalCoefficientPullback (rawProjection commonCoefficient oldCoefficient common_isPullback)

private abbrev A := OriginalPencilConeAlgebra 0
private abbrev C0 := OriginalPencilOpenCoefficients 0

theorem eta_eval {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f) :
    eval (u ≫ commonCoverProjection k f)
      (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (OriginalSmoothFaceNormalization.D k)
        (OriginalExceptionalCommonRoot.eta k : OriginalExceptionalCommonRoot.Coefficients k)) =
    eval (u ≫ rawProjection k f) (OriginalExceptionalActualCartierUnit.gammaUnit k f :
      OriginalExceptionalActualCartierUnit.FaceRing k f) := by
  let γ := OriginalExceptionalCommonPrincipalOpen.gamma k
  let d := algebraMap C0 U0 (algebraMap A C0 γ)
  have he : OriginalExceptionalCommonRootOpen.coverHom k d =
      algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (OriginalSmoothFaceNormalization.D k)
        (OriginalExceptionalCommonRoot.eta k : OriginalExceptionalCommonRoot.Coefficients k) := by
    unfold d OriginalExceptionalCommonRootOpen.coverHom
    rw [QuadraticUnitCoefficientChange.coefficient, OriginalExceptionalCommonRoot.leftHom_coefficient]
    unfold γ OriginalExceptionalCommonPrincipalOpen.gamma
    rw [OriginalExceptionalCartier.rootUnit_original_coordinate]
    rfl
  have hr : OriginalExceptionalActualCartierUnit.toricCoefficient k f γ =
      (OriginalExceptionalActualCartierUnit.gammaUnit k f : OriginalExceptionalActualCartierUnit.FaceRing k f) := by
    unfold γ OriginalExceptionalCommonPrincipalOpen.gamma
    rw [OriginalExceptionalActualCartierUnit.toricCoefficient_single]
    rfl
  let γ₀ : A →+* U0 := (algebraMap C0 U0).comp (algebraMap A C0)
  have h := (common_isPullback k f).w
  calc
    _ = eval (u ≫ commonCoverProjection k f) (OriginalExceptionalCommonRootOpen.coverHom k (γ₀ γ)) := by
      rw [show γ₀ γ = d from rfl, he]
    _ = eval (u ≫ (commonCoverProjection k f ≫ commonCoefficient k)) γ := by
      change _ = eval (u ≫ commonCoverProjection k f ≫
        Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRootOpen.coverHom k)) ≫
        Spec.map (CommRingCat.ofHom γ₀)) γ
      rw [← Category.assoc (commonCoverProjection k f), ← Category.assoc u, ← Category.assoc u,
        eval_spec, RingHom.comp_apply, eval_spec]
      rfl
    _ = _ := by
      rw [← h, ← Category.assoc, eval_spec, RingHom.comp_apply, hr]

theorem root_eval {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f) :
    eval (u ≫ commonCoverProjection k f)
      (quadraticUnitCoverRootUnit (OriginalExceptionalCommonRoot.leftUnit k) : OriginalSmoothFaceNormalization.D k) =
    eval (u ≫ coverProjection k f)
      (quadraticUnitCoverRootUnit (originalPencilQuadraticUnit 0) : U0) := by
  change eval (u ≫ commonCoverProjection k f)
      (AdjoinRoot.root (quadraticUnitPolynomial (OriginalExceptionalCommonRoot.leftUnit k))) =
    eval (u ≫ coverProjection k f) (AdjoinRoot.root (quadraticUnitPolynomial (originalPencilQuadraticUnit 0)))
  rw [← OriginalExceptionalCommonRootOpen.coverHom_root, ← RingHom.comp_apply, ← eval_spec]
  change eval ((u ≫ commonCoverProjection k f) ≫ OriginalExceptionalCommonRootOpen.coverMap k) _ = _
  rw [Category.assoc, commonCoverProjection_fac]

theorem delta_eval {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f) :
    eval (u ≫ commonCoverProjection k f) (OriginalSmoothFaceNormalization.delta k : OriginalSmoothFaceNormalization.D k) =
      eval (u ≫ rawProjection k f) (OriginalExceptionalActualCartierUnit.gammaUnit k f :
        OriginalExceptionalActualCartierUnit.FaceRing k f) *
      eval (u ≫ coverProjection k f) (quadraticUnitCoverRootUnit (originalPencilQuadraticUnit 0) : U0) := by
  rw [OriginalMixedSignedCharacters.delta_from_original, Units.val_mul, map_mul]
  exact congrArg₂ (· * ·) (eta_eval k f u) (root_eval k f u)

open OriginalMixedCoveredFace (CoveredFace coveredLeft coveredRight)

theorem root_projection_agreement (a f b g : Fin 4) :
    coveredLeft a f b g ≫ coverProjection a f = coveredRight a f b g ≫ coverProjection b g := by
  rw [← normalized_coefficient a f, ← normalized_coefficient b g, ← Category.assoc, ← Category.assoc,
    OriginalMixedCoveredFace.coveredLeft_whole, OriginalMixedCoveredFace.coveredRight_whole]

theorem common_root_agreement (a f b g : Fin 4) :
    eval (coveredLeft a f b g ≫ commonCoverProjection a f)
      (quadraticUnitCoverRootUnit (OriginalExceptionalCommonRoot.leftUnit a) : OriginalSmoothFaceNormalization.D a) =
    eval (coveredRight a f b g ≫ commonCoverProjection b g)
      (quadraticUnitCoverRootUnit (OriginalExceptionalCommonRoot.leftUnit b) : OriginalSmoothFaceNormalization.D b) := by
  rw [root_eval, root_eval, root_projection_agreement]

end OriginalMixedCoveredUnits
end
end E11Paper1


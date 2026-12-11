module

public import E11Paper1.OriginalExceptionalFaceLattice
public import E11Paper1.QuadraticSemilinearInvolution

@[expose] public section

/-! Actual common B-unit coefficients and their canonical root-cover changes.
The four Cartier roots are monomials, and the original unnormalized quadratic
parameter is equal on both sides. No final-source transition is assumed. -/
namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalCommonRoot
open OriginalExceptionalCartier

abbrev Face (k : Fin 4) := OriginalPencilCommonFaceAlgebra 0 (neighbor k)
def rightB (k : Fin 4) : Face k :=
  originalPencilCommonFaceRight 0 (neighbor k) (originalPencilSparseSection (neighbor k))
def leftB (k : Fin 4) : Face k :=
  originalPencilCommonFaceLeft 0 (neighbor k) (originalPencilSparseSection 0)
abbrev Coefficients (k : Fin 4) := Localization.Away (rightB k)
def eta (k : Fin 4) : (Coefficients k)ˣ :=
  (rootUnit k).map (algebraMap (Face k) (Coefficients k)).toMonoidHom
def rightBUnit (k : Fin 4) : (Coefficients k)ˣ := rawAwayCoefficientUnit (rightB k)
def leftBUnit (k : Fin 4) : (Coefficients k)ˣ := eta k ^ 2 * rightBUnit k

theorem leftBUnit_val (k : Fin 4) : (leftBUnit k : Coefficients k) =
    algebraMap (Face k) (Coefficients k) (leftB k) := by
  change (eta k : Coefficients k) ^ 2 * algebraMap (Face k) (Coefficients k) (rightB k) = _
  rw [leftB, sparse_transition_square, map_mul, map_pow]
  rfl

def leftHom (k : Fin 4) : OriginalPencilOpenCoefficients 0 →+* Coefficients k :=
  IsLocalization.Away.lift (originalPencilSparseSection 0)
    (show IsUnit (((algebraMap (Face k) (Coefficients k)).comp
      (originalPencilCommonFaceLeft 0 (neighbor k))) (originalPencilSparseSection 0)) from
        (leftBUnit_val k) ▸ (leftBUnit k).isUnit)

def rightHom (k : Fin 4) : OriginalPencilOpenCoefficients (neighbor k) →+* Coefficients k :=
  IsLocalization.Away.lift (originalPencilSparseSection (neighbor k))
    (show IsUnit (((algebraMap (Face k) (Coefficients k)).comp
      (originalPencilCommonFaceRight 0 (neighbor k))) (originalPencilSparseSection (neighbor k))) from
        (rightBUnit k).isUnit)

theorem leftHom_coefficient (k : Fin 4) (a : OriginalPencilConeAlgebra 0) :
    leftHom k (algebraMap _ (OriginalPencilOpenCoefficients 0) a) =
      algebraMap (Face k) (Coefficients k) (originalPencilCommonFaceLeft 0 (neighbor k) a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem rightHom_coefficient (k : Fin 4) (a : OriginalPencilConeAlgebra (neighbor k)) :
    rightHom k (algebraMap _ (OriginalPencilOpenCoefficients (neighbor k)) a) =
      algebraMap (Face k) (Coefficients k) (originalPencilCommonFaceRight 0 (neighbor k) a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem leftHom_sparseUnit (k : Fin 4) :
    (rawAwayCoefficientUnit (originalPencilSparseSection 0)).map (leftHom k).toMonoidHom =
      leftBUnit k := by
  apply Units.ext
  change leftHom k (algebraMap _ (OriginalPencilOpenCoefficients 0) (originalPencilSparseSection 0)) = _
  rw [leftHom_coefficient]
  exact (leftBUnit_val k).symm

theorem rightHom_sparseUnit (k : Fin 4) :
    (rawAwayCoefficientUnit (originalPencilSparseSection (neighbor k))).map (rightHom k).toMonoidHom =
      rightBUnit k := by
  apply Units.ext
  change rightHom k (algebraMap _ (OriginalPencilOpenCoefficients (neighbor k))
    (originalPencilSparseSection (neighbor k))) = _
  rw [rightHom_coefficient]
  rfl

def leftUnit (k : Fin 4) : (Coefficients k)ˣ := -(leftBUnit k)⁻¹
def rightUnit (k : Fin 4) : (Coefficients k)ˣ := -(rightBUnit k)⁻¹

theorem leftUnit_original (k : Fin 4) :
    (originalPencilQuadraticUnit 0).map (leftHom k).toMonoidHom = leftUnit k := by
  have h : ((rawAwayCoefficientUnit (originalPencilSparseSection 0))⁻¹).map
      (leftHom k).toMonoidHom = (leftBUnit k)⁻¹ := by
    rw [map_inv, leftHom_sparseUnit]
  apply Units.ext
  change leftHom k (-(↑((rawAwayCoefficientUnit (originalPencilSparseSection 0))⁻¹) : OriginalPencilOpenCoefficients 0)) =
    -(↑((leftBUnit k)⁻¹) : Coefficients k)
  rw [map_neg]
  exact congrArg Neg.neg (congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) h)

theorem rightUnit_original (k : Fin 4) :
    (originalPencilQuadraticUnit (neighbor k)).map (rightHom k).toMonoidHom = rightUnit k := by
  have h : ((rawAwayCoefficientUnit (originalPencilSparseSection (neighbor k)))⁻¹).map
      (rightHom k).toMonoidHom = (rightBUnit k)⁻¹ := by
    rw [map_inv, rightHom_sparseUnit]
  apply Units.ext
  change rightHom k (-(↑((rawAwayCoefficientUnit (originalPencilSparseSection (neighbor k)))⁻¹) : OriginalPencilOpenCoefficients (neighbor k))) =
    -(↑((rightBUnit k)⁻¹) : Coefficients k)
  rw [map_neg]
  exact congrArg Neg.neg (congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) h)

theorem unit_transition (k : Fin 4) : eta k ^ 2 * leftUnit k = rightUnit k := by
  have h : eta k ^ 2 * (eta k ^ 2 * rightBUnit k)⁻¹ = (rightBUnit k)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_comm (eta k ^ 2) ((rightBUnit k)⁻¹),
      mul_assoc, mul_inv_cancel, mul_one]
  apply Units.ext
  change (eta k : Coefficients k) ^ 2 * (-(↑((eta k ^ 2 * rightBUnit k)⁻¹) : Coefficients k)) =
    -(↑((rightBUnit k)⁻¹) : Coefficients k)
  have hv : (eta k : Coefficients k) ^ 2 * (↑((eta k ^ 2 * rightBUnit k)⁻¹) : Coefficients k) =
      (↑((rightBUnit k)⁻¹) : Coefficients k) :=
    congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) h
  linear_combination -hv

def leftCentral (k : Fin 4) : Coefficients k :=
  algebraMap (Face k) (Coefficients k)
    (originalPencilCommonFaceLeft 0 (neighbor k) (originalPencilCentralSection 0))
def rightCentral (k : Fin 4) : Coefficients k :=
  algebraMap (Face k) (Coefficients k)
    (originalPencilCommonFaceRight 0 (neighbor k) (originalPencilCentralSection (neighbor k)))

theorem central_transition (k : Fin 4) :
    (eta k : Coefficients k) ^ 2 * rightCentral k = leftCentral k := by
  rw [leftCentral, originalPencilCommonFaceTransition_central, ← rootUnit_square, map_mul]
  change (algebraMap (Face k) (Coefficients k) (rootUnit k : Face k)) ^ 2 * rightCentral k =
    algebraMap (Face k) (Coefficients k) ((rootUnit k : Face k) ^ 2) * rightCentral k
  rw [map_pow]

theorem original_parameter (k : Fin 4) :
    leftHom k (originalPencilOpenParameter 0) =
      rightHom k (originalPencilOpenParameter (neighbor k)) := by
  simp only [originalPencilOpenParameter, map_mul, originalPencilOpenCentral,
    leftHom_coefficient, rightHom_coefficient]
  have hl : leftHom k (originalPencilQuadraticUnit 0 : OriginalPencilOpenCoefficients 0) =
      (leftUnit k : Coefficients k) :=
    congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) (leftUnit_original k)
  have hr : rightHom k (originalPencilQuadraticUnit (neighbor k) : OriginalPencilOpenCoefficients (neighbor k)) =
      (rightUnit k : Coefficients k) :=
    congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) (rightUnit_original k)
  rw [hl, hr]
  change (leftUnit k : Coefficients k) * leftCentral k = (rightUnit k : Coefficients k) * rightCentral k
  rw [← central_transition]
  have h := congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) (unit_transition k)
  change (eta k : Coefficients k) ^ 2 * (leftUnit k : Coefficients k) = (rightUnit k : Coefficients k) at h
  rw [← h]
  ring

def normalizedTargetEquiv (k : Fin 4) :
    QuadraticEquationAlgebra (leftCentral k) ≃ₐ[Coefficients k]
      QuadraticEquationAlgebra (rightCentral k) :=
  quadraticEquationScaleEquiv (eta k) _ _ (central_transition k)

theorem normalizedTarget_root (k : Fin 4) :
    normalizedTargetEquiv k (AdjoinRoot.root _) =
      algebraMap (Coefficients k) _ (eta k : Coefficients k) * AdjoinRoot.root _ :=
  quadraticEquationScaleEquiv_root _ _ _ _

/-- The smooth root cover is compared to the existing exceptional root cover. -/
def unitCoverEquiv (k : Fin 4) : QuadraticUnitCover (rightUnit k) ≃ₐ[Coefficients k]
    QuadraticUnitCover (leftUnit k) :=
  quadraticEquationScaleEquiv (eta k) _ _ (by
    exact congrArg (fun u : (Coefficients k)ˣ => (u : Coefficients k)) (unit_transition k))

theorem unitCover_root (k : Fin 4) :
    unitCoverEquiv k (AdjoinRoot.root _) =
      algebraMap (Coefficients k) _ (eta k : Coefficients k) * AdjoinRoot.root _ :=
  quadraticEquationScaleEquiv_root _ _ _ _

theorem unitCover_deck (k : Fin 4) :
    (unitCoverEquiv k).toAlgHom.comp (quadraticUnitDeckEquiv (rightUnit k)).toAlgHom =
      (quadraticUnitDeckEquiv (leftUnit k)).toAlgHom.comp (unitCoverEquiv k).toAlgHom := by
  apply AdjoinRoot.algHom_ext
  change unitCoverEquiv k (quadraticUnitDeckEquiv _ (AdjoinRoot.root _)) =
    quadraticUnitDeckEquiv _ (unitCoverEquiv k (AdjoinRoot.root _))
  rw [quadraticUnitDeckEquiv_root, map_neg, unitCover_root, map_mul,
    AlgEquiv.commutes, quadraticUnitDeckEquiv_root]
  ring

end OriginalExceptionalCommonRoot
end
end E11Paper1

module

public import E11Paper1.OriginalExceptionalNeighborReduction

@[expose] public section

/-! Canonical monomial square roots of the ACTUAL Cartier transition units
on the four neighboring faces. No square root is chosen by existence. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
namespace OriginalExceptionalCartier

def neighbor (k : Fin 4) : Fin 11 := (originalExceptionalNeighbor k).succ

theorem half_pairing_zero (k : Fin 4) (v : GlobalVertex)
    (hv : v ∈ originalPencilCommonRays 0 (neighbor k)) :
    originalCharacterRayPairingHom v (originalPencilDualGenerator 0 k).val = 0 := by
  have h : ∀ k : Fin 4, ∀ v : GlobalVertex,
      v ∈ originalPencilCommonRays 0 (neighbor k) →
        originalCharacterRayPairingHom v (originalPencilDualGenerator 0 k).val = 0 := by
    decide +kernel
  exact h k v hv

theorem twice_half (k : Fin 4) :
    (originalPencilDualGenerator 0 k).val + (originalPencilDualGenerator 0 k).val =
      originalPencilCartierShift 0 - originalPencilCartierShift (neighbor k) := by
  fin_cases k <;> decide +kernel

def halfExponent (k : Fin 4) : originalPencilRayDualMonoid (originalPencilCommonRays 0 (neighbor k)) :=
  ⟨(originalPencilDualGenerator 0 k).val, fun v hv => by rw [half_pairing_zero k v hv]⟩

def negativeHalfExponent (k : Fin 4) : originalPencilRayDualMonoid (originalPencilCommonRays 0 (neighbor k)) :=
  ⟨-(originalPencilDualGenerator 0 k).val, fun v hv => by rw [map_neg, half_pairing_zero k v hv]; norm_num⟩

def rootUnit (k : Fin 4) : (OriginalPencilCommonFaceAlgebra 0 (neighbor k))ˣ where
  val := AddMonoidAlgebra.single (halfExponent k) 1
  inv := AddMonoidAlgebra.single (negativeHalfExponent k) 1
  val_inv := by
    have h : halfExponent k + negativeHalfExponent k = 0 := Subtype.ext (add_neg_cancel _)
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]
  inv_val := by
    have h : negativeHalfExponent k + halfExponent k = 0 := Subtype.ext (neg_add_cancel _)
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]

theorem rootUnit_square (k : Fin 4) :
    rootUnit k ^ 2 = originalPencilCommonFaceTransitionUnit 0 (neighbor k) := by
  apply Units.ext
  change (AddMonoidAlgebra.single (halfExponent k) (1 : ℂ)) ^ 2 =
    AddMonoidAlgebra.single (originalPencilCommonFaceUnitExponent 0 (neighbor k)) 1
  rw [pow_two, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  exact Subtype.ext (twice_half k)

theorem rootUnit_original_coordinate (k : Fin 4) :
    originalPencilCommonFaceLeft 0 (neighbor k)
      (AddMonoidAlgebra.single (originalPencilDualGenerator 0 k) 1) =
        (rootUnit k : OriginalPencilCommonFaceAlgebra 0 (neighbor k)) := by
  erw [originalPencilCommonFaceLeft, originalPencilRayFaceRestriction_single]
  rfl

theorem sparse_transition_square (k : Fin 4) :
    originalPencilCommonFaceLeft 0 (neighbor k) (originalPencilSparseSection 0) =
      (rootUnit k : OriginalPencilCommonFaceAlgebra 0 (neighbor k)) ^ 2 *
        originalPencilCommonFaceRight 0 (neighbor k) (originalPencilSparseSection (neighbor k)) := by
  rw [originalPencilCommonFaceTransition_sparse, ← rootUnit_square]
  rfl

end OriginalExceptionalCartier
end
end E11Paper1

module

public import E11Paper1.OriginalSmoothCoveredFaceNormalization

@[expose] public section

/-! The common root cover receives the ACTUAL smooth coefficient polynomial
ring through the original cone, its B-unit localization and the common face. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothActualCoefficientBase
open OriginalExceptionalCommonRoot OriginalSmoothFaceNormalization

def coneHom (k : Fin 4) : OriginalPencilConeAlgebra (OriginalExceptionalCartier.neighbor k) →+* D k :=
  (algebraMap (Coefficients k) (D k)).comp ((rightHom k).comp
    (algebraMap _ (OriginalPencilOpenCoefficients (OriginalExceptionalCartier.neighbor k))))

theorem coneHom_scalar (k : Fin 4) (c : ℂ) :
    coneHom k (algebraMap ℂ _ c) = algebraMap ℂ (D k) c := by
  change algebraMap (Coefficients k) (D k)
    (rightHom k (algebraMap _ _ (algebraMap ℂ _ c))) = _
  rw [rightHom_coefficient]
  change algebraMap (Coefficients k) (D k) (algebraMap (Face k) (Coefficients k)
    (originalPencilRayFaceRestriction _ _ _ (algebraMap ℂ _ c))) = _
  erw [originalPencilRayFaceRestriction_coeff]
  simp only [← IsScalarTower.algebraMap_apply]

def polynomialHom (k : Fin 4) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] D k where
  toRingHom := (coneHom k).comp (originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm.toRingHom
  commutes' c := by
    change coneHom k ((originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)).symm
      (algebraMap ℂ _ c)) = _
    rw [AlgEquiv.commutes]
    exact coneHom_scalar k c

theorem polynomialHom_sparse (k : Fin 4) :
    polynomialHom k (originalPencilSmoothSparsePolynomial (originalExceptionalNeighbor k)) = (bUnit k : D k) := by
  change coneHom k ((originalPencilSmoothCoefficientEquiv _).symm _) = _
  rw [← originalPencilSmoothCoefficientEquiv_sparse, AlgEquiv.symm_apply_apply]
  change algebraMap (Coefficients k) (D k)
    (rightHom k (algebraMap _ _ (originalPencilSparseSection (OriginalExceptionalCartier.neighbor k)))) = _
  rw [rightHom_coefficient]
  rfl

/-- On each of the four common original faces it is coordinate 3 that is
invertible. Its canonical inverse is the existing exceptional Cartier root. -/
theorem neighbor_pairing (k : Fin 4) :
    Matrix.mulVec (globalConeMatrix (originalPencilCone (OriginalExceptionalCartier.neighbor k))).transpose
      (-(originalPencilDualGenerator 0 k).val) = ![0,0,0,1] := by
  fin_cases k <;> decide +kernel

def neighborExponent (k : Fin 4) : OriginalPencilConeMonoid (OriginalExceptionalCartier.neighbor k) :=
  ⟨-(originalPencilDualGenerator 0 k).val, fun l => by
    rw [neighbor_pairing]
    fin_cases l <;> decide⟩

theorem neighbor_exponent (k : Fin 4) :
    originalPencilSmoothExponentEquiv (originalExceptionalNeighbor k) (neighborExponent k) = Finsupp.single 3 1 := by
  ext l
  apply Int.ofNat_inj.mp
  erw [originalPencilSmoothExponentEquiv_apply]
  change Matrix.mulVec (globalConeMatrix (originalPencilCone (OriginalExceptionalCartier.neighbor k))).transpose
    (-(originalPencilDualGenerator 0 k).val) l = _
  rw [neighbor_pairing]
  fin_cases l <;> simp

theorem neighbor_coefficient (k : Fin 4) :
    originalPencilSmoothCoefficientEquiv (originalExceptionalNeighbor k)
      (AddMonoidAlgebra.single (neighborExponent k) 1) = MvPolynomial.X 3 := by
  erw [originalPencilSmoothCoefficientEquiv_single, neighbor_exponent]
  rfl

def coordinateUnit (k : Fin 4) : (D k)ˣ :=
  ((eta k)⁻¹).map (algebraMap (Coefficients k) (D k)).toMonoidHom

theorem polynomialHom_X_three (k : Fin 4) :
    polynomialHom k (MvPolynomial.X 3) = (coordinateUnit k : D k) := by
  change coneHom k ((originalPencilSmoothCoefficientEquiv _).symm _) = _
  rw [← neighbor_coefficient, AlgEquiv.symm_apply_apply]
  change algebraMap (Coefficients k) (D k)
    (rightHom k (algebraMap _ _ (AddMonoidAlgebra.single (neighborExponent k) 1))) = _
  rw [rightHom_coefficient]
  change algebraMap (Coefficients k) (D k) (algebraMap (Face k) (Coefficients k)
    (originalPencilRayFaceRestriction _ _ _ (AddMonoidAlgebra.single (neighborExponent k) 1))) = _
  erw [originalPencilRayFaceRestriction_single]
  rfl

theorem coordinate_isUnit (k : Fin 4) : IsUnit (polynomialHom k (MvPolynomial.X 3)) := by
  rw [polynomialHom_X_three]
  exact (coordinateUnit k).isUnit

end OriginalSmoothActualCoefficientBase
end
end E11Paper1

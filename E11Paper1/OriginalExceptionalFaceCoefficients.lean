module

public import E11Paper1.OriginalExceptionalCommonRootCovers

@[expose] public section

/-! The normalized lattice bridge is the one induced by the ACTUAL original
coefficient homomorphism, not an abstract isomorphism of equal-rank lattices. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace OriginalExceptionalFaceCoefficients
open OriginalExceptionalFaceLattice

def actualCharacter (m : OriginalPencilConeMonoid 0) : E11OriginalLocalDualSemigroup :=
  e11OriginalLocalDualInvariantEquiv.symm
    (e11FreeInvariantExponentHom (originalE11ConeEvenEquiv m, 0))

theorem actual_coefficient_single (m : OriginalPencilConeMonoid 0) (a : ℂ) :
    e11QuadraticCoefficientToConeHom ℂ
      (originalE11ConeAlgebraEquiv (AddMonoidAlgebra.single m a)) =
      AddMonoidAlgebra.single (actualCharacter m) a := by
  exact (congrArg (e11QuadraticCoefficientToConeHom ℂ)
    (AddMonoidAlgebra.domCongr_single originalE11ConeEvenEquiv m a)).trans
      ((e11QuadraticCoefficientToConeHom_single ℂ (originalE11ConeEvenEquiv m) a).trans
        (e11OriginalLocalConeBinomialAlgebraEquiv_symm_monomial ℂ
          (originalE11ConeEvenEquiv m, 0) a))

theorem actualCharacter_value (m : OriginalPencilConeMonoid 0) :
    (actualCharacter m).val = exceptionalCoefficientMatrix.mulVec m.val := by
  have h0 := originalE11RayPairings_nonnegative m 0
  have h1 := originalE11RayPairings_nonnegative m 1
  have h2 := originalE11RayPairings_nonnegative m 2
  have h3 := originalE11RayPairings_nonnegative m 3
  simp [originalE11RayPairings] at h0 h1 h2 h3
  have hnorm (x : E11QuadraticFreeMonoid) :
      e11FreeInvariantExponentHom x = e11InvariantExponentOfNormalForm (e11FreeNormalForm x) :=
    rfl
  ext j
  fin_cases j <;>
    simp [actualCharacter, e11OriginalLocalDualInvariantEquiv, e11InvariantOriginalCharacter,
      hnorm, e11InvariantExponentOfNormalForm, e11NormalFormExponent, e11FreeNormalForm,
      originalE11ConeEvenEquiv, originalE11EvenCoordinates, originalE11RayPairings,
      exceptionalCoefficientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      e11ExponentSum] <;> omega

theorem actual_original_coefficient_transport (k : Fin 4) (m : OriginalPencilConeMonoid 0) :
    characterEquiv k (actualCharacter m).val = sparseCoefficientMatrix.mulVec
      (originalPencilSmoothPairingEquiv (originalExceptionalNeighbor k) m.val) := by
  rw [actualCharacter_value, characterEquiv_apply, Matrix.mulVec_mulVec,
    original_coefficient_matrix, ← Matrix.mulVec_mulVec, originalPencilSmoothPairingEquiv_apply]
  rfl

end OriginalExceptionalFaceCoefficients
end
end E11Paper1

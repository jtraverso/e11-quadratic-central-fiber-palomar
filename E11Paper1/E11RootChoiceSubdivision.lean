module

public import E11Paper1.E11EquationSubdivisionCharacter

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (R : Type) [CommRing R]

/-- Root choices in the ground coefficient ring act on the universal E11 model.
Transport to a specialized coefficient pullback and effective descent remain
separate obligations; the singular branch monomial is never cancelled. -/
theorem e11EquationCharacterAlgEquiv_eq_rootChoice
    (a : E11EvenBaseAlgebra R) (w₁ w₂ : Rˣ) (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h₁ : (algebraMap R (E11EvenBaseAlgebra R) (w₁ : R)) ^ 2 *
      e11BaseQuarticMonomial R = a)
    (h₂ : (algebraMap R (E11EvenBaseAlgebra R) (w₂ : R)) ^ 2 *
      e11BaseQuarticMonomial R = a) :
    e11EquationCharacterAlgEquiv R (w₁⁻¹ * w₂) (unit_root_ratio_sq_one R w₁ w₂ hsq) =
      quadraticRootChoiceTransition a (e11BaseQuarticMonomial R)
        (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₁)
        (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₂) h₁ h₂ := by
  apply AlgEquiv.coe_algHom_injective
  apply AdjoinRoot.algHom_ext
  change e11EquationCharacterAlgEquiv R _ _ (AdjoinRoot.root _) =
    quadraticRootChoiceTransition _ _ _ _ h₁ h₂ (AdjoinRoot.root _)
  let w₁' := Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₁
  let w₂' := Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₂
  refine (e11EquationCharacterAlgEquiv_root R _ (unit_root_ratio_sq_one R w₁ w₂ hsq)).trans ?_
  refine Eq.trans ?_ (quadraticRootChoiceTransition_root a (e11BaseQuarticMonomial R)
    w₁' w₂' h₁ h₂).symm
  congr 1
  change algebraMap R _ ((↑w₁⁻¹ : R) * (w₂ : R)) =
    algebraMap (E11EvenBaseAlgebra R) _
      ((algebraMap R (E11EvenBaseAlgebra R) (↑w₁⁻¹ : R)) *
        (algebraMap R (E11EvenBaseAlgebra R) (w₂ : R)))
  rw [← map_mul]
  rfl

/-- The literal root-choice transition lifts to the constructed subdivision.
The cocycle on its source is `e11ExceptionalCharacterIso_ratio_cocycle`. -/
theorem e11ExceptionalSubdivision_rootChoice
    (a : E11EvenBaseAlgebra R) (w₁ w₂ : Rˣ) (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h₁ : (algebraMap R (E11EvenBaseAlgebra R) (w₁ : R)) ^ 2 *
      e11BaseQuarticMonomial R = a)
    (h₂ : (algebraMap R (E11EvenBaseAlgebra R) (w₂ : R)) ^ 2 *
      e11BaseQuarticMonomial R = a) :
    (e11ExceptionalCharacterIso R (w₁⁻¹ * w₂)).hom ≫ e11ExceptionalEquationSubdivisionMap R =
      e11ExceptionalEquationSubdivisionMap R ≫
        Spec.map (CommRingCat.ofHom (quadraticRootChoiceTransition a (e11BaseQuarticMonomial R)
          (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₁)
          (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w₂) h₁ h₂).toRingHom) := by
  rw [e11ExceptionalEquationSubdivisionMap_character R _ (unit_root_ratio_sq_one R w₁ w₂ hsq)]
  change _ ≫ Spec.map (CommRingCat.ofHom
    (e11EquationCharacterAlgEquiv R _ (unit_root_ratio_sq_one R w₁ w₂ hsq)).toRingHom) = _
  rw [e11EquationCharacterAlgEquiv_eq_rootChoice R a w₁ w₂ hsq h₁ h₂]

end
end E11Paper1

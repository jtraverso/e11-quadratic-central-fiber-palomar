module

public import E11Paper1.QuadraticUnitFamilyBaseChange

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {R : Type} [CommRing R] (a b : R)

@[simp] theorem quadraticEquationScaleEquiv_symm_root (w : Rˣ)
    (h : (w : R) ^ 2 * b = a) :
    (quadraticEquationScaleEquiv w a b h).symm (AdjoinRoot.root _) =
      algebraMap R _ (↑w⁻¹ : R) * AdjoinRoot.root _ := by
  apply (quadraticEquationScaleEquiv w a b h).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes,
    quadraticEquationScaleEquiv_root]
  simp [← mul_assoc, ← map_mul]

/-- Compare two choices of invertible root on a common coefficient ring.
Effectiveness of descent of a modification is a separate geometric obligation. -/
def quadraticRootChoiceTransition (w₁ w₂ : Rˣ)
    (h₁ : (w₁ : R) ^ 2 * b = a) (h₂ : (w₂ : R) ^ 2 * b = a) :
    QuadraticEquationAlgebra b ≃ₐ[R] QuadraticEquationAlgebra b :=
  (quadraticEquationScaleEquiv w₁ a b h₁).symm.trans
    (quadraticEquationScaleEquiv w₂ a b h₂)

theorem quadraticRootChoiceTransition_root (w₁ w₂ : Rˣ)
    (h₁ : (w₁ : R) ^ 2 * b = a) (h₂ : (w₂ : R) ^ 2 * b = a) :
    quadraticRootChoiceTransition a b w₁ w₂ h₁ h₂ (AdjoinRoot.root _) =
      algebraMap R _ ((↑w₁⁻¹ : R) * (w₂ : R)) * AdjoinRoot.root _ := by
  simp only [quadraticRootChoiceTransition, AlgEquiv.trans_apply,
    quadraticEquationScaleEquiv_symm_root, map_mul, AlgEquiv.commutes,
    quadraticEquationScaleEquiv_root]
  rw [mul_assoc]

/-- Root-choice transitions really satisfy the triple-overlap cocycle as
algebra isomorphisms, not merely as identities on points. -/
theorem quadraticRootChoiceTransition_cocycle (w₁ w₂ w₃ : Rˣ)
    (h₁ : (w₁ : R) ^ 2 * b = a) (h₂ : (w₂ : R) ^ 2 * b = a)
    (h₃ : (w₃ : R) ^ 2 * b = a) :
    (quadraticRootChoiceTransition a b w₁ w₂ h₁ h₂).trans
      (quadraticRootChoiceTransition a b w₂ w₃ h₂ h₃) =
      quadraticRootChoiceTransition a b w₁ w₃ h₁ h₃ := by
  ext x
  simp [quadraticRootChoiceTransition]

theorem quadraticRootChoiceTransition_refl (w : Rˣ) (h : (w : R) ^ 2 * b = a) :
    quadraticRootChoiceTransition a b w w h h = AlgEquiv.refl := by
  ext x
  simp [quadraticRootChoiceTransition]

/-- The scheme-theoretic parameter ideal is invariant under changing root. -/
theorem quadraticRootChoiceTransition_parameterIdeal (w₁ w₂ : Rˣ)
    (h₁ : (w₁ : R) ^ 2 * b = a) (h₂ : (w₂ : R) ^ 2 * b = a) :
    (Ideal.span {AdjoinRoot.root (X ^ 2 - C b)}).map
      (quadraticRootChoiceTransition a b w₁ w₂ h₁ h₂).toRingHom =
      Ideal.span {AdjoinRoot.root (X ^ 2 - C b)} := by
  rw [Ideal.map_span]
  simp only [Set.image_singleton]
  change Ideal.span (Set.singleton (quadraticRootChoiceTransition a b w₁ w₂ h₁ h₂
    (AdjoinRoot.root _))) = _
  rw [quadraticRootChoiceTransition_root]
  exact Ideal.span_singleton_mul_left_unit
    ((w₁⁻¹ * w₂).isUnit.map (algebraMap R _)) _

end
end E11Paper1

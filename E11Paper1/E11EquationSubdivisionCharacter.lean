module

public import E11Paper1.E11CharacterCoefficientAction
public import E11Paper1.E11UnitTwistedExceptionalModel

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (R : Type) [CommRing R]

def e11EquationCharacterSchemeIso (w : Rˣ) (hw : w ^ 2 = 1) :
    Spec (CommRingCat.of (QuadraticEquationAlgebra (e11BaseQuarticMonomial R))) ≅
      Spec (CommRingCat.of (QuadraticEquationAlgebra (e11BaseQuarticMonomial R))) :=
  Scheme.Spec.mapIso (e11EquationCharacterAlgEquiv R w hw).toRingEquiv.toCommRingCatIso.op

theorem e11OriginalCharacterIso_equation (w : Rˣ) (hw : w ^ 2 = 1) :
    (e11OriginalCharacterIso R w).hom ≫
        Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv R).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv R).symm.toRingHom) ≫
        (e11EquationCharacterSchemeIso R w hw).hom := by
  change Spec.map (CommRingCat.ofHom (gradedMonoidTwist e11OriginalCharacterDegree w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv R).symm.toRingHom) =
    Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv R).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11EquationCharacterAlgEquiv R w hw).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change gradedMonoidTwist e11OriginalCharacterDegree w
    ((e11OriginalLocalConeEquationEquiv R).symm x) =
      (e11OriginalLocalConeEquationEquiv R).symm
        (e11OriginalLocalConeEquationEquiv R
          (gradedMonoidTwist e11OriginalCharacterDegree w
            ((e11OriginalLocalConeEquationEquiv R).symm x)))
  rw [AlgEquiv.symm_apply_apply]

theorem e11ExceptionalEquationSubdivisionMap_eq_cone :
    e11ExceptionalEquationSubdivisionMap R = e11ExceptionalSubdivisionMap R ≫
      Spec.map (CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv R).symm.toRingHom) := by
  unfold e11ExceptionalEquationSubdivisionMap e11ExceptionalQuadraticSubdivisionMap
  rw [Category.assoc, ← Spec.map_comp]
  rfl

/-- The genuine subdivision morphism is equivariant for root scaling on the
literal quadratic equation, with the whole even coefficient algebra fixed. -/
theorem e11ExceptionalEquationSubdivisionMap_character (w : Rˣ) (hw : w ^ 2 = 1) :
    (e11ExceptionalCharacterIso R w).hom ≫ e11ExceptionalEquationSubdivisionMap R =
      e11ExceptionalEquationSubdivisionMap R ≫ (e11EquationCharacterSchemeIso R w hw).hom := by
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone, ← Category.assoc,
    e11ExceptionalSubdivisionMap_character, Category.assoc,
    e11OriginalCharacterIso_equation, ← Category.assoc]

theorem e11ExceptionalCharacterIso_involution (w : Rˣ) (hw : w ^ 2 = 1) :
    (e11ExceptionalCharacterIso R w).hom ≫ (e11ExceptionalCharacterIso R w).hom = 𝟙 _ := by
  change e11ExceptionalCharacterAction R w ≫ e11ExceptionalCharacterAction R w = _
  rw [e11ExceptionalCharacterAction_mul, ← pow_two, hw, e11ExceptionalCharacterAction_one]

end
end E11Paper1

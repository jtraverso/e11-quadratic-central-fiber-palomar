module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Tactic

@[expose] public section

namespace E11Paper1

noncomputable section

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [AddCommMonoid N]

/-- Multiplying each monomial by a unit character, without changing its exponent. -/
def monoidCharacterTwistHom (χ : Multiplicative M →* Rˣ) :
    AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R M :=
  AddMonoidAlgebra.lift R _ M
    { toFun := fun m => AddMonoidAlgebra.single m.toAdd (χ m : R)
      map_one' := by simp [← AddMonoidAlgebra.one_def]
      map_mul' := by intros; simp [AddMonoidAlgebra.single_mul_single] }

@[simp] theorem monoidCharacterTwistHom_single
    (χ : Multiplicative M →* Rˣ) (m : M) (r : R) :
    monoidCharacterTwistHom χ (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (r * (χ (Multiplicative.ofAdd m) : R)) := by
  simp [monoidCharacterTwistHom, AddMonoidAlgebra.smul_single, smul_eq_mul]

theorem monoidCharacterTwistHom_comp (χ ψ : Multiplicative M →* Rˣ) :
    (monoidCharacterTwistHom χ).comp (monoidCharacterTwistHom ψ) =
      monoidCharacterTwistHom (ψ * χ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp
  · exact Subsingleton.elim _ _

@[simp] theorem monoidCharacterTwistHom_one :
    monoidCharacterTwistHom (1 : Multiplicative M →* Rˣ) = AlgHom.id R _ := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp
  · exact Subsingleton.elim _ _

def monoidCharacterTwist (χ : Multiplicative M →* Rˣ) :
    AddMonoidAlgebra R M ≃ₐ[R] AddMonoidAlgebra R M :=
  AlgEquiv.ofAlgHom (monoidCharacterTwistHom χ) (monoidCharacterTwistHom χ⁻¹)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        simp [← mul_assoc]
      · exact Subsingleton.elim _ _)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        simp [← mul_assoc]
      · exact Subsingleton.elim _ _)

@[simp] theorem monoidCharacterTwist_single
    (χ : Multiplicative M →* Rˣ) (m : M) (r : R) :
    monoidCharacterTwist χ (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (r * (χ (Multiplicative.ofAdd m) : R)) :=
  monoidCharacterTwistHom_single χ m r

/-- Functoriality under exponent maps is the compatibility needed on toric faces. -/
theorem monoidCharacterTwist_mapDomain (f : M →+ N)
    (χ : Multiplicative M →* Rˣ) (ψ : Multiplicative N →* Rˣ)
    (h : ∀ m, χ (Multiplicative.ofAdd m) = ψ (Multiplicative.ofAdd (f m))) :
    (monoidCharacterTwist ψ).toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom R f) =
      (AddMonoidAlgebra.mapDomainRingHom R f).comp (monoidCharacterTwist χ).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp [h]

/-- An integral grading evaluates at an arbitrary coefficient unit. -/
def gradingUnitCharacter (d : M →+ ℤ) (w : Rˣ) : Multiplicative M →* Rˣ where
  toFun m := w ^ d m.toAdd
  map_one' := by simp
  map_mul' m n := by simp [zpow_add]

@[simp] theorem gradingUnitCharacter_apply (d : M →+ ℤ) (w : Rˣ) (m : M) :
    gradingUnitCharacter d w (Multiplicative.ofAdd m) = w ^ d m := rfl

theorem gradingUnitCharacter_mul (d : M →+ ℤ) (v w : Rˣ) :
    gradingUnitCharacter d (v * w) = gradingUnitCharacter d v * gradingUnitCharacter d w := by
  apply MonoidHom.ext
  intro m
  exact mul_zpow v w (d m.toAdd)

def gradedMonoidTwist (d : M →+ ℤ) (w : Rˣ) :
    AddMonoidAlgebra R M ≃ₐ[R] AddMonoidAlgebra R M :=
  monoidCharacterTwist (gradingUnitCharacter d w)

@[simp] theorem gradedMonoidTwist_single (d : M →+ ℤ) (w : Rˣ) (m : M) (r : R) :
    gradedMonoidTwist d w (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (r * (w ^ d m : Rˣ)) :=
  monoidCharacterTwist_single _ _ _

theorem gradedMonoidTwist_trans (d : M →+ ℤ) (v w : Rˣ) :
    (gradedMonoidTwist d v).trans (gradedMonoidTwist d w) =
      gradedMonoidTwist d (v * w) := by
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun f : AddMonoidAlgebra R M →ₐ[R] AddMonoidAlgebra R M => f x)
    ((monoidCharacterTwistHom_comp _ _).trans
      (congrArg monoidCharacterTwistHom (gradingUnitCharacter_mul d v w).symm))

@[simp] theorem gradedMonoidTwist_one (d : M →+ ℤ) :
    gradedMonoidTwist d (1 : Rˣ) = AlgEquiv.refl := by
  have h : gradingUnitCharacter d (1 : Rˣ) = 1 := by ext; simp [gradingUnitCharacter]
  apply AlgEquiv.ext
  intro x
  change monoidCharacterTwistHom _ x = x
  rw [h, monoidCharacterTwistHom_one]
  rfl

end
end E11Paper1

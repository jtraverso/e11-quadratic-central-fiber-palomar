module

public import E11Paper1.QuadraticUnitEtaleCover
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {A : Type} [CommRing A]

/-- Rescale the quadratic variable by an actual unit, fixing coefficients. -/
def quadraticVariableScaleEquiv (w : Aˣ) : Polynomial A ≃ₐ[A] Polynomial A :=
  algEquivOfCompEqX (C (w : A) * X) (C (↑w⁻¹ : A) * X)
    (by simp [← C_mul, ← mul_assoc])
    (by simp [← C_mul, ← mul_assoc])

@[simp]
theorem quadraticVariableScaleEquiv_X (w : Aˣ) :
    quadraticVariableScaleEquiv w X = C (w : A) * X := by
  change aeval (C (w : A) * X) X = _
  exact aeval_X _

def unitTwistedQuadraticIdeal (u q : A) : Ideal (Polynomial A) :=
  Ideal.span {X ^ 2 - C (u * q)}

theorem quadraticVariableScaleEquiv_equation (w : Aˣ) (u q : A)
    (hw : (w : A) ^ 2 = u) :
    quadraticVariableScaleEquiv w (X ^ 2 - C (u * q)) =
      C u * (X ^ 2 - C q) := by
  change aeval (C (w : A) * X) (X ^ 2 - C (u * q)) = _
  simp only [map_sub, map_pow, aeval_X, aeval_C, Polynomial.algebraMap_eq]
  rw [mul_pow, ← C_pow, hw, C_mul]
  ring

theorem quadraticVariableScaleEquiv_ideal (w : Aˣ) (u q : A)
    (hw : (w : A) ^ 2 = u) :
    (unitTwistedQuadraticIdeal u q).map (quadraticVariableScaleEquiv w).toRingHom =
      unitTwistedQuadraticIdeal 1 q := by
  unfold unitTwistedQuadraticIdeal
  rw [Ideal.map_span]
  simp only [Set.image_singleton, one_mul]
  change Ideal.span {quadraticVariableScaleEquiv w (X ^ 2 - C (u * q))} = _
  rw [quadraticVariableScaleEquiv_equation w u q hw]
  exact Ideal.span_singleton_mul_left_unit
    ((hw ▸ w.isUnit.pow 2).map (C : A →+* Polynomial A)) _

def quadraticUnitNormalizationEquiv (w : Aˣ) (u q : A) (hw : (w : A) ^ 2 = u) :
    (Polynomial A ⧸ unitTwistedQuadraticIdeal u q) ≃ₐ[A]
      (Polynomial A ⧸ unitTwistedQuadraticIdeal 1 q) :=
  Ideal.quotientEquivAlg _ _ (quadraticVariableScaleEquiv w)
    (quadraticVariableScaleEquiv_ideal w u q hw).symm

/-- The base variable is multiplied by `w`, not preserved literally.
The resulting parameter change must be retained in family diagrams. -/
theorem quadraticUnitNormalizationEquiv_parameter (w : Aˣ) (u q : A)
    (hw : (w : A) ^ 2 = u) :
    quadraticUnitNormalizationEquiv w u q hw
      (Ideal.Quotient.mk (unitTwistedQuadraticIdeal u q) X) =
      algebraMap A (Polynomial A ⧸ unitTwistedQuadraticIdeal 1 q) (w : A) *
        Ideal.Quotient.mk (unitTwistedQuadraticIdeal 1 q) X := by
  change Ideal.Quotient.mk (unitTwistedQuadraticIdeal 1 q)
    ((quadraticVariableScaleEquiv w) X) = _
  rw [quadraticVariableScaleEquiv_X, map_mul]
  rfl

/-- Multiplication by the unit preserves the zero-fibre ideal with its
scheme structure, not only its underlying set of points. -/
theorem quadraticUnitNormalizationEquiv_parameter_ideal (w : Aˣ) (u q : A)
    (hw : (w : A) ^ 2 = u) :
    (Ideal.span {Ideal.Quotient.mk (unitTwistedQuadraticIdeal u q) X}).map
      (quadraticUnitNormalizationEquiv w u q hw).toRingHom =
      Ideal.span {Ideal.Quotient.mk (unitTwistedQuadraticIdeal 1 q) X} := by
  rw [Ideal.map_span]
  simp only [Set.image_singleton]
  change Ideal.span (Set.singleton (quadraticUnitNormalizationEquiv w u q hw
    (Ideal.Quotient.mk (unitTwistedQuadraticIdeal u q) X))) = _
  rw [quadraticUnitNormalizationEquiv_parameter]
  exact Ideal.span_singleton_mul_left_unit (w.isUnit.map (algebraMap A _)) _

def quadraticUnitCoverRootUnit {R : Type} [CommRing R] (u : Rˣ) :
    (QuadraticUnitCover u)ˣ := (quadraticUnitCover_root_isUnit u).unit

theorem quadraticUnitCoverRootUnit_sq {R : Type} [CommRing R] (u : Rˣ) :
    (quadraticUnitCoverRootUnit u : QuadraticUnitCover u) ^ 2 =
      algebraMap R (QuadraticUnitCover u) (u : R) := by
  rw [quadraticUnitCoverRootUnit, IsUnit.unit_spec]
  exact quadraticUnitCover_root_sq u

/-- The normalization on the explicitly constructed root cover. This
does not postulate a root in the original chart ring. -/
def quadraticUnitCoverNormalizationEquiv {R : Type} [CommRing R] (u : Rˣ) (q : R) :
    (Polynomial (QuadraticUnitCover u) ⧸ unitTwistedQuadraticIdeal
      (algebraMap R (QuadraticUnitCover u) (u : R))
      (algebraMap R (QuadraticUnitCover u) q)) ≃ₐ[QuadraticUnitCover u]
    (Polynomial (QuadraticUnitCover u) ⧸ unitTwistedQuadraticIdeal 1
      (algebraMap R (QuadraticUnitCover u) q)) :=
  quadraticUnitNormalizationEquiv (quadraticUnitCoverRootUnit u) _ _
    (quadraticUnitCoverRootUnit_sq u)

end
end E11Paper1

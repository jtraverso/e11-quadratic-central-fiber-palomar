module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

namespace E11Paper1

/-!
# The local algebra of a regular height-one cone

The semigroup of a regular simplicial cone is free.  This file proves the
algebraic core of the standard toric theorem: a semigroup algebra whose
semigroup is additively equivalent to `ℕ^n` is a polynomial algebra and is
therefore smooth.  A height-one boundary supported on distinct primitive
generators becomes a squarefree product of coordinate variables.

Mathlib currently has no toric-variety or SNC-divisor definition.  Accordingly
this module stops at the exact polynomial-coordinate normal form and does not
rename that normal form as a scheme-theoretic SNC theorem.
-/

open scoped BigOperators

variable (R : Type*) [CommRing R]

/-- The polynomial coordinate algebra associated with a rank-`n` regular
cone. -/
abbrev RegularConeCoordinateAlgebra (n : ℕ) := MvPolynomial (Fin n) R

/-- A regular cone presents its affine semigroup as the free additive monoid
on its primitive ray generators. -/
structure RegularConeSemigroupModel (P : Type*) [AddCommMonoid P]
    (n : ℕ) where
  freeCoordinates : P ≃+ (Fin n →₀ ℕ)

/-- The induced equivalence between the semigroup algebra of a regular cone
and a polynomial algebra. -/
noncomputable def regularConeMonoidAlgebraEquiv
    {P : Type*} [AddCommMonoid P] {n : ℕ}
    (model : RegularConeSemigroupModel P n) :
    AddMonoidAlgebra R P ≃ₐ[R] RegularConeCoordinateAlgebra R n :=
  AddMonoidAlgebra.domCongr R R model.freeCoordinates

/-- Polynomial coordinate algebras are smooth over their coefficient ring. -/
theorem regularConeCoordinateAlgebra_smooth (n : ℕ) :
    Algebra.Smooth R (RegularConeCoordinateAlgebra R n) := by
  constructor
  · infer_instance
  · exact Algebra.FinitePresentation.mvPolynomial R R (Fin n)

/-- Algebraic local regular-cone theorem: every free affine semigroup algebra
is smooth. -/
theorem regularConeMonoidAlgebra_smooth
    {P : Type*} [AddCommMonoid P] {n : ℕ}
    (model : RegularConeSemigroupModel P n) :
    Algebra.Smooth R (AddMonoidAlgebra R P) := by
  letI : Algebra.Smooth R (RegularConeCoordinateAlgebra R n) :=
    regularConeCoordinateAlgebra_smooth R n
  exact Algebra.Smooth.of_equiv (regularConeMonoidAlgebraEquiv R model).symm

/-- Product of the coordinate variables supporting a reduced coordinate
boundary.  A `Finset` prevents repeated components by construction. -/
noncomputable def coordinateBoundaryEquation {n : ℕ}
    (components : Finset (Fin n)) :
    RegularConeCoordinateAlgebra R n :=
  ∏ i ∈ components, MvPolynomial.X i

/-- Exact algebraic normal form used here for a coordinate simple-normal-
crossings boundary.  This deliberately records the equation rather than
claiming a missing Mathlib scheme-level predicate. -/
def CoordinateNormalCrossingsEquation {n : ℕ}
    (equation : RegularConeCoordinateAlgebra R n) : Prop :=
  ∃ components : Finset (Fin n),
    equation = coordinateBoundaryEquation R components

theorem coordinateBoundaryEquation_isNormalCrossings
    {n : ℕ} (components : Finset (Fin n)) :
    CoordinateNormalCrossingsEquation R
      (coordinateBoundaryEquation R components) :=
  ⟨components, rfl⟩

/-- A regular height-one local model consists of a regular cone together with
the distinct primitive rays occurring in the central boundary. -/
structure RegularHeightOneLocalModel (P : Type*) [AddCommMonoid P]
    (n : ℕ) extends RegularConeSemigroupModel P n where
  boundaryComponents : Finset (Fin n)

/-- The central parameter in the semigroup algebra, obtained by transporting
the squarefree coordinate product back across the regular-cone equivalence. -/
noncomputable def regularHeightOneBoundaryElement
    {P : Type*} [AddCommMonoid P] {n : ℕ}
    (model : RegularHeightOneLocalModel P n) : AddMonoidAlgebra R P :=
  (regularConeMonoidAlgebraEquiv R model.toRegularConeSemigroupModel).symm
    (coordinateBoundaryEquation R model.boundaryComponents)

/-- General local regular-height-one theorem.  The chart algebra is smooth,
and under its canonical polynomial coordinates the central parameter is a
product of distinct coordinate variables. -/
theorem regularHeightOne_localGeometry
    {P : Type*} [AddCommMonoid P] {n : ℕ}
    (model : RegularHeightOneLocalModel P n) :
    Algebra.Smooth R (AddMonoidAlgebra R P) ∧
      CoordinateNormalCrossingsEquation R
        ((regularConeMonoidAlgebraEquiv R
          model.toRegularConeSemigroupModel)
          (regularHeightOneBoundaryElement R model)) := by
  constructor
  · exact regularConeMonoidAlgebra_smooth R model.toRegularConeSemigroupModel
  · refine ⟨model.boundaryComponents, ?_⟩
    exact (regularConeMonoidAlgebraEquiv R
      model.toRegularConeSemigroupModel).apply_symm_apply _

end E11Paper1

module

public import E11Paper1.QuadraticUnitFamilyBaseChange

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {R : Type} [CommRing R]

/-- Change coefficients by rho and negate the quadratic root. The equation
is preserved when rho fixes its right hand side. -/
def quadraticSemilinearNegationHom (q : R) (ρ : R →+* R) (hq : ρ q = q) :
    QuadraticEquationAlgebra q →+* QuadraticEquationAlgebra q :=
  AdjoinRoot.lift ((AdjoinRoot.of (X ^ 2 - C q)).comp ρ)
    (-AdjoinRoot.root (X ^ 2 - C q)) (by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq,
        RingHom.comp_apply, quadraticEquation_root_sq, hq, sub_self])

@[simp] theorem quadraticSemilinearNegationHom_of (q : R) (ρ : R →+* R)
    (hq : ρ q = q) (a : R) :
    quadraticSemilinearNegationHom q ρ hq (AdjoinRoot.of _ a) = AdjoinRoot.of _ (ρ a) := by
  simp [quadraticSemilinearNegationHom]

@[simp] theorem quadraticSemilinearNegationHom_root (q : R) (ρ : R →+* R)
    (hq : ρ q = q) :
    quadraticSemilinearNegationHom q ρ hq (AdjoinRoot.root _) = -AdjoinRoot.root _ := by
  simp [quadraticSemilinearNegationHom]

theorem quadraticSemilinearNegationHom_sq (q : R) (ρ : R →+* R)
    (hq : ρ q = q) (hρ : Function.Involutive ρ) :
    (quadraticSemilinearNegationHom q ρ hq).comp
      (quadraticSemilinearNegationHom q ρ hq) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp [hρ a]
  · simp

def quadraticSemilinearNegationEquiv (q : R) (ρ : R →+* R)
    (hq : ρ q = q) (hρ : Function.Involutive ρ) :
    QuadraticEquationAlgebra q ≃+* QuadraticEquationAlgebra q :=
  RingEquiv.ofBijective (quadraticSemilinearNegationHom q ρ hq)
    (show Function.Involutive (quadraticSemilinearNegationHom q ρ hq) from
      fun x => RingHom.congr_fun (quadraticSemilinearNegationHom_sq q ρ hq hρ) x).bijective

@[simp] theorem quadraticSemilinearNegationEquiv_apply (q : R) (ρ : R →+* R)
    (hq : ρ q = q) (hρ : Function.Involutive ρ) (x : QuadraticEquationAlgebra q) :
    quadraticSemilinearNegationEquiv q ρ hq hρ x = quadraticSemilinearNegationHom q ρ hq x := rfl

/-- The nontrivial deck transformation of a unit-root cover. -/
def quadraticUnitDeckEquiv (u : Rˣ) : QuadraticUnitCover u ≃ₐ[R] QuadraticUnitCover u :=
  quadraticEquationScaleEquiv (-1 : Rˣ) (u : R) (u : R) (by simp)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem quadraticUnitDeckEquiv_root (u : Rˣ) :
    quadraticUnitDeckEquiv u (AdjoinRoot.root (quadraticUnitPolynomial u)) =
      -AdjoinRoot.root (quadraticUnitPolynomial u) := by
  change quadraticEquationScaleEquiv (-1 : Rˣ) (u : R) (u : R) (by simp)
    (AdjoinRoot.root (X ^ 2 - C (u : R))) =
    (-AdjoinRoot.root (X ^ 2 - C (u : R)) : QuadraticEquationAlgebra (u : R))
  rw [quadraticEquationScaleEquiv_root]
  simp

theorem quadraticUnitDeckEquiv_involutive (u : Rˣ) :
    Function.Involutive (quadraticUnitDeckEquiv u) := by
  have h : (quadraticUnitDeckEquiv u).toAlgHom.comp (quadraticUnitDeckEquiv u).toAlgHom =
      AlgHom.id R (QuadraticUnitCover u) := by
    apply AdjoinRoot.algHom_ext
    change quadraticUnitDeckEquiv u (quadraticUnitDeckEquiv u (AdjoinRoot.root _)) = _
    rw [quadraticUnitDeckEquiv_root, map_neg, quadraticUnitDeckEquiv_root, neg_neg]
    rfl
  intro x
  exact congrArg (fun f : QuadraticUnitCover u →ₐ[R] QuadraticUnitCover u => f x) h

variable (u : Rˣ) (q : R)

/-- On the covered normalized family, negate both the coefficient root w and
the normalized parameter sigma. This handles arbitrary, nonconstant u. -/
def quadraticUnitNormalizedDeckEquiv :
    QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q) ≃+*
      QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q) :=
  quadraticSemilinearNegationEquiv _ (quadraticUnitDeckEquiv u).toRingHom
    ((quadraticUnitDeckEquiv u).commutes q) (quadraticUnitDeckEquiv_involutive u)

@[simp] theorem quadraticUnitNormalizedDeckEquiv_of (a : QuadraticUnitCover u) :
    quadraticUnitNormalizedDeckEquiv u q (AdjoinRoot.of _ a) =
      AdjoinRoot.of _ (quadraticUnitDeckEquiv u a) :=
  quadraticSemilinearNegationHom_of _ _ ((quadraticUnitDeckEquiv u).commutes q) _

@[simp] theorem quadraticUnitNormalizedDeckEquiv_root :
    quadraticUnitNormalizedDeckEquiv u q (AdjoinRoot.root _) = -AdjoinRoot.root _ :=
  quadraticSemilinearNegationHom_root _ _ ((quadraticUnitDeckEquiv u).commutes q)

theorem quadraticUnitNormalizedDeckEquiv_involutive :
    Function.Involutive (quadraticUnitNormalizedDeckEquiv u q) :=
  fun x => RingHom.congr_fun (quadraticSemilinearNegationHom_sq _ _
    ((quadraticUnitDeckEquiv u).commutes q)
    (quadraticUnitDeckEquiv_involutive u)) x

/-- The actual homomorphism underlying the existing trivialized-family map. -/
def quadraticUnitTrivializedFamilyHom :
    QuadraticEquationAlgebra ((u : R) * q) →+*
      QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q) :=
  (quadraticUnitBaseChangeEquiv u q).toRingHom.comp
    (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) ((u : R) * q))

@[simp] theorem quadraticUnitTrivializedFamilyHom_of (a : R) :
    quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.of _ a) =
      AdjoinRoot.of _ (algebraMap R (QuadraticUnitCover u) a) := by
  change quadraticUnitBaseChangeEquiv u q
    (quadraticEquationBaseChangeHom _ _ (AdjoinRoot.of _ a)) = _
  rw [quadraticEquationBaseChangeHom_of]
  exact (quadraticUnitBaseChangeEquiv u q).commutes _

@[simp] theorem quadraticUnitTrivializedFamilyHom_root :
    quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.root _) =
      AdjoinRoot.of _ (AdjoinRoot.root (quadraticUnitPolynomial u)) * AdjoinRoot.root _ := by
  exact quadraticUnitBaseChangeEquiv_parameter u q

/-- Simultaneous negation is over the original twisted family: w*sigma is fixed. -/
theorem quadraticUnitNormalizedDeckEquiv_over_twisted :
    (quadraticUnitNormalizedDeckEquiv u q).toRingHom.comp
      (quadraticUnitTrivializedFamilyHom u q) = quadraticUnitTrivializedFamilyHom u q := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change quadraticUnitNormalizedDeckEquiv u q
      (quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.of _ a)) =
        quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.of _ a)
    rw [quadraticUnitTrivializedFamilyHom_of, quadraticUnitNormalizedDeckEquiv_of]
    exact congrArg (AdjoinRoot.of _) ((quadraticUnitDeckEquiv u).commutes a)
  · change quadraticUnitNormalizedDeckEquiv u q
      (quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.root _)) =
        quadraticUnitTrivializedFamilyHom u q (AdjoinRoot.root _)
    rw [quadraticUnitTrivializedFamilyHom_root, map_mul,
      quadraticUnitNormalizedDeckEquiv_of, quadraticUnitNormalizedDeckEquiv_root,
      quadraticUnitDeckEquiv_root, map_neg, neg_mul_neg]

end
end E11Paper1

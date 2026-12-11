module

public import E11Paper1.QuadraticBaseChange

@[expose] public section

namespace E11Paper1
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {R A : Type} [CommRing R] [CommRing A]

/-- The ORIGINAL parameter mapped to the specified coefficient-ring value. -/
def polynomialParameterValueHom (ρ : R →+* A) (q : A) : R[X] →+* A :=
  Polynomial.eval₂RingHom ρ q

/-- Literal cyclic degree-two base change t = s^2, retaining the base coefficients. -/
def squareParameterRingHom (R : Type) [CommRing R] : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom C (X ^ 2)

/-- The new parameter s is the literal adjoined root; t is NOT renamed s. -/
def quadraticRootParameterHom (ρ : R →+* A) (q : A) :
    R[X] →+* QuadraticEquationAlgebra q :=
  Polynomial.eval₂RingHom ((AdjoinRoot.of (X ^ 2 - C q)).comp ρ)
    (AdjoinRoot.root (X ^ 2 - C q))

theorem quadraticRootParameterHom_X (ρ : R →+* A) (q : A) :
    quadraticRootParameterHom ρ q X = AdjoinRoot.root (X ^ 2 - C q) := by
  simp [quadraticRootParameterHom]

/-- The quadratic algebra is the ACTUAL parameter-base-change pushout,
not just a ring with a similar-looking equation. No extra premises. -/
theorem quadraticParameterBaseChange_isPushout (ρ : R →+* A) (q : A) :
    IsPushout (CommRingCat.ofHom (polynomialParameterValueHom ρ q))
      (CommRingCat.ofHom (squareParameterRingHom R))
      (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q)))
      (CommRingCat.ofHom (quadraticRootParameterHom ρ q)) := by
  have hc : CommRingCat.ofHom (polynomialParameterValueHom ρ q) ≫
      CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q)) =
    CommRingCat.ofHom (squareParameterRingHom R) ≫
      CommRingCat.ofHom (quadraticRootParameterHom ρ q) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simp [polynomialParameterValueHom, squareParameterRingHom, quadraticRootParameterHom]
    · simp [polynomialParameterValueHom, squareParameterRingHom,
        quadraticRootParameterHom, quadraticEquation_root_sq]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc) ?_
  refine PushoutCocone.IsColimit.mk hc (fun c => ?_) ?_ ?_ ?_
  · exact CommRingCat.ofHom (AdjoinRoot.lift c.inl.hom (c.inr.hom X) (by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      rw [← map_pow]
      have h := congrArg (fun f => f.hom (X : R[X])) c.condition
      simpa [polynomialParameterValueHom, squareParameterRingHom] using h.symm))
  · intro c
    apply CommRingCat.hom_ext
    ext r
    simp
  · intro c
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      have h := congrArg (fun f => f.hom (C r : R[X])) c.condition
      simpa [polynomialParameterValueHom, squareParameterRingHom,
        quadraticRootParameterHom] using h
    · simp [quadraticRootParameterHom]
  · intro c m hm hn
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        AdjoinRoot.lift_comp_of] using congrArg CommRingCat.Hom.hom hm
    · have h := congrArg (fun f => f.hom (X : R[X])) hn
      simpa [quadraticRootParameterHom] using h

theorem quadraticParameterBaseChange_isPullback (ρ : R →+* A) (q : A) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q))))
      (Spec.map (CommRingCat.ofHom (quadraticRootParameterHom ρ q)))
      (Spec.map (CommRingCat.ofHom (polynomialParameterValueHom ρ q)))
      (Spec.map (CommRingCat.ofHom (squareParameterRingHom R))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (quadraticParameterBaseChange_isPushout ρ q)

end
end E11Paper1

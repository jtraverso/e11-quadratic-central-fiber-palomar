module

public import E11Paper1.QuadraticUnitNormalization
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The literal quadratic hypersurface algebra; no normalization is implicit. -/
abbrev QuadraticEquationAlgebra (q : R) := AdjoinRoot (X ^ 2 - C q)

theorem quadraticEquation_root_sq (q : R) :
    AdjoinRoot.root (X ^ 2 - C q) ^ 2 = AdjoinRoot.of (X ^ 2 - C q) q := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C q)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

/-- Coefficient change fixes the literal quadratic parameter. -/
def quadraticEquationBaseChangeHom (ρ : R →+* S) (q : R) :
    QuadraticEquationAlgebra q →+* QuadraticEquationAlgebra (ρ q) :=
  AdjoinRoot.map ρ _ _ (by simp)

@[simp] theorem quadraticEquationBaseChangeHom_of (ρ : R →+* S) (q r : R) :
    quadraticEquationBaseChangeHom ρ q (AdjoinRoot.of _ r) =
      AdjoinRoot.of _ (ρ r) := by simp [quadraticEquationBaseChangeHom]

@[simp] theorem quadraticEquationBaseChangeHom_root (ρ : R →+* S) (q : R) :
    quadraticEquationBaseChangeHom ρ q (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [quadraticEquationBaseChangeHom]

/-- The coefficient-changed equation satisfies the pushout universal property.
This identifies actual base change, not just equal-looking equations. -/
theorem quadraticEquation_isPushout (ρ : R →+* S) (q : R) :
    IsPushout (CommRingCat.ofHom ρ)
      (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q)))
      (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (ρ q))))
      (CommRingCat.ofHom (quadraticEquationBaseChangeHom ρ q)) := by
  have hc : CommRingCat.ofHom ρ ≫
      CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (ρ q))) =
      CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q)) ≫
        CommRingCat.ofHom (quadraticEquationBaseChangeHom ρ q) := by
    ext r
    simp
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hc) ?_
  refine PushoutCocone.IsColimit.mk hc (fun c => ?_) ?_ ?_ ?_
  · exact CommRingCat.ofHom (AdjoinRoot.lift c.inl.hom
      (c.inr.hom (AdjoinRoot.root (X ^ 2 - C q))) (by
        simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
        rw [← map_pow, quadraticEquation_root_sq]
        exact (congrArg (fun f => f.hom q) c.condition).symm))
  · intro c
    apply CommRingCat.hom_ext
    ext r
    simp
  · intro c
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · ext r
      simpa using congrArg (fun f => f.hom r) c.condition
    · simp
  · intro c m hm hn
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        AdjoinRoot.lift_comp_of] using congrArg CommRingCat.Hom.hom hm
    · have h := congrArg (fun f => f.hom (AdjoinRoot.root (X ^ 2 - C q))) hn
      simpa using h

/-- The literal quadratic hypersurface commutes with arbitrary affine base change. -/
theorem quadraticEquation_isPullback (ρ : R →+* S) (q : R) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (ρ q)))))
      (Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom ρ q)))
      (Spec.map (CommRingCat.ofHom ρ))
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C q)))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (quadraticEquation_isPushout ρ q)

end
end E11Paper1

module

public import E11Paper1.QuadraticBaseChange
public import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {R : Type} [CommRing R]

def quadraticEquationScaleHom (w : Rˣ) (a b : R) (h : (w : R) ^ 2 * b = a) :
    QuadraticEquationAlgebra a →ₐ[R] QuadraticEquationAlgebra b :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (algebraMap R _ (w : R) * AdjoinRoot.root _) (by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero]
    change (algebraMap R _ (w : R) * AdjoinRoot.root (X ^ 2 - C b)) ^ 2 =
      algebraMap R _ a
    rw [mul_pow, quadraticEquation_root_sq]
    change (algebraMap R _ (w : R)) ^ 2 * algebraMap R _ b = algebraMap R _ a
    rw [← map_pow, ← map_mul, h])

@[simp] theorem quadraticEquationScaleHom_root (w : Rˣ) (a b : R)
    (h : (w : R) ^ 2 * b = a) :
    quadraticEquationScaleHom w a b h (AdjoinRoot.root _) =
      algebraMap R _ (w : R) * AdjoinRoot.root _ := by
  simp [quadraticEquationScaleHom]

def quadraticEquationScaleEquiv (w : Rˣ) (a b : R) (h : (w : R) ^ 2 * b = a) :
    QuadraticEquationAlgebra a ≃ₐ[R] QuadraticEquationAlgebra b := by
  have hi : (↑w⁻¹ : R) ^ 2 * a = b := by rw [← h]; simp [← mul_assoc, ← mul_pow]
  exact AlgEquiv.ofAlgHom (quadraticEquationScaleHom w a b h)
    (quadraticEquationScaleHom w⁻¹ b a hi)
    (by
      ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quadraticEquationScaleHom_root,
        map_mul, AlgHom.commutes]
      simp [← mul_assoc, ← map_mul])
    (by
      ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quadraticEquationScaleHom_root,
        map_mul, AlgHom.commutes]
      simp [← mul_assoc, ← map_mul])

@[simp] theorem quadraticEquationScaleEquiv_root (w : Rˣ) (a b : R)
    (h : (w : R) ^ 2 * b = a) :
    quadraticEquationScaleEquiv w a b h (AdjoinRoot.root _) =
      algebraMap R _ (w : R) * AdjoinRoot.root _ :=
  quadraticEquationScaleHom_root w a b h

variable (u : Rˣ) (q : R)

/-- Untwisting on the root cover, now expressed on the literal base-change algebra. -/
def quadraticUnitBaseChangeEquiv :
    QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) ((u : R) * q)) ≃ₐ[
      QuadraticUnitCover u]
    QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q) :=
  quadraticEquationScaleEquiv (quadraticUnitCoverRootUnit u) _ _ (by
    rw [quadraticUnitCoverRootUnit_sq, map_mul])

/-- The normalized model maps isomorphically to the actual coefficient-changed family. -/
def quadraticUnitBaseChangeSpecIso :
    Spec (CommRingCat.of (QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q))) ≅
    Spec (CommRingCat.of (QuadraticEquationAlgebra
      (algebraMap R (QuadraticUnitCover u) ((u : R) * q)))) :=
  Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    (quadraticUnitBaseChangeEquiv u q).toRingEquiv).op

def quadraticUnitCoveredFamilyMap :
    Spec (CommRingCat.of (QuadraticEquationAlgebra
      (algebraMap R (QuadraticUnitCover u) ((u : R) * q)))) ⟶
    Spec (CommRingCat.of (QuadraticEquationAlgebra ((u : R) * q))) :=
  Spec.map (CommRingCat.ofHom
    (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) ((u : R) * q)))

/-- The normalized quadratic model covers the original twisted family. -/
def quadraticUnitTrivializedFamilyMap :
    Spec (CommRingCat.of (QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q))) ⟶
    Spec (CommRingCat.of (QuadraticEquationAlgebra ((u : R) * q))) :=
  (quadraticUnitBaseChangeSpecIso u q).hom ≫ quadraticUnitCoveredFamilyMap u q

/-- An isomorphism to the actual categorical pullback, with both maps retained. -/
def quadraticUnitFamilyPullbackIso :
    Spec (CommRingCat.of (QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q))) ≅
    pullback (quadraticUnitCoverMap u)
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C ((u : R) * q))))) :=
  quadraticUnitBaseChangeSpecIso u q ≪≫
    (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) ((u : R) * q)).isoPullback

set_option backward.isDefEq.respectTransparency false in
theorem quadraticUnitFamilyPullbackIso_hom_snd :
    (quadraticUnitFamilyPullbackIso u q).hom ≫ pullback.snd _ _ =
      quadraticUnitTrivializedFamilyMap u q := by
  unfold quadraticUnitFamilyPullbackIso quadraticUnitTrivializedFamilyMap
  rw [Iso.trans_hom, Category.assoc]
  congr 1
  exact (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u))
    ((u : R) * q)).isoPullback_hom_snd

theorem quadraticUnitCoveredFamilyMap_etale [Invertible (2 : R)] :
    Etale (quadraticUnitCoveredFamilyMap u q) :=
  MorphismProperty.of_isPullback
    (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) ((u : R) * q))
    (quadraticUnitCoverMap_etale u)

theorem quadraticUnitCoveredFamilyMap_surjective [IsDomain R] :
    Surjective (quadraticUnitCoveredFamilyMap u q) :=
  MorphismProperty.of_isPullback
    (quadraticEquation_isPullback (algebraMap R (QuadraticUnitCover u)) ((u : R) * q))
    (quadraticUnitCoverMap_surjective u)

/-- This is an étale chart map to the original singular family, not a
claim that the singular family itself is smooth. -/
theorem quadraticUnitTrivializedFamilyMap_etale [Invertible (2 : R)] :
    Etale (quadraticUnitTrivializedFamilyMap u q) := by
  letI := quadraticUnitCoveredFamilyMap_etale u q
  unfold quadraticUnitTrivializedFamilyMap
  infer_instance

theorem quadraticUnitTrivializedFamilyMap_surjective [IsDomain R] :
    Surjective (quadraticUnitTrivializedFamilyMap u q) := by
  letI := quadraticUnitCoveredFamilyMap_surjective u q
  unfold quadraticUnitTrivializedFamilyMap
  infer_instance

/-- Original parameter after the actual base-change isomorphism: `s = w σ`. -/
theorem quadraticUnitBaseChangeEquiv_parameter :
    quadraticUnitBaseChangeEquiv u q
      (quadraticEquationBaseChangeHom (algebraMap R (QuadraticUnitCover u)) ((u : R) * q)
        (AdjoinRoot.root (X ^ 2 - C ((u : R) * q)))) =
      algebraMap (QuadraticUnitCover u)
        (QuadraticEquationAlgebra (algebraMap R (QuadraticUnitCover u) q))
          (quadraticUnitCoverRootUnit u : QuadraticUnitCover u) *
        AdjoinRoot.root (X ^ 2 - C (algebraMap R (QuadraticUnitCover u) q)) := by
  rw [quadraticEquationBaseChangeHom_root]
  exact quadraticEquationScaleEquiv_root (quadraticUnitCoverRootUnit u)
    (algebraMap R (QuadraticUnitCover u) ((u : R) * q))
    (algebraMap R (QuadraticUnitCover u) q) _

end
end E11Paper1

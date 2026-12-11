module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Tactic

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory AlgebraicGeometry

noncomputable section

variable {R : Type} [CommRing R]

def quadraticUnitPolynomial (u : Rˣ) : Polynomial R := X ^ 2 - C (u : R)

abbrev QuadraticUnitCover (u : Rˣ) := AdjoinRoot (quadraticUnitPolynomial u)

theorem quadraticUnitPolynomial_monic (u : Rˣ) : (quadraticUnitPolynomial u).Monic :=
  monic_X_pow_sub_C _ (by decide)

/-- A unit square root is obtained by a standard etale presentation when
two is invertible. No coordinate-dependent unit absorption is assumed. -/
def quadraticUnitStandardEtalePair (u : Rˣ) [Invertible (2 : R)] : StandardEtalePair R where
  f := quadraticUnitPolynomial u
  monic_f := quadraticUnitPolynomial_monic u
  g := 1
  cond := by
    refine ⟨C (⅟ (2 : R)) * C (↑u⁻¹ : R) * X, -C (↑u⁻¹ : R), 0, ?_⟩
    have htwo : (2 : Polynomial R) * C (⅟ (2 : R)) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C : R →+* Polynomial R) (mul_invOf_self (2 : R))
    have hu : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← C_mul]; simp
    simp only [quadraticUnitPolynomial, derivative_sub, derivative_pow,
      derivative_X, derivative_C, sub_zero, mul_one, Nat.cast_ofNat, one_pow, map_ofNat]
    linear_combination (C (↑u⁻¹ : R) * X ^ 2) * htwo + hu

def quadraticUnitEtalePresentationEquiv (u : Rˣ) [Invertible (2 : R)] :
    (quadraticUnitStandardEtalePair u).Ring ≃ₐ[R] QuadraticUnitCover u :=
  (quadraticUnitStandardEtalePair u).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (QuadraticUnitCover u) (Localization.Away
      (AdjoinRoot.mk (quadraticUnitPolynomial u) 1))
      (AdjoinRoot.mk (quadraticUnitPolynomial u) 1) (by simp)).restrictScalars R).symm

theorem quadraticUnitCover_etale (u : Rˣ) [Invertible (2 : R)] :
    Algebra.Etale R (QuadraticUnitCover u) :=
  Algebra.Etale.of_equiv (quadraticUnitEtalePresentationEquiv u)

theorem quadraticUnitCover_root_sq (u : Rˣ) :
    AdjoinRoot.root (quadraticUnitPolynomial u) ^ 2 =
      algebraMap R (QuadraticUnitCover u) (u : R) := by
  have h := AdjoinRoot.eval₂_root (quadraticUnitPolynomial u)
  rw [quadraticUnitPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

theorem quadraticUnitCover_root_isUnit (u : Rˣ) :
    IsUnit (AdjoinRoot.root (quadraticUnitPolynomial u)) := by
  have h := u.isUnit.map (algebraMap R (QuadraticUnitCover u))
  rw [← quadraticUnitCover_root_sq] at h
  exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp h

def quadraticUnitCoverMap (u : Rˣ) :
    Spec (CommRingCat.of (QuadraticUnitCover u)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (QuadraticUnitCover u)))

theorem quadraticUnitCoverMap_etale (u : Rˣ) [Invertible (2 : R)] :
    Etale (quadraticUnitCoverMap u) := by
  letI := quadraticUnitCover_etale u
  rw [quadraticUnitCoverMap, HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- The root cover really covers every prime, rather than just a locus.
The domain hypothesis applies to the intended integral chart rings. -/
theorem quadraticUnitCoverMap_surjective (u : Rˣ) [IsDomain R] :
    Surjective (quadraticUnitCoverMap u) := by
  letI : Module.Finite R (QuadraticUnitCover u) :=
    (quadraticUnitPolynomial_monic u).finite_adjoinRoot
  rw [surjective_iff]
  change Function.Surjective (PrimeSpectrum.comap (algebraMap R (QuadraticUnitCover u)))
  apply (algebraMap_isIntegral_iff.mpr
    (inferInstance : Algebra.IsIntegral R (QuadraticUnitCover u))).comap_surjective
  change Function.Injective (AdjoinRoot.of (quadraticUnitPolynomial u))
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [quadraticUnitPolynomial, degree_X_pow_sub_C (by decide : 0 < (2 : ℕ))]
  norm_num

end
end E11Paper1

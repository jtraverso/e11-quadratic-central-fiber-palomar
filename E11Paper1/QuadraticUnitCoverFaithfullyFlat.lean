module

public import E11Paper1.QuadraticUnitEtaleCover
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)

/-- Monicity, rather than a domain assumption, gives injective coefficients. -/
theorem quadraticUnitCover_coefficient_injective :
    Function.Injective (algebraMap B (QuadraticUnitCover u)) := by
  nontriviality B
  have hc (b : B) : C b %ₘ quadraticUnitPolynomial u = C b := by
    apply (modByMonic_eq_self_iff (quadraticUnitPolynomial_monic u)).mpr
    apply lt_of_le_of_lt degree_C_le
    rw [quadraticUnitPolynomial, degree_X_pow_sub_C (by decide : 0 < (2 : ℕ))]
    norm_num
  intro a b hab
  have h := congrArg
    (fun x => (AdjoinRoot.modByMonicHom (quadraticUnitPolynomial_monic u) x).coeff 0) hab
  change (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ (C a))).coeff 0 =
    (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ (C b))).coeff 0 at h
  simpa only [AdjoinRoot.modByMonicHom_mk, hc, coeff_C_zero] using h

/-- The unit-root cover is surjective even over a nonreduced coefficient ring. -/
theorem quadraticUnitCoverMap_surjective_general : Surjective (quadraticUnitCoverMap u) := by
  letI : Module.Finite B (QuadraticUnitCover u) :=
    (quadraticUnitPolynomial_monic u).finite_adjoinRoot
  rw [surjective_iff]
  change Function.Surjective (PrimeSpectrum.comap (algebraMap B (QuadraticUnitCover u)))
  exact (algebraMap_isIntegral_iff.mpr
    (inferInstance : Algebra.IsIntegral B (QuadraticUnitCover u))).comap_surjective
      (quadraticUnitCover_coefficient_injective u)

theorem quadraticUnitCoverMap_fpqc [Invertible (2 : B)] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (quadraticUnitCoverMap u) := by
  letI := quadraticUnitCoverMap_etale u
  exact ⟨⟨quadraticUnitCoverMap_surjective_general u, inferInstance⟩, inferInstance⟩

end
end E11Paper1

module

public import E11Paper1.OriginalFinalLaurentFraction
public import E11Paper1.QuadraticRootDivisor
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace OriginalSmoothTargetDenominator

private theorem regular_quotient_of_prime {R : Type} [CommRing R] [IsDomain R]
    {p F : R} (hp : Prime p) (hF : ¬ p ∣ F) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {F}) p) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  change Ideal.Quotient.mk (Ideal.span {F}) p * x =
    Ideal.Quotient.mk (Ideal.span {F}) p * y at hxy
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {F}) (x - y)
  have hz : Ideal.Quotient.mk (Ideal.span {F}) (p * a) = 0 := by
    rw [map_mul, ha, mul_sub, hxy, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hd : p ∣ F * b := ⟨a, hb.symm⟩
  obtain ⟨c, rfl⟩ := (hp.dvd_mul.mp hd).resolve_left hF
  have he : a = F * c := mul_left_cancel₀ hp.ne_zero (by
    calc
      p * a = F * (p * c) := hb
      _ = p * (F * c) := by ac_rfl)
  apply sub_eq_zero.mp
  rw [← ha, he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right F c))

private abbrev Coeff := MvPolynomial (Fin 4) ℂ

private def central : Coeff := ∏ k : Fin 4, MvPolynomial.X k

private def equation (i : Fin 10) : Coeff[X] :=
  rawAffinePencilPolynomial central (originalPencilSmoothSparsePolynomial i)

private theorem coordinate_not_dvd_sparse (i : Fin 10) (k : Fin 4) :
    ¬ (MvPolynomial.X k : Coeff) ∣ originalPencilSmoothSparsePolynomial i := by
  rintro ⟨a, ha⟩
  have h := congrArg MvPolynomial.constantCoeff ha
  simp [originalPencilSmoothSparsePolynomial_origin] at h

private theorem coordinate_not_dvd_equation (i : Fin 10) (k : Fin 4) :
    ¬ C (MvPolynomial.X k : Coeff) ∣ equation i := by
  intro h
  have h₁ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h 1
  have hc : (equation i).coeff 1 = originalPencilSmoothSparsePolynomial i := by
    simp [equation, rawAffinePencilPolynomial]
  exact coordinate_not_dvd_sparse i k (hc ▸ h₁)

private theorem parameter_not_dvd_equation (i : Fin 10) : ¬ X ∣ equation i := by
  rw [Polynomial.X_dvd_iff]
  have hc : (equation i).coeff 0 = central := by
    simp [equation, rawAffinePencilPolynomial]
  rw [hc, central]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero k

private theorem base_parameter_regular (i : Fin 10) :
    IsRegular (originalPencilChartParameter i.succ) := by
  apply isRegular_of_ringEquiv (originalPencilSmoothChartEquiv i).toRingEquiv
  change IsRegular (originalPencilSmoothChartEquiv i (originalPencilChartParameter i.succ))
  rw [originalPencilSmoothChartEquiv_parameter]
  exact regular_quotient_of_prime Polynomial.prime_X (parameter_not_dvd_equation i)

def baseCoordinate (i : Fin 10) (k : Fin 4) : OriginalPencilChartAlgebra i.succ :=
  Ideal.Quotient.mk _ (C ((originalPencilSmoothCoefficientEquiv i).symm (MvPolynomial.X k)))

theorem base_coordinate_regular (i : Fin 10) (k : Fin 4) : IsRegular (baseCoordinate i k) := by
  apply isRegular_of_ringEquiv (originalPencilSmoothChartEquiv i).toRingEquiv
  change IsRegular (originalPencilSmoothChartEquiv i (baseCoordinate i k))
  rw [baseCoordinate, originalPencilSmoothChartEquiv_coefficient, AlgEquiv.apply_symm_apply]
  exact regular_quotient_of_prime (Polynomial.prime_C_iff.mpr (MvPolynomial.X_prime : Prime (MvPolynomial.X k : Coeff)))
    (coordinate_not_dvd_equation i k)

private theorem quadratic_of_regular {A : Type} [CommRing A] (q : A) {a : A}
    (ha : IsRegular a) : IsRegular (AdjoinRoot.of (X ^ 2 - C q) a) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  change AdjoinRoot.of (X ^ 2 - C q) a * x = AdjoinRoot.of (X ^ 2 - C q) a * y at hxy
  obtain ⟨b, c, hb⟩ := quadraticEquation_exists_linear q (x - y)
  have h : AdjoinRoot.of (X ^ 2 - C q) (a * b) +
      AdjoinRoot.of (X ^ 2 - C q) (a * c) * AdjoinRoot.root (X ^ 2 - C q) = 0 := by
    rw [map_mul, map_mul, mul_assoc, ← mul_add, ← hb, mul_sub, hxy, sub_self]
  obtain ⟨hab, hac⟩ := quadraticEquation_linear_eq_zero q _ _ h
  have hb₀ : b = 0 := ha.left (by simpa only [mul_zero] using hab)
  have hc₀ : c = 0 := ha.left (by simpa only [mul_zero] using hac)
  exact sub_eq_zero.mp (by simp [hb, hb₀, hc₀])

def coordinate (i : Fin 10) (k : Fin 4) : OriginalFinalNormalizationCharts.ChartRing (some i) :=
  AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ)) (baseCoordinate i k)

def root (i : Fin 10) : OriginalFinalNormalizationCharts.ChartRing (some i) :=
  OriginalFinalNormalizationCharts.rootMap (some i) X

theorem root_regular (i : Fin 10) : IsRegular (root i) := by
  change IsRegular (quadraticRootParameterHom _ (originalPencilChartParameter i.succ) X)
  rw [quadraticRootParameterHom_X]
  exact quadraticEquation_root_isRegular (base_parameter_regular i)

theorem coordinate_regular (i : Fin 10) (k : Fin 4) : IsRegular (coordinate i k) :=
  quadratic_of_regular _ (base_coordinate_regular i k)

def denominator (i : Fin 10) : OriginalFinalNormalizationCharts.ChartRing (some i) :=
  root i * ∏ k : Fin 4, coordinate i k

theorem denominator_regular (i : Fin 10) : IsRegular (denominator i) :=
  (root_regular i).mul (OriginalSectorGraphEmbeddings.regular_prod Finset.univ
    (coordinate i) (fun k _ => coordinate_regular i k))

/-- This principal localization preserves the actual unlocalized target ring. -/
theorem localization_injective (i : Fin 10) :
    Function.Injective (algebraMap (OriginalFinalNormalizationCharts.ChartRing (some i))
      (Localization.Away (denominator i))) := by
  apply (IsLocalization.injective_iff_isRegular
    (S := Localization.Away (denominator i)) (Submonoid.powers (denominator i))).mpr
  rintro ⟨_, n, rfl⟩
  exact (denominator_regular i).pow n

end OriginalSmoothTargetDenominator
end
end E11Paper1

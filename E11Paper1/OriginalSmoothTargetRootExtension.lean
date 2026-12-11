module

public import E11Paper1.OriginalExceptionalIntegralLift
public import E11Paper1.SmoothPatternCentralFiberCharts
public import E11Paper1.ReducedDivisorIntegralExtension

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 60000

namespace OriginalSmoothTargetRootExtension

private def fibreHom {R : Type} [CommRing R] (a b : R) :
    AdjoinRoot (rawAffinePencilPolynomial a b) →+* R ⧸ Ideal.span {a} :=
  AdjoinRoot.lift (Ideal.Quotient.mk _) 0 (by simp [rawAffinePencilPolynomial])

private theorem fibreHom_ker {R : Type} [CommRing R] (a b : R) :
    RingHom.ker (fibreHom a b) = Ideal.span {AdjoinRoot.root (rawAffinePencilPolynomial a b)} := by
  let F := rawAffinePencilPolynomial a b
  let mk := AdjoinRoot.mk F
  apply le_antisymm
  · intro y hy
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := F) y
    rw [RingHom.mem_ker] at hy
    change AdjoinRoot.lift _ 0 _ (AdjoinRoot.mk F p) = 0 at hy
    rw [AdjoinRoot.lift_mk, eval₂_at_zero, Ideal.Quotient.eq_zero_iff_mem] at hy
    have hc : a ∣ p.coeff 0 := Ideal.mem_span_singleton.mp hy
    obtain ⟨c, hpc⟩ := hc
    have hf : mk (C a + X * C b) = 0 := AdjoinRoot.mk_self
    have ha : mk (C a) = -(mk X * mk (C b)) := by
      rw [map_add, map_mul] at hf
      exact eq_neg_of_add_eq_zero_left hf
    apply Ideal.mem_span_singleton.mpr
    change mk X ∣ mk p
    refine ⟨mk p.divX - mk (C b) * mk (C c), ?_⟩
    have hp := congrArg mk (X_mul_divX_add p)
    simp only [map_add, map_mul] at hp
    rw [← hp, hpc, Polynomial.C_mul, map_mul, ha]
    ring
  · rw [Ideal.span_le]
    rintro x rfl
    change AdjoinRoot.root F ∈ RingHom.ker (fibreHom a b)
    exact RingHom.mem_ker.mpr (AdjoinRoot.lift_root _)

private theorem raw_parameter_radical {R : Type} [CommRing R] (a b : R)
    (ha : (Ideal.span {a}).IsRadical) :
    (Ideal.span {AdjoinRoot.root (rawAffinePencilPolynomial a b)}).IsRadical := by
  haveI : IsReduced (R ⧸ Ideal.span {a}) := (Ideal.isRadical_iff_quotient_reduced _).mp ha
  rw [← fibreHom_ker]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hn⟩)

private theorem chart_parameter_radical (i : Fin 10) :
    (Ideal.span {originalPencilChartParameter i.succ}).IsRadical := by
  let e := (originalPencilSmoothChartEquiv i).toRingEquiv
  let p := originalPencilChartParameter i.succ
  let t := AdjoinRoot.root (rawAffinePencilPolynomial
    (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
    (originalPencilSmoothSparsePolynomial i))
  have he : e p = t := originalPencilSmoothChartEquiv_parameter i
  have ht : (Ideal.span {t}).IsRadical :=
    raw_parameter_radical _ _ (span_prod_X_isRadical ℂ)
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hd : t ∣ e x ^ n := by
    rw [← he, ← map_pow]
    exact map_dvd e (Ideal.mem_span_singleton.mp hn)
  have hr : e x ∈ (Ideal.span {t}).radical := ⟨n, Ideal.mem_span_singleton.mpr hd⟩
  have hx' : t ∣ e x := Ideal.mem_span_singleton.mp (ht hr)
  apply Ideal.mem_span_singleton.mpr
  have hh := map_dvd e.symm hx'
  rw [← he, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at hh
  exact hh

/-- The literal root cuts out a reduced divisor on each original smooth
quadratic target chart, before any modification. -/
theorem root_radical (i : Fin 10) :
    (Ideal.span {OriginalSmoothTargetDenominator.root i}).IsRadical := by
  have h := quadraticEquation_root_isRadical (chart_parameter_radical i)
  change (Ideal.span ({quadraticRootParameterHom _ (originalPencilChartParameter i.succ) X} :
    Set (QuadraticEquationAlgebra (originalPencilChartParameter i.succ)))).IsRadical
  rw [quadraticRootParameterHom_X]
  exact h

/-- Integral fractions with denominators supported on the original root
extend across the literal central divisor on all ten target charts. -/
theorem integral_extends_across_root (i : Fin 10) :
    IsIntegrallyClosedIn (OriginalFinalNormalizationCharts.ChartRing (some i))
      (Localization.Away (OriginalSmoothTargetDenominator.root i)) :=
  integrallyClosedIn_away_reduced_divisor (OriginalSmoothTargetDenominator.root i)
    (OriginalSmoothTargetDenominator.root_regular i) (root_radical i)

private theorem integral_mem_range_of_base_equiv {R A : Type*} [CommRing R] [CommRing A]
    (e : R ≃+* A) (h : AwayIntegrallyClosed R)
    (z : FractionRing A) (hz : IsIntegral A z) :
    ∃ a : A, algebraMap A (FractionRing A) a = z := by
  let f : FractionRing R ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv e
  let g : FractionRing A ≃+* FractionRing R := IsFractionRing.ringEquivOfRingEquiv e.symm
  have he : f.symm = g := IsFractionRing.ringEquivOfRingEquiv_symm e
  have hg : g.toRingHom.comp (algebraMap A (FractionRing A)) =
      (algebraMap R (FractionRing R)).comp e.symm.toRingHom :=
    RingHom.ext (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm)
  have hi := RingHom.IsIntegralElem.map hz g.toRingHom
  rw [hg] at hi
  have hi' : IsIntegral R (g z) := RingHom.IsIntegralElem.of_comp hi
  let hR := h.isIntegrallyClosedIn (FractionRing R) (nonZeroDivisors R) le_rfl
  obtain ⟨r, hr⟩ := (isIntegrallyClosedIn_iff.mp hR).2 hi'
  refine ⟨e r, ?_⟩
  apply f.symm.injective
  rw [he]
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm (e r)).trans
    (by rw [RingEquiv.symm_apply_apply]; exact hr)

open OriginalFinalNormalizationCharts (ChartRing Base)
open OriginalSmoothTargetDenominator (root)
open OriginalSmoothLaurentBase (baseEquiv sectionEmbedding sectionEmbedding_injective)

/-- Every integral total fraction on a smooth target comes from the original
target sections once the root-invertible locus is integrally closed. -/
theorem base_fraction_lifts (i : Fin 10)
    (h : AwayIntegrallyClosed (Localization.Away (root i)))
    (z : FractionRing (Base (some i))) (hz : IsIntegral (Base (some i)) z) :
    ∃ a : Base (some i), algebraMap (Base (some i)) (FractionRing (Base (some i))) a = z := by
  have hc : AwayIntegrallyClosed (ChartRing (some i)) :=
    AwayIntegrallyClosed.of_away (root i) (OriginalSmoothTargetDenominator.root_regular i).mem_nonZeroDivisors
      (fun _ hz' => (isIntegrallyClosedIn_iff.mp (integral_extends_across_root i)).2 hz') h
  exact integral_mem_range_of_base_equiv (baseEquiv i) hc z hz

/-- Integral total fractions on each smooth target lift to the source sections. -/
theorem integral_fraction_lifts (i : Fin 10)
    (h : AwayIntegrallyClosed (Localization.Away (root i)))
    (z : FractionRing (Base (some i))) (hz : IsIntegral (Base (some i)) z) :
    z ∈ Set.range (sectionEmbedding i) := by
  obtain ⟨a, ha⟩ := base_fraction_lifts i h z hz
  exact ⟨algebraMap _ _ a, ((sectionEmbedding i).commutes a).trans ha⟩

def absoluteSections (i : Fin 10)
    (h : AwayIntegrallyClosed (Localization.Away (root i))) :=
  OriginalFinalNormalizationCharts.absoluteSections (some i) (sectionEmbedding i)
    (sectionEmbedding_injective i) (integral_fraction_lifts i h)

end OriginalSmoothTargetRootExtension
end
end E11Paper1

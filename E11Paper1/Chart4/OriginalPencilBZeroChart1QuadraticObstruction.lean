module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1QuadraticGate

@[expose] public section

/-!
# A residual singularity on the actual four-chart quadratic family

The prequadratic third slope chart is smooth, but its parameter is `t = -w*x3`.
Thus the actual quadratic pullback has equation `s^2 + w*x3 = 0`.
At `(x0,x1,w,x3,t,h2) = (0,zeta,0,0,0,0)`, with `zeta^4 = -1`,
the monic quadratic equation is regular and its differential vanishes.
The literal quadratic family is NOT the final smooth model required by F4.
No claim is made that a further resolution is impossible.
-/

namespace E11Paper1.Chart4
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- A smooth coefficient algebra can acquire a singularity under ramified base change
when its parameter is the negative product of two coordinates vanishing at a point. -/
theorem quadraticProductParameter_not_formallySmooth
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FormallySmooth ℂ A]
    (e : A →+* ℂ) (a b t : A) (ht : t = -a * b) (ha : e a = 0) (hb : e b = 0) :
    ¬ Algebra.FormallySmooth ℂ (QuadraticEquationAlgebra t) := by
  let P := Polynomial A
  let point : P →+* ℂ := Polynomial.eval₂RingHom e 0
  letI : Algebra P ℂ := point.toAlgebra
  haveI : Algebra.FormallySmooth ℂ P := Algebra.FormallySmooth.comp ℂ A P
  have hmono : (X ^ 2 - C t : P).Monic := monic_X_pow_sub_C t (by decide)
  have hshape : (X ^ 2 - C t : P) =
      1 * X * 1 * X + C a * C b := by rw [ht]; simp; ring
  have hcrit := not_formallySmooth_quotient_of_singular_regular_pair ℂ
    (K := ℂ) (⊥ : Ideal P) (X ^ 2 - C t)
    (by intro j hj; rw [Ideal.mem_bot.mp hj, map_zero])
    (by change point (X ^ 2 - C t) = 0; simp [point, eval₂RingHom, ht, ha, hb])
    (by
      intro p hp
      have hp0 : p * (X ^ 2 - C t) = 0 := by simpa using hp
      simpa using hmono.mul_left_eq_zero_iff.mp hp0)
    (by
      intro φ
      rw [hshape]
      exact differential_vanishes_of_two_coordinates_and_pencil φ 1 X 1 X (C a) (C b)
        (by change point X = 0; simp [point, eval₂RingHom])
        (by change point X = 0; simp [point, eval₂RingHom])
        (by change point (C a) = 0; simpa [point, eval₂RingHom] using ha)
        (by change point (C b) = 0; simpa [point, eval₂RingHom] using hb))
  let E : (P ⧸ ((⊥ : Ideal P) ⊔ Ideal.span {X ^ 2 - C t})) ≃ₐ[ℂ]
      QuadraticEquationAlgebra t :=
    Ideal.quotientEquivAlgOfEq ℂ (bot_sup_eq _)
  intro hsmooth
  haveI := hsmooth
  exact hcrit (Algebra.FormallySmooth.of_equiv E.symm)

/-- The prequadratic third slope chart point on the actual B-zero locus. -/
def bZeroChart1ThirdSlopeSingularPointHom : BZeroThirdChartRing .slope →ₐ[ℂ] ℂ :=
  chartQuotLift (bZeroThirdRelations .slope) ![0, bZeroRoot, 0, 0, 0, 0] (by
    intro j
    fin_cases j <;>
      simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
        BZeroSaturationTask.substVar, Function.update, bZeroRoot_pow_four])

/-- On the actual quotient, the old parameter is minus the product w*x3. -/
theorem bZeroChart1ThirdSlope_parameter_product :
    (chartX 4 : BZeroThirdChartRing .slope) = -chartX 2 * chartX 3 := by
  have h : Ideal.Quotient.mk (bZeroThirdIdeal .slope)
      (bZeroThirdRelations .slope 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (bZeroThirdRelation_mem .slope 1)
  have h' : (chartX 2 : BZeroThirdChartRing .slope) * chartX 3 + chartX 4 = 0 := by
    simpa [bZeroThirdRelations, chartX] using h
  linear_combination h'

/-- The ACTUAL third slope quadratic chart algebra is not formally smooth. -/
theorem bZeroChart1QuadChart_thirdSlope_not_formallySmooth :
    ¬ Algebra.FormallySmooth ℂ (BZeroChart1QuadChartRing .thirdSlope) := by
  haveI : Algebra.Smooth ℂ (BZeroThirdChartRing .slope) := bZeroThirdSlopeChart_smooth
  exact quadraticProductParameter_not_formallySmooth
    bZeroChart1ThirdSlopeSingularPointHom.toRingHom
    (chartX 2) (chartX 3) (chartX 4) bZeroChart1ThirdSlope_parameter_product
    (by simp [bZeroChart1ThirdSlopeSingularPointHom, chartQuotLift, chartX])
    (by simp [bZeroChart1ThirdSlopeSingularPointHom, chartQuotLift, chartX])

/-- The literal four-chart quadratic pullback is not smooth over Spec complex numbers.
Further normalization/refinement is necessary; Q1-Q5 does not imply global F4. -/
theorem bZeroChart1QuadraticFamily_not_smooth :
    ¬ Smooth bZeroChart1QuadStructureMap := by
  intro h
  have hc : Smooth (bZeroChart1QuadChartι .thirdSlope ≫ bZeroChart1QuadStructureMap) := by
    infer_instance
  rw [bZeroChart1QuadStructureMap, ← Category.assoc,
    bZeroChart1QuadChartι_parameter, ← Spec.map_comp] at hc
  have heq :
      (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) ≫
        CommRingCat.ofHom (principalParameterHom (R := ℂ)
          (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdSlope)) =
      CommRingCat.ofHom (algebraMap ℂ (BZeroChart1QuadChartRing .thirdSlope)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp [principalParameterHom]
  rw [heq, HasRingHomProperty.Spec_iff (P := @Smooth)] at hc
  haveI : Algebra.Smooth ℂ (BZeroChart1QuadChartRing .thirdSlope) :=
    RingHom.smooth_algebraMap.mp hc
  exact bZeroChart1QuadChart_thirdSlope_not_formallySmooth inferInstance

end
end E11Paper1.Chart4

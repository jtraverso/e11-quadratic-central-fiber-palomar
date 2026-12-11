module

public import E11Paper1.SmoothTwoActiveCharts
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace E11Paper1
open CategoryTheory AlgebraicGeometry
noncomputable section

/- Actual principal-open overlap of the two r=2 charts.
   No glued scheme or complete r=2 sector is claimed in this module. -/

abbrev SmoothTwoOverlapRing (B : Type) [CommRing B] :=
  Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) B)

variable (B : Type) [CommRing B] (u : Bˣ)

def smoothTwoOverlapInclusion :
    MvPolynomial (Fin 2) B →+* SmoothTwoOverlapRing B := algebraMap _ _

def smoothTwoOverlapCoeff : B →+* SmoothTwoOverlapRing B :=
  (smoothTwoOverlapInclusion B).comp MvPolynomial.C

def smoothTwoOverlapA : SmoothTwoOverlapRing B :=
  smoothTwoOverlapInclusion B (MvPolynomial.X 0)

def smoothTwoOverlapBUnit : (SmoothTwoOverlapRing B)ˣ where
  val := smoothTwoOverlapInclusion B (MvPolynomial.X 1)
  inv := IsLocalization.Away.invSelf (MvPolynomial.X 1 : MvPolynomial (Fin 2) B)
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _

def smoothTwoOverlapEvaluation :
    MvPolynomial (Fin 2) B →+* SmoothTwoOverlapRing B :=
  MvPolynomial.eval₂Hom (smoothTwoOverlapCoeff B) (fun j =>
    if j = 0 then smoothTwoOverlapCoeff B (↑u⁻¹ : B) *
      smoothTwoOverlapA B * (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) ^ 2
    else smoothTwoOverlapCoeff B (u : B) *
      (↑(smoothTwoOverlapBUnit B)⁻¹ : SmoothTwoOverlapRing B))

theorem smoothTwoOverlapEvaluation_b_isUnit :
    IsUnit (smoothTwoOverlapEvaluation B u (MvPolynomial.X 1)) := by
  simpa [smoothTwoOverlapEvaluation] using
    (u.isUnit.map (smoothTwoOverlapCoeff B)).mul (smoothTwoOverlapBUnit B)⁻¹.isUnit

def smoothTwoOverlapTransitionHom :
    SmoothTwoOverlapRing B →+* SmoothTwoOverlapRing B :=
  IsLocalization.Away.lift (MvPolynomial.X 1 : MvPolynomial (Fin 2) B)
    (smoothTwoOverlapEvaluation_b_isUnit B u)

theorem smoothTwoOverlapTransitionHom_poly (p : MvPolynomial (Fin 2) B) :
    smoothTwoOverlapTransitionHom B u (smoothTwoOverlapInclusion B p) =
      smoothTwoOverlapEvaluation B u p :=
  IsLocalization.Away.lift_eq _ _ p

@[simp] theorem smoothTwoOverlapTransitionHom_coeff (c : B) :
    smoothTwoOverlapTransitionHom B u (smoothTwoOverlapCoeff B c) =
      smoothTwoOverlapCoeff B c := by
  change smoothTwoOverlapTransitionHom B u
    (smoothTwoOverlapInclusion B (MvPolynomial.C c)) = _
  rw [smoothTwoOverlapTransitionHom_poly]
  simp [smoothTwoOverlapEvaluation]

@[simp] theorem smoothTwoOverlapTransitionHom_a :
    smoothTwoOverlapTransitionHom B u (smoothTwoOverlapA B) =
      smoothTwoOverlapCoeff B (↑u⁻¹ : B) * smoothTwoOverlapA B *
        (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) ^ 2 := by
  change smoothTwoOverlapTransitionHom B u
    (smoothTwoOverlapInclusion B (MvPolynomial.X 0)) = _
  rw [smoothTwoOverlapTransitionHom_poly]
  simp [smoothTwoOverlapEvaluation]

@[simp] theorem smoothTwoOverlapTransitionHom_b :
    smoothTwoOverlapTransitionHom B u
      (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) =
      smoothTwoOverlapCoeff B (u : B) *
        (↑(smoothTwoOverlapBUnit B)⁻¹ : SmoothTwoOverlapRing B) := by
  change smoothTwoOverlapTransitionHom B u
    (smoothTwoOverlapInclusion B (MvPolynomial.X 1)) = _
  rw [smoothTwoOverlapTransitionHom_poly]
  simp [smoothTwoOverlapEvaluation]

@[simp] theorem smoothTwoOverlapTransitionHom_b_inv :
    smoothTwoOverlapTransitionHom B u
      (↑(smoothTwoOverlapBUnit B)⁻¹ : SmoothTwoOverlapRing B) =
      smoothTwoOverlapCoeff B (↑u⁻¹ : B) *
        (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) := by
  have h : Units.map (smoothTwoOverlapTransitionHom B u).toMonoidHom
      (smoothTwoOverlapBUnit B) =
      Units.map (smoothTwoOverlapCoeff B).toMonoidHom u * (smoothTwoOverlapBUnit B)⁻¹ := by
    apply Units.ext
    exact smoothTwoOverlapTransitionHom_b B u
  have hi := congrArg (fun v : (SmoothTwoOverlapRing B)ˣ =>
    (↑v⁻¹ : SmoothTwoOverlapRing B)) h
  simpa [mul_comm] using hi

private theorem smoothTwoOverlap_units_cancel :
    smoothTwoOverlapCoeff B (↑u⁻¹ : B) * smoothTwoOverlapCoeff B (u : B) = 1 := by
  rw [← map_mul]
  simp

theorem smoothTwoOverlapTransitionHom_involutive :
    (smoothTwoOverlapTransitionHom B u).comp (smoothTwoOverlapTransitionHom B u) =
      RingHom.id (SmoothTwoOverlapRing B) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (MvPolynomial.X 1 : MvPolynomial (Fin 2) B))
  apply MvPolynomial.ringHom_ext
  · intro c
    change smoothTwoOverlapTransitionHom B u
      (smoothTwoOverlapTransitionHom B u (smoothTwoOverlapCoeff B c)) = _
    simp only [smoothTwoOverlapTransitionHom_coeff]
    rfl
  · intro j
    fin_cases j
    · change smoothTwoOverlapTransitionHom B u
        (smoothTwoOverlapTransitionHom B u (smoothTwoOverlapA B)) = smoothTwoOverlapA B
      simp only [smoothTwoOverlapTransitionHom_a, map_mul, map_pow,
        smoothTwoOverlapTransitionHom_coeff, smoothTwoOverlapTransitionHom_b]
      calc
        _ = smoothTwoOverlapA B *
          ((smoothTwoOverlapCoeff B (↑u⁻¹ : B) * smoothTwoOverlapCoeff B (u : B)) *
          ((smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) *
            (↑(smoothTwoOverlapBUnit B)⁻¹ : SmoothTwoOverlapRing B))) ^ 2 := by ring
        _ = smoothTwoOverlapA B := by rw [smoothTwoOverlap_units_cancel]; simp
    · change smoothTwoOverlapTransitionHom B u
        (smoothTwoOverlapTransitionHom B u
          (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B)) = _
      simp only [smoothTwoOverlapTransitionHom_b, map_mul,
        smoothTwoOverlapTransitionHom_coeff, smoothTwoOverlapTransitionHom_b_inv]
      rw [← mul_assoc, mul_comm (smoothTwoOverlapCoeff B (u : B)),
        smoothTwoOverlap_units_cancel]
      simp [smoothTwoOverlapBUnit, smoothTwoOverlapInclusion]

def smoothTwoOverlapTransition :
    SmoothTwoOverlapRing B ≃+* SmoothTwoOverlapRing B where
  toFun := smoothTwoOverlapTransitionHom B u
  invFun := smoothTwoOverlapTransitionHom B u
  left_inv x := RingHom.congr_fun (smoothTwoOverlapTransitionHom_involutive B u) x
  right_inv x := RingHom.congr_fun (smoothTwoOverlapTransitionHom_involutive B u) x
  map_mul' := map_mul _
  map_add' := map_add _

theorem smoothTwoOverlapTransition_parameter :
    smoothTwoOverlapTransitionHom B u
      (smoothTwoOverlapInclusion B (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      smoothTwoOverlapInclusion B (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  simp only [(smoothTwoOverlapInclusion B).map_mul]
  change smoothTwoOverlapTransitionHom B u
    (smoothTwoOverlapA B * (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B)) =
      smoothTwoOverlapA B * (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B)
  rw [map_mul, smoothTwoOverlapTransitionHom_a, smoothTwoOverlapTransitionHom_b]
  calc
    _ = smoothTwoOverlapA B * (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) *
      ((smoothTwoOverlapCoeff B (↑u⁻¹ : B) * smoothTwoOverlapCoeff B (u : B)) *
        ((smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) *
          (↑(smoothTwoOverlapBUnit B)⁻¹ : SmoothTwoOverlapRing B))) := by ring
    _ = _ := by rw [smoothTwoOverlap_units_cancel]; simp


/-- Compatibility is on the full literal quotient, not only its parameter. -/
theorem smoothTwoOverlapTransition_literal :
    (smoothTwoOverlapTransitionHom B u).comp
      ((smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 0).toRingHom) =
    (smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 1).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [show Ideal.Quotient.mk (smoothUnitChartEquationIdeal B 2 u)
        (MvPolynomial.C c) = algebraMap B (SmoothUnitEquationRing B 2 u) c from rfl,
      (smoothTwoUnitChartHom B u 0).commutes, (smoothTwoUnitChartHom B u 1).commutes]
    exact smoothTwoOverlapTransitionHom_coeff B u c
  · intro j
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    cases j with
    | none =>
      change smoothTwoOverlapTransitionHom B u
        (smoothTwoOverlapInclusion B ((smoothTwoUnitChartHom B u 0)
          (smoothUnitEquationS B 2 u))) =
        smoothTwoOverlapInclusion B ((smoothTwoUnitChartHom B u 1)
          (smoothUnitEquationS B 2 u))
      rw [smoothTwoUnitChartHom_s, smoothTwoUnitChartHom_s]
      exact smoothTwoOverlapTransition_parameter B u
    | some j =>
      change smoothTwoOverlapTransitionHom B u
        (smoothTwoOverlapInclusion B ((smoothTwoUnitChartHom B u 0)
          (smoothUnitEquationX B 2 u j))) =
        smoothTwoOverlapInclusion B ((smoothTwoUnitChartHom B u 1)
          (smoothUnitEquationX B 2 u j))
      rw [smoothTwoUnitChartHom_x, smoothTwoUnitChartHom_x]
      fin_cases j
      · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
          ite_true, ite_false,
          (smoothTwoOverlapInclusion B).map_mul, (smoothTwoOverlapInclusion B).map_pow]
        exact smoothTwoOverlapTransitionHom_a B u
      · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          ite_true, ite_false,
          (smoothTwoOverlapInclusion B).map_mul, (smoothTwoOverlapInclusion B).map_pow]
        change smoothTwoOverlapTransitionHom B u
          (smoothTwoOverlapCoeff B (↑u⁻¹ : B) * smoothTwoOverlapA B *
            (smoothTwoOverlapBUnit B : SmoothTwoOverlapRing B) ^ 2) = smoothTwoOverlapA B
        have h := RingHom.congr_fun (smoothTwoOverlapTransitionHom_involutive B u)
          (smoothTwoOverlapA B)
        change smoothTwoOverlapTransitionHom B u
          (smoothTwoOverlapTransitionHom B u (smoothTwoOverlapA B)) = smoothTwoOverlapA B at h
        rw [smoothTwoOverlapTransitionHom_a] at h
        exact h

theorem smoothTwoOverlapTransition_literal_reverse :
    (smoothTwoOverlapTransitionHom B u).comp
      ((smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 1).toRingHom) =
    (smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 0).toRingHom := by
  rw [← smoothTwoOverlapTransition_literal B u, ← RingHom.comp_assoc,
    smoothTwoOverlapTransitionHom_involutive, RingHom.id_comp]

theorem smoothTwoOriginalOverlapTransition_literal {R : Type} [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    (smoothTwoOverlapTransitionHom (SmoothSpectatorCoefficients R 2)
      (smoothSpectatorUnit R 2)).comp
      ((smoothTwoOverlapInclusion (SmoothSpectatorCoefficients R 2)).comp
        (smoothTwoOriginalChartHom e 0)) =
    (smoothTwoOverlapInclusion (SmoothSpectatorCoefficients R 2)).comp
      (smoothTwoOriginalChartHom e 1) := by
  apply RingHom.ext
  intro x
  have h := RingHom.congr_fun
    (smoothTwoOverlapTransition_literal (SmoothSpectatorCoefficients R 2)
      (smoothSpectatorUnit R 2)) ((smoothOriginalSpectatorAlgEquiv R e).toRingHom x)
  simpa only [RingHom.comp_apply, smoothTwoOriginalChartHom] using h

theorem smoothTwoOverlapTransition_full_parameter :
    (smoothTwoOverlapTransitionHom B u).comp
      ((smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartParameterHom B).toRingHom) =
    (smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartParameterHom B).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smoothTwoUnitChartParameterHom, Polynomial.aeval_C]
    exact smoothTwoOverlapTransitionHom_coeff B u c
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smoothTwoUnitChartParameterHom, Polynomial.aeval_X]
    exact smoothTwoOverlapTransition_parameter B u

def smoothTwoOverlapOpen :
    Spec (CommRingCat.of (SmoothTwoOverlapRing B)) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin 2) B)) :=
  Spec.map (CommRingCat.ofHom (smoothTwoOverlapInclusion B))

theorem smoothTwoOverlapOpen_isOpenImmersion :
    IsOpenImmersion (smoothTwoOverlapOpen B) := by
  exact Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (MvPolynomial (Fin 2) B)) (MvPolynomial.X 1)

def smoothTwoOverlapSpecIso :
    Spec (CommRingCat.of (SmoothTwoOverlapRing B)) ≅
      Spec (CommRingCat.of (SmoothTwoOverlapRing B)) :=
  Scheme.Spec.mapIso (smoothTwoOverlapTransition B u).toCommRingCatIso.op

theorem smoothTwoOverlapSpecIso_over_literal :
    (smoothTwoOverlapSpecIso B u).hom ≫ smoothTwoOverlapOpen B ≫
        smoothTwoUnitRefinementSpecMap B u 0 =
      smoothTwoOverlapOpen B ≫ smoothTwoUnitRefinementSpecMap B u 1 := by
  change Spec.map (CommRingCat.ofHom (smoothTwoOverlapTransitionHom B u)) ≫
    Spec.map (CommRingCat.ofHom (smoothTwoOverlapInclusion B)) ≫
    Spec.map (CommRingCat.ofHom (smoothTwoUnitChartHom B u 0).toRingHom) =
    Spec.map (CommRingCat.ofHom (smoothTwoOverlapInclusion B)) ≫
    Spec.map (CommRingCat.ofHom (smoothTwoUnitChartHom B u 1).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact smoothTwoOverlapTransition_literal B u

/-- Whole actual-overlap gate: constructed transition, inverse, genuine open
immersion, full literal and full parameter compatibility. No glued scheme
or SNC conclusion is supplied by this gate. -/
theorem smoothTwoActiveOverlap_complete :
    ((smoothTwoOverlapTransitionHom B u).comp (smoothTwoOverlapTransitionHom B u) =
      RingHom.id (SmoothTwoOverlapRing B)) ∧
    IsOpenImmersion (smoothTwoOverlapOpen B) ∧
    ((smoothTwoOverlapTransitionHom B u).comp
      ((smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 0).toRingHom) =
      (smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartHom B u 1).toRingHom) ∧
    ((smoothTwoOverlapTransitionHom B u).comp
      ((smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartParameterHom B).toRingHom) =
      (smoothTwoOverlapInclusion B).comp (smoothTwoUnitChartParameterHom B).toRingHom) :=
  ⟨smoothTwoOverlapTransitionHom_involutive B u,
    smoothTwoOverlapOpen_isOpenImmersion B, smoothTwoOverlapTransition_literal B u,
    smoothTwoOverlapTransition_full_parameter B u⟩

end
end E11Paper1

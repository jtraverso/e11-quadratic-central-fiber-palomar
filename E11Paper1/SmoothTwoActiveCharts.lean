module

public import E11Paper1.SmoothOneActiveConsumer
public import E11Paper1.AffinePrincipalZeroFiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial

/- Explicit two-active resolution charts. Each chart is B[a,b], with
   original s=a*b, x_i=a, x_other=u^{-1}*a*b^2.
   This module does NOT yet glue the two charts or claim complete T1-F. -/

variable (B : Type) [CommRing B] (u : Bˣ)

def smoothTwoUnitChartEvaluation (i : Fin 2) :
    MvPolynomial (Option (Fin 2)) B →ₐ[B] MvPolynomial (Fin 2) B :=
  MvPolynomial.aeval (fun
    | none => MvPolynomial.X 0 * MvPolynomial.X 1
    | some j => if j = i then MvPolynomial.X 0 else
      MvPolynomial.C (↑u⁻¹ : B) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2)

theorem smoothTwoUnitChartEvaluation_equation (i : Fin 2) :
    smoothTwoUnitChartEvaluation B u i (smoothUnitChartEquationPolynomial B 2 u) = 0 := by
  have hu : (MvPolynomial.C (u : B) : MvPolynomial (Fin 2) B) *
      MvPolynomial.C (↑u⁻¹ : B) = 1 := by
    rw [← MvPolynomial.C_mul]
    simp
  have h (a b : MvPolynomial (Fin 2) B) :
      (a * b) ^ 2 - MvPolynomial.C (u : B) *
        (a * (MvPolynomial.C (↑u⁻¹ : B) * a * b ^ 2)) = 0 := by
    calc
      _ = (1 - MvPolynomial.C (u : B) * MvPolynomial.C (↑u⁻¹ : B)) *
        a ^ 2 * b ^ 2 := by ring
      _ = 0 := by rw [hu]; simp
  fin_cases i <;>
    simpa [smoothTwoUnitChartEvaluation, smoothUnitChartEquationPolynomial,
      Fin.prod_univ_two, mul_comm] using h (MvPolynomial.X 0) (MvPolynomial.X 1)

def smoothTwoUnitChartHom (i : Fin 2) :
    SmoothUnitEquationRing B 2 u →ₐ[B] MvPolynomial (Fin 2) B :=
  Ideal.Quotient.liftₐ _ (smoothTwoUnitChartEvaluation B u i) (by
    have hI : smoothUnitChartEquationIdeal B 2 u ≤
        RingHom.ker (smoothTwoUnitChartEvaluation B u i).toRingHom := by
      apply Ideal.span_le.mpr
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact smoothTwoUnitChartEvaluation_equation B u i
    exact fun a ha => hI ha)

theorem smoothTwoUnitChartHom_s (i : Fin 2) :
    smoothTwoUnitChartHom B u i (smoothUnitEquationS B 2 u) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  change smoothTwoUnitChartEvaluation B u i (MvPolynomial.X none) = _
  simp [smoothTwoUnitChartEvaluation]

theorem smoothTwoUnitChartHom_x (i j : Fin 2) :
    smoothTwoUnitChartHom B u i (smoothUnitEquationX B 2 u j) =
      if j = i then MvPolynomial.X 0 else
        MvPolynomial.C (↑u⁻¹ : B) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  change smoothTwoUnitChartEvaluation B u i (MvPolynomial.X (some j)) = _
  simp [smoothTwoUnitChartEvaluation]

def smoothTwoUnitParameterHom :
    Polynomial B →ₐ[B] SmoothUnitEquationRing B 2 u :=
  Polynomial.aeval (smoothUnitEquationS B 2 u)

def smoothTwoUnitChartParameterHom :
    Polynomial B →ₐ[B] MvPolynomial (Fin 2) B :=
  Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1)

theorem smoothTwoUnitChartHom_comp_parameter (i : Fin 2) :
    (smoothTwoUnitChartHom B u i).comp (smoothTwoUnitParameterHom B u) =
      smoothTwoUnitChartParameterHom B := by
  apply Polynomial.algHom_ext
  simpa [smoothTwoUnitParameterHom, smoothTwoUnitChartParameterHom] using
    smoothTwoUnitChartHom_s B u i

def smoothTwoOriginalChartHom {R : Type} [CommRing R] (e : Fin 4 ≃ Fin 2 ⊕ Fin 2)
    (i : Fin 2) :
    SmoothOriginalSpectatorOpenRing R e →+*
      MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2) :=
  (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
    (smoothSpectatorUnit R 2) i).toRingHom.comp
      (smoothOriginalSpectatorAlgEquiv R e).toRingHom

theorem smoothTwoOriginalChartHom_s {R : Type} [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (i : Fin 2) :
    smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationS R)) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  change (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
    (smoothSpectatorUnit R 2) i) ((smoothOriginalSpectatorAlgEquiv R e)
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationS R))) = _
  rw [smoothOriginalSpectatorAlgEquiv_s]
  exact smoothTwoUnitChartHom_s _ _ i

theorem smoothTwoOriginalChartHom_active {R : Type} [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (i j : Fin 2) :
    smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inl j)))) =
      if j = i then MvPolynomial.X 0 else
        MvPolynomial.C (↑((smoothSpectatorUnit R 2)⁻¹) : SmoothSpectatorCoefficients R 2) *
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  change (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
    (smoothSpectatorUnit R 2) i) ((smoothOriginalSpectatorAlgEquiv R e)
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inl j))))) = _
  rw [smoothOriginalSpectatorAlgEquiv_active]
  exact smoothTwoUnitChartHom_x _ _ i j

theorem smoothTwoOriginalChartHom_spectator {R : Type} [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (i j : Fin 2) :
    smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inr j)))) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 2) R)
        (SmoothSpectatorCoefficients R 2) (MvPolynomial.X j)) := by
  change (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
    (smoothSpectatorUnit R 2) i) ((smoothOriginalSpectatorAlgEquiv R e)
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inr j))))) = _
  rw [smoothOriginalSpectatorAlgEquiv_spectator]
  exact (smoothTwoUnitChartHom _ _ i).commutes _

theorem smoothTwoOriginalChartHom_comp_parameter {R : Type} [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (i : Fin 2) :
    (smoothTwoOriginalChartHom e i).comp (smoothOriginalLocalizedParameterHom R e).toRingHom =
      Polynomial.eval₂RingHom
        ((MvPolynomial.C : SmoothSpectatorCoefficients R 2 →+*
          MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2)).comp
          (algebraMap R (SmoothSpectatorCoefficients R 2)))
        (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
      smoothOriginalLocalizedParameterHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Polynomial.aeval_C, Polynomial.eval₂_C]
    change (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
      (smoothSpectatorUnit R 2) i)
      ((smoothOriginalSpectatorAlgEquiv R e) (algebraMap R _ r)) = _
    rw [(smoothOriginalSpectatorAlgEquiv R e).commutes r]
    change (smoothTwoUnitChartHom (SmoothSpectatorCoefficients R 2)
      (smoothSpectatorUnit R 2) i)
      (algebraMap (SmoothSpectatorCoefficients R 2) _
        (algebraMap R (SmoothSpectatorCoefficients R 2) r)) = _
    exact (smoothTwoUnitChartHom _ _ i).commutes _
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
      smoothOriginalLocalizedParameterHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Polynomial.aeval_X, Polynomial.eval₂_X]
    exact smoothTwoOriginalChartHom_s e i

def smoothTwoUnitRefinementSpecMap (i : Fin 2) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) B)) ⟶
      Spec (CommRingCat.of (SmoothUnitEquationRing B 2 u)) :=
  Spec.map (CommRingCat.ofHom (smoothTwoUnitChartHom B u i).toRingHom)

def smoothTwoUnitParameterSpecMap :
    Spec (CommRingCat.of (SmoothUnitEquationRing B 2 u)) ⟶
      Spec (CommRingCat.of (Polynomial B)) :=
  Spec.map (CommRingCat.ofHom (smoothTwoUnitParameterHom B u).toRingHom)

def smoothTwoUnitChartParameterSpecMap :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) B)) ⟶
      Spec (CommRingCat.of (Polynomial B)) :=
  Spec.map (CommRingCat.ofHom (smoothTwoUnitChartParameterHom B).toRingHom)

theorem smoothTwoUnitRefinementSpecMap_over_parameter (i : Fin 2) :
    smoothTwoUnitRefinementSpecMap B u i ≫ smoothTwoUnitParameterSpecMap B u =
      smoothTwoUnitChartParameterSpecMap B := by
  unfold smoothTwoUnitRefinementSpecMap smoothTwoUnitParameterSpecMap
    smoothTwoUnitChartParameterSpecMap
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom (smoothTwoUnitChartHom_comp_parameter B u i)

theorem smoothTwoUnitChart_structure_smooth :
    Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap B (MvPolynomial (Fin 2) B)))) := by
  letI : Algebra.Smooth B (MvPolynomial (Fin 2) B) := ⟨inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

theorem smoothTwoUnitChartCentralFiber_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)}))))
      (Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := B)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B))))
      (smoothTwoUnitChartParameterSpecMap B)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(Polynomial.X : Polynomial B)})))) := by
  exact principalZeroFiber_isPullback (R := B)
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)

/-- The ACTUAL chart structure map factors through the spectator coefficient scheme. -/
def smoothTwoOriginalChartStructureSpecMap (R : Type) [CommRing R] :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))) ⟶
      Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (R := SmoothSpectatorCoefficients R 2)
    (S := MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))
    (algebraMap (SmoothSpectatorCoefficients R 2)
      (MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2)))) ≫
    Spec.map (CommRingCat.ofHom (R := R) (S := SmoothSpectatorCoefficients R 2)
      (algebraMap R (SmoothSpectatorCoefficients R 2)))

/-- Smooth total space of either ACTUAL four-dimensional spectator chart. -/
theorem smoothTwoOriginalChart_structure_smooth (R : Type) [CommRing R] :
    Smooth (smoothTwoOriginalChartStructureSpecMap R) := by
  haveI := smoothTwoUnitChart_structure_smooth (SmoothSpectatorCoefficients R 2)
  haveI : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap R (SmoothSpectatorCoefficients R 2)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (smoothSpectatorCoefficients_smooth R 2))
  unfold smoothTwoOriginalChartStructureSpecMap
  infer_instance

abbrev SmoothTwoUnitChartCentralFiberRing (B : Type) [CommRing B] :=
  MvPolynomial (Fin 2) B ⧸
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)}

theorem smoothTwoUnitChartBoundaryIdeal_eq_inf [IsDomain B] :
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)} =
      Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) B)} ⊓
        Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B)} := by
  ext p
  simp only [Ideal.mem_inf, Ideal.mem_span_singleton]
  constructor
  · intro hp
    exact ⟨dvd_trans (dvd_mul_right _ _) hp, dvd_trans (dvd_mul_left _ _) hp⟩
  · rintro ⟨⟨c, rfl⟩, hdiv⟩
    have hp : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 2) B) := MvPolynomial.X_prime
    have hnot : ¬ (MvPolynomial.X 1 : MvPolynomial (Fin 2) B) ∣ MvPolynomial.X 0 := by
      rw [MvPolynomial.X_dvd_X]
      decide
    obtain ⟨d, hd⟩ := hp.dvd_mul.mp hdiv |>.resolve_left hnot
    exact ⟨d, by rw [hd]; ring⟩

theorem smoothTwoUnitChartBoundaryIdeal_isRadical [IsDomain B] :
    (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) B)}).IsRadical := by
  rw [smoothTwoUnitChartBoundaryIdeal_eq_inf B]
  have h0 : (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) B)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (0 : Fin 2))).mpr MvPolynomial.X_prime
  have h1 : (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) B)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (1 : Fin 2))).mpr MvPolynomial.X_prime
  exact h0.isRadical.inf h1.isRadical

theorem smoothTwoUnitChartCentralFiber_reduced [IsDomain B] :
    _root_.IsReduced (MvPolynomial (Fin 2) B ⧸
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (smoothTwoUnitChartBoundaryIdeal_isRadical B)

theorem smoothTwoOriginalChartCentralFiber_reduced (K : Type) [Field K] :
    _root_.IsReduced (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients K 2)) := by
  letI := smoothSpectatorCoefficients_domain K 2
  exact smoothTwoUnitChartCentralFiber_reduced (SmoothSpectatorCoefficients K 2)

/-- Parameter on a chart over the ORIGINAL coefficient base, not a renamed base. -/
def smoothTwoOriginalChartParameterSpecMap (R : Type) [CommRing R] :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))) ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
    (MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))))

theorem smoothTwoOriginalChartCentralFiber_isPullback (R : Type) [CommRing R] :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))}))))
      (Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := R)
        (MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2)))))
      (smoothTwoOriginalChartParameterSpecMap R) (polynomialZeroLocusι R) := by
  exact principalZeroFiber_isPullback (R := R)
    (MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2))

/-- Joint consumer of both ACTUAL charts: full original parameter and all
coordinates are fixed, total charts are smooth, and the literal zero fibre
is reduced over a field. This is NOT yet two-chart gluing or intrinsic SNC. -/
theorem smoothTwoActiveCharts_complete (K : Type) [Field K]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    (∀ i : Fin 2, smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing K) (SmoothOriginalSpectatorOpenRing K e)
        (smoothFourEquationS K)) = MvPolynomial.X 0 * MvPolynomial.X 1) ∧
    (∀ i j : Fin 2, smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing K) (SmoothOriginalSpectatorOpenRing K e)
        (smoothFourEquationX K (e.symm (Sum.inl j)))) =
      if j = i then MvPolynomial.X 0 else
        MvPolynomial.C (↑((smoothSpectatorUnit K 2)⁻¹) : SmoothSpectatorCoefficients K 2) *
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ∧
    (∀ i j : Fin 2, smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing K) (SmoothOriginalSpectatorOpenRing K e)
        (smoothFourEquationX K (e.symm (Sum.inr j)))) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 2) K)
        (SmoothSpectatorCoefficients K 2) (MvPolynomial.X j))) ∧
    (∀ i : Fin 2, (smoothTwoOriginalChartHom e i).comp
      (smoothOriginalLocalizedParameterHom K e).toRingHom =
      Polynomial.eval₂RingHom
        ((MvPolynomial.C : SmoothSpectatorCoefficients K 2 →+*
          MvPolynomial (Fin 2) (SmoothSpectatorCoefficients K 2)).comp
          (algebraMap K (SmoothSpectatorCoefficients K 2)))
        (MvPolynomial.X 0 * MvPolynomial.X 1)) ∧
    Smooth (smoothTwoOriginalChartStructureSpecMap K) ∧
    _root_.IsReduced (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients K 2)) :=
  ⟨smoothTwoOriginalChartHom_s e, smoothTwoOriginalChartHom_active e,
    smoothTwoOriginalChartHom_spectator e, smoothTwoOriginalChartHom_comp_parameter e,
    smoothTwoOriginalChart_structure_smooth K, smoothTwoOriginalChartCentralFiber_reduced K⟩

end
end E11Paper1

module

public import E11Paper1.Chart4.OriginalPencilBZeroThirdModification

@[expose] public section

/-!
# The final ordered small B-zero modification: smooth charts covering every closed point

Over the R54 x0-side incidence chart the ordered modification
(blow-up along `(x1, h)`, then along `(x2, h₂)` on the x1-chart) has the three final charts

* the slope chart of the second centre (`BZeroSecondChartRing .slope`),
* the x2-chart and slope chart of the third centre (`BZeroThirdChartRing .x2/.slope`),

and together with the R54 sparse chart these are ALL smooth over `ℂ` (before base change).
We prove that every `ℂ`-point of the x0-side chart is the image of a `ℂ`-point of one of the
three final charts under the ACTUAL composite chart maps.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem bZeroSecond_point_lift (a : Fin 6 → ℂ)
    (h : ∀ j, MvPolynomial.eval a (bZeroIncidenceRelations .x0 j) = 0) :
    ∃ side b, (∀ j, MvPolynomial.eval b (bZeroSecondRelations side j) = 0) ∧
      ∀ i, MvPolynomial.eval b (bZeroSecondSubst side (X i)) = a i := by
  have h0 := h 0
  have h1 := h 1
  simp [bZeroIncidenceRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  by_cases ha1 : a 1 = 0
  · by_cases ha4 : a 4 = 0
    · refine ⟨.slope, ![a 0, 0, a 2, a 3, 0, a 5], ?_, ?_⟩
      · intro j; fin_cases j
        · simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
            BZeroSaturationTask.substVar, Function.update]
          simp [ha1] at h0; linear_combination h0
        · simp [bZeroSecondRelations]
      · intro i; fin_cases i <;>
          simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update, ha1, ha4]
    · have ha5 : a 5 = 0 := by
        have : a 4 * a 5 = 0 := by rw [ha1] at h1; linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left ha4
      refine ⟨.x1, ![a 0, 0, a 2, a 3, a 4, -(a 2 * a 3) / a 4], ?_, ?_⟩
      · intro j; fin_cases j <;>
          simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit]
        · simp [ha1, ha5] at h0; linear_combination h0
        · field_simp; ring
      · intro i; fin_cases i <;>
          simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update, ha1, ha5]
  · refine ⟨.x1, ![a 0, a 1, a 2, a 3, a 4, a 5 / a 1], ?_, ?_⟩
    · intro j; fin_cases j <;>
        simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit]
      · field_simp; linear_combination h0
      · field_simp; linear_combination h1
    · intro i; fin_cases i <;>
        simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]
      field_simp


theorem bZeroThird_point_lift (c : Fin 6 → ℂ)
    (h : ∀ j, MvPolynomial.eval c (bZeroSecondRelations .x1 j) = 0) :
    ∃ side d, (∀ j, MvPolynomial.eval d (bZeroThirdRelations side j) = 0) ∧
      ∀ i, MvPolynomial.eval d (bZeroThirdSubst side (X i)) = c i := by
  have h0 := h 0
  have h1 := h 1
  simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  by_cases hc2 : c 2 = 0
  · by_cases hc4 : c 4 = 0
    · refine ⟨.slope, ![c 0, c 1, 0, c 3, 0, c 5], ?_, ?_⟩
      · intro j; fin_cases j
        · simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
            BZeroSaturationTask.substVar, Function.update]
          simp [hc2] at h0; linear_combination h0
        · simp [bZeroThirdRelations]
      · intro i; fin_cases i <;>
          simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update, hc2, hc4]
    · have hc5 : c 5 = 0 := by
        have : c 4 * c 5 = 0 := by rw [hc2] at h1; linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hc4
      refine ⟨.x2, ![c 0, c 1, 0, c 3, c 4, -c 3 / c 4], ?_, ?_⟩
      · intro j; fin_cases j <;>
          simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit]
        · simp [hc2, hc5] at h0; linear_combination h0
        · field_simp; ring
      · intro i; fin_cases i <;>
          simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update, hc2, hc5]
  · refine ⟨.x2, ![c 0, c 1, c 2, c 3, c 4, c 5 / c 2], ?_, ?_⟩
    · intro j; fin_cases j <;>
        simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit]
      · field_simp; linear_combination h0
      · field_simp; linear_combination h1
    · intro i; fin_cases i <;>
        simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update]
      field_simp


/-- The three final charts over the x0-side chart. -/
inductive BZeroFinalX0Chart
  | secondSlope
  | thirdX2
  | thirdSlope
  deriving DecidableEq

def bZeroFinalRelations : BZeroFinalX0Chart → Fin 2 → BZeroIncidenceAmbient
  | .secondSlope => bZeroSecondRelations .slope
  | .thirdX2 => bZeroThirdRelations .x2
  | .thirdSlope => bZeroThirdRelations .slope

/-- The composite substitution from the x0-side chart coordinates. -/
def bZeroFinalSubst : BZeroFinalX0Chart → BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient
  | .secondSlope => bZeroSecondSubst .slope
  | .thirdX2 => (bZeroThirdSubst .x2).comp (bZeroSecondSubst .x1)
  | .thirdSlope => (bZeroThirdSubst .slope).comp (bZeroSecondSubst .x1)

abbrev BZeroFinalChartRing (c : BZeroFinalX0Chart) :=
  BZeroIncidenceAmbient ⧸ Ideal.span (Set.range (bZeroFinalRelations c))

/-- **Each final chart is smooth over `ℂ`.** -/
theorem bZeroFinalChart_smooth (c : BZeroFinalX0Chart) :
    Algebra.Smooth ℂ (BZeroFinalChartRing c) := by
  cases c
  · exact bZeroSecondSlopeChart_smooth
  · exact bZeroThirdX2Chart_smooth
  · exact bZeroThirdSlopeChart_smooth

/-- The actual composite ring map from the R54 x0-side chart to each final chart. -/
def bZeroFinalChartHom : (c : BZeroFinalX0Chart) →
    BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroFinalChartRing c
  | .secondSlope => bZeroSecondChartHom .slope
  | .thirdX2 => (bZeroThirdChartHom .x2).comp (bZeroSecondChartHom .x1)
  | .thirdSlope => (bZeroThirdChartHom .slope).comp (bZeroSecondChartHom .x1)

theorem bZeroFinalChartHom_mk (c : BZeroFinalX0Chart) (p : BZeroIncidenceAmbient) :
    bZeroFinalChartHom c (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (bZeroFinalSubst c p) := by
  cases c <;> rfl

theorem eval_algHom_apply (φ : BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient)
    (d : Fin 6 → ℂ) (p : BZeroIncidenceAmbient) :
    MvPolynomial.eval d (φ p) = MvPolynomial.eval (fun i => MvPolynomial.eval d (φ (X i))) p := by
  have : (MvPolynomial.aeval d).comp φ =
      MvPolynomial.aeval (fun i => MvPolynomial.eval d (φ (X i))) := by
    apply MvPolynomial.algHom_ext; intro i; simp [MvPolynomial.aeval_eq_eval]
  have := congrArg (fun f => f p) this
  simpa [MvPolynomial.aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using this

/-- **Cover of every closed point.**  Every `ℂ`-point of the R54 x0-side incidence chart is the
image, under the actual composite chart map, of a `ℂ`-point of one of the three smooth final
charts. -/
theorem bZeroFinal_point_cover (a : Fin 6 → ℂ)
    (h : ∀ j, MvPolynomial.eval a (bZeroIncidenceRelations .x0 j) = 0) :
    ∃ c d, (∀ j, MvPolynomial.eval d (bZeroFinalRelations c j) = 0) ∧
      ∀ i, MvPolynomial.eval d (bZeroFinalSubst c (X i)) = a i := by
  obtain ⟨side, b, hb, hba⟩ := bZeroSecond_point_lift a h
  cases side
  · obtain ⟨side', d, hd, hdb⟩ := bZeroThird_point_lift b hb
    have key : ∀ i, MvPolynomial.eval d (bZeroThirdSubst side' (bZeroSecondSubst .x1 (X i))) =
        a i := by
      intro i
      rw [eval_algHom_apply, show (fun j => MvPolynomial.eval d (bZeroThirdSubst side' (X j))) = b
        from funext hdb, hba]
    cases side'
    · exact ⟨.thirdX2, d, hd, key⟩
    · exact ⟨.thirdSlope, d, hd, key⟩
  · exact ⟨.secondSlope, b, hb, hba⟩

/-- Consumer: the final small ordered modification over the R54 B-zero patch. -/
theorem bZeroFinalModification_consumer :
    Algebra.Smooth ℂ (BZeroIncidenceChartRing .sparse) ∧
    (∀ c, Algebra.Smooth ℂ (BZeroFinalChartRing c)) ∧
    (∀ a : Fin 6 → ℂ, (∀ j, MvPolynomial.eval a (bZeroIncidenceRelations .x0 j) = 0) →
      ∃ c d, (∀ j, MvPolynomial.eval d (bZeroFinalRelations c j) = 0) ∧
        ∀ i, MvPolynomial.eval d (bZeroFinalSubst c (X i)) = a i) :=
  ⟨bZeroSparseChart_smooth, bZeroFinalChart_smooth, bZeroFinal_point_cover⟩

/-! ## The x2-chart stays smooth after the literal base change `t = s²` -/

/-- Relations of the x2-chart after the literal base change `t = s²` (coordinate 4 is now `s`). -/
def bZeroThirdX2QuadRelations : Fin 2 → BZeroIncidenceAmbient :=
  fun j => BZeroSaturationTask.substVar 4 (X 4 ^ 2) (bZeroThirdRelations .x2 j)

theorem bZeroThirdX2QuadRelations_eq :
    bZeroThirdX2QuadRelations 0 = X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 +
      X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 - X 0 * X 1 * X 2 * X 5 ∧
    bZeroThirdX2QuadRelations 1 = X 3 + X 4 ^ 2 * X 5 := by
  constructor <;> simp [bZeroThirdX2QuadRelations, bZeroThirdRelations,
    BZeroSaturationTask.ambientSparse_explicit, BZeroSaturationTask.substVar, Function.update]

theorem bZeroThirdX2Quad_minors :
    jacobianMinor bZeroThirdX2QuadRelations (bZeroThirdX2Vars 0) =
      4 * X 0 ^ 3 * (X 1 ^ 4 + X 3 ^ 4) - X 1 * X 2 * X 5 ∧
    jacobianMinor bZeroThirdX2QuadRelations (bZeroThirdX2Vars 1) =
      4 * X 1 ^ 3 * (X 0 ^ 4 + 1) - X 0 * X 2 * X 5 ∧
    jacobianMinor bZeroThirdX2QuadRelations (bZeroThirdX2Vars 2) =
      4 * X 2 ^ 3 - X 0 * X 1 * X 5 ∧
    jacobianMinor bZeroThirdX2QuadRelations (bZeroThirdX2Vars 3) =
      -(X 0 * X 1 * X 2) - X 4 ^ 2 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3) ∧
    jacobianMinor bZeroThirdX2QuadRelations (bZeroThirdX2Vars 4) =
      -(2 * X 4 * X 5 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3)) := by
  obtain ⟨f0, f1⟩ := bZeroThirdX2QuadRelations_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [jacobianMinor, Matrix.det_fin_two]
    simp [f0, f1, bZeroThirdX2Vars, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

/-- **The x2-chart of the third ordered centre remains smooth over `ℂ` after the literal
base change `t = s²`.** -/
theorem bZeroThirdX2QuadChart_smooth :
    Algebra.Smooth ℂ (JacobianQuotient bZeroThirdX2QuadRelations) := by
  refine jacobianQuotient_smooth_of_cover bZeroThirdX2QuadRelations
    bZeroThirdX2Vars bZeroThirdX2Vars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroThirdX2Quad_minors
  obtain ⟨f0, f1⟩ := bZeroThirdX2QuadRelations_eq
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m5 := hall 3
  have m4 := hall 4
  rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e3] at m5; rw [e4] at m4
  have r0 := hrel 0; have r1 := hrel 1
  rw [f0] at r0; rw [f1] at r1
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, aeval_X, map_ofNat, map_one]
    at m0 m1 m2 m5 m4 r0 r1
  have hD3 : 2 * u 3 + 4 * u 0 ^ 4 * u 3 ^ 3 = 0 := by
    have h' : (u 4 * u 5) * (2 * u 3 + 4 * u 0 ^ 4 * u 3 ^ 3) = 0 :=
      mul_two_eq_zero (by linear_combination -m4)
    rcases mul_eq_zero.mp h' with h | h
    · have hx3 : u 3 = 0 := by linear_combination r1 - u 4 * h
      rw [hx3]; ring
    · exact h
  have hP : u 0 * u 1 * u 2 = 0 := by linear_combination -m5 - u 4 ^ 2 * hD3
  have hx2 : u 2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (mul_four_eq_zero (by linear_combination u 2 * m2 + u 5 * hP))
  have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
    mul_four_eq_zero (by linear_combination u 1 * m1 + u 5 * hP)
  rw [hx2] at r0 m0
  exact bZero4_final_contradiction (u 0) (u 1) (u 3) (by linear_combination r0)
    (by linear_combination m0) hD3 h1

end
end E11Paper1.Chart4

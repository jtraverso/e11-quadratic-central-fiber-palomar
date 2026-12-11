module

public import E11Paper1.Chart4.OriginalPencilBZeroModificationSmooth

@[expose] public section

/-!
# The third ordered B-zero centre over the x1-chart, and smoothness of its charts

The x1-chart `C[x0,x1,x2,x3,t,h₂] ⧸ (B - x0*x1*h₂, x2*x3 + t*h₂)` of the second ordered
modification is singular at `(0,ζ,0,0,0,0)` (`bZeroX1Chart_not_formallySmooth_near_thirdCentre`).
We blow it up along `(x2, h₂)`:

* `x2`-chart, coordinates `(x0,x1,x2,x3,t,h₃)`, `h₂ = x2*h₃`:
  relations `B - x0*x1*x2*h₃`, `x3 + t*h₃`;
* slope chart, coordinates `(x0,x1,w,x3,t,h₂)`, `x2 = h₂*w`:
  relations `B(x0,x1,h₂*w,x3) - x0*x1*h₂`, `w*x3 + t`.

Both are ACTUAL unlocalized quotient rings with ACTUAL ring maps from the x1-chart (hence
scheme maps to the R54 patch and to `OriginalPencilGlobalFamily`), and we prove, by the global
Jacobian cover criterion, that BOTH are smooth over `ℂ` (before base change).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

inductive BZeroThirdSide
  | x2
  | slope
  deriving DecidableEq

/-- Relations of the two charts of the blow-up of the x1-chart along `(x2, h₂)`. -/
def bZeroThirdRelations : BZeroThirdSide → Fin 2 → BZeroIncidenceAmbient
  | .x2 => ![bZeroIncidenceAmbientSparse - X 0 * X 1 * X 2 * X 5, X 3 + X 4 * X 5]
  | .slope => ![BZeroSaturationTask.substVar 2 (X 5 * X 2) bZeroIncidenceAmbientSparse -
      X 0 * X 1 * X 5, X 2 * X 3 + X 4]

abbrev bZeroThirdIdeal (side : BZeroThirdSide) : Ideal BZeroIncidenceAmbient :=
  Ideal.span (Set.range (bZeroThirdRelations side))

abbrev BZeroThirdChartRing (side : BZeroThirdSide) :=
  BZeroIncidenceAmbient ⧸ bZeroThirdIdeal side

/-- The blow-up substitution: `h₂ ↦ x2*h₃` (x2-chart), `x2 ↦ h₂*w` (slope chart). -/
def bZeroThirdSubst : BZeroThirdSide → BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient
  | .x2 => BZeroSaturationTask.substVar 5 (X 2 * X 5)
  | .slope => BZeroSaturationTask.substVar 2 (X 5 * X 2)

/-- The exceptional factor of the strict transform. -/
def bZeroThirdExceptional : BZeroThirdSide → BZeroIncidenceAmbient
  | .x2 => X 2
  | .slope => X 5

theorem bZeroThirdRelation_mem (side : BZeroThirdSide) (j : Fin 2) :
    bZeroThirdRelations side j ∈ bZeroThirdIdeal side :=
  Ideal.subset_span ⟨j, rfl⟩

theorem bZeroThirdSubst_first (side : BZeroThirdSide) :
    bZeroThirdSubst side (bZeroSecondRelations .x1 0) = bZeroThirdRelations side 0 := by
  cases side
  · simp [bZeroThirdSubst, bZeroThirdRelations, bZeroSecondRelations,
      BZeroSaturationTask.substVar, BZeroSaturationTask.ambientSparse_explicit,
      Function.update]
    ring
  · simp [bZeroThirdSubst, bZeroThirdRelations, bZeroSecondRelations,
      BZeroSaturationTask.substVar, Function.update]

/-- Strict transform of `x2*x3 + t*h₂`: the exceptional factor times the new relation. -/
theorem bZeroThirdSubst_second (side : BZeroThirdSide) :
    bZeroThirdSubst side (bZeroSecondRelations .x1 1) =
      bZeroThirdExceptional side * bZeroThirdRelations side 1 := by
  cases side
  · simp [bZeroThirdSubst, bZeroThirdRelations, bZeroSecondRelations, bZeroThirdExceptional,
      BZeroSaturationTask.substVar, Function.update]
    ring
  · simp [bZeroThirdSubst, bZeroThirdRelations, bZeroSecondRelations, bZeroThirdExceptional,
      BZeroSaturationTask.substVar, Function.update]
    ring

/-- The actual ring map from the x1-chart of the second modification to each new chart. -/
def bZeroThirdChartHom (side : BZeroThirdSide) :
    BZeroSecondChartRing .x1 →ₐ[ℂ] BZeroThirdChartRing side :=
  Ideal.Quotient.liftₐ (bZeroSecondIdeal .x1)
    ((Ideal.Quotient.mkₐ ℂ (bZeroThirdIdeal side)).comp (bZeroThirdSubst side)) (by
    intro a ha
    have hle : bZeroSecondIdeal .x1 ≤ RingHom.ker ((Ideal.Quotient.mkₐ ℂ
        (bZeroThirdIdeal side)).comp (bZeroThirdSubst side)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change Ideal.Quotient.mk _ (bZeroThirdSubst side (bZeroSecondRelations .x1 j)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      fin_cases j
      · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, bZeroThirdSubst_first]
        exact bZeroThirdRelation_mem side 0
      · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, bZeroThirdSubst_second]
        exact Ideal.mul_mem_left _ _ (bZeroThirdRelation_mem side 1)
    exact hle ha)

theorem bZeroThirdChartHom_mk (side : BZeroThirdSide) (p : BZeroIncidenceAmbient) :
    bZeroThirdChartHom side (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (bZeroThirdSubst side p) := rfl

abbrev BZeroThirdChartScheme (side : BZeroThirdSide) :=
  Spec (CommRingCat.of (BZeroThirdChartRing side))

/-- Actual scheme map of each third-centre chart to the R54 glued patch. -/
def bZeroThirdChartToPatch (side : BZeroThirdSide) :
    BZeroThirdChartScheme side ⟶ BZeroIncidenceGluedFamily :=
  Spec.map (CommRingCat.ofHom (bZeroThirdChartHom side).toRingHom) ≫
    bZeroSecondChartToPatch .x1

/-- Actual scheme map of each third-centre chart to the fixed ORIGINAL global family. -/
def bZeroThirdChartToGlobal (side : BZeroThirdSide) :
    BZeroThirdChartScheme side ⟶ OriginalPencilGlobalFamily :=
  bZeroThirdChartToPatch side ≫ bZeroIncidenceGluedToGlobal

/-- The ORIGINAL parameter `t` is retained: it is coordinate 4 in each new chart. -/
theorem bZeroThirdChartHom_parameter (side : BZeroThirdSide) :
    bZeroThirdChartHom side (bZeroSecondChartHom .x1 (bZeroIncidenceChartParameter .x0)) =
      Ideal.Quotient.mk _ (X 4) := by
  rw [bZeroSecondChartHom_parameter]
  cases side <;> simp [bZeroThirdChartHom_mk, bZeroThirdSubst,
    BZeroSaturationTask.substVar, Function.update]

/-! ## Smoothness of the x2-chart -/

def bZeroThirdX2Vars : Fin 5 → Fin 2 → Fin 6 :=
  ![![0, 3], ![1, 3], ![2, 3], ![5, 3], ![4, 3]]

theorem bZeroThirdX2Vars_injective (i : Fin 5) : Function.Injective (bZeroThirdX2Vars i) := by
  fin_cases i <;> decide

theorem bZeroThirdX2_minors :
    jacobianMinor (bZeroThirdRelations .x2) (bZeroThirdX2Vars 0) =
      4 * X 0 ^ 3 * (X 1 ^ 4 + X 3 ^ 4) - X 1 * X 2 * X 5 ∧
    jacobianMinor (bZeroThirdRelations .x2) (bZeroThirdX2Vars 1) =
      4 * X 1 ^ 3 * (X 0 ^ 4 + 1) - X 0 * X 2 * X 5 ∧
    jacobianMinor (bZeroThirdRelations .x2) (bZeroThirdX2Vars 2) =
      4 * X 2 ^ 3 - X 0 * X 1 * X 5 ∧
    jacobianMinor (bZeroThirdRelations .x2) (bZeroThirdX2Vars 3) =
      -(X 0 * X 1 * X 2) - X 4 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3) ∧
    jacobianMinor (bZeroThirdRelations .x2) (bZeroThirdX2Vars 4) =
      -(X 5 * (2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [jacobianMinor, Matrix.det_fin_two]
    simp [bZeroThirdRelations, bZeroThirdX2Vars,
      BZeroSaturationTask.ambientSparse_explicit, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X]
    ring

theorem bZeroThirdX2_relations :
    bZeroThirdRelations .x2 0 = X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 +
      X 0 ^ 4 * X 3 ^ 4 - X 0 * X 1 * X 2 * X 5 ∧
    bZeroThirdRelations .x2 1 = X 3 + X 4 * X 5 := by
  constructor <;> simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit]

/-- Final common step: no point of a domain has `x1 = z = 0`, `B = 0`, `∂₀B = ∂₃B = 0`. -/
theorem bZero_final_contradiction {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (x0 x3 : D) (r : x3 ^ 2 + 1 + x0 ^ 4 * x3 ^ 4 = 0) (m0 : 4 * x0 ^ 3 * x3 ^ 4 = 0)
    (m3 : 2 * x3 + 4 * x0 ^ 4 * x3 ^ 3 = 0) : False :=
  domain_four_ne_zero (D := D) (by linear_combination 4 * r - 2 * x3 * m3 + x0 * m0)

/-- From `x0*x1*x2 = 0`, `x1⁴(x0⁴x2⁴+1) = 0` and `x2⁴(x0⁴x1⁴+1) = 0`: `x1 = 0` and `x2 = 0`. -/
theorem bZero_two_vanish {D : Type} [CommRing D] [IsDomain D]
    (x0 x1 x2 : D) (hP : x0 * x1 * x2 = 0) (h1 : x1 ^ 4 * (x0 ^ 4 * x2 ^ 4 + 1) = 0)
    (h2 : x2 ^ 4 * (x0 ^ 4 * x1 ^ 4 + 1) = 0) : x1 = 0 ∧ x2 = 0 := by
  have hP4 : x0 ^ 4 * x1 ^ 4 * x2 ^ 4 = 0 := by
    simpa only [mul_pow, zero_pow (by decide : (4 : ℕ) ≠ 0)] using
      congrArg (fun z : D => z ^ (4 : ℕ)) hP
  by_cases hx1 : x1 = 0
  · refine ⟨hx1, ?_⟩
    rw [hx1] at h2
    exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp (by linear_combination h2)
  · exfalso
    have hA : x0 ^ 4 * x2 ^ 4 + 1 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 hx1)
    have : x1 ^ 4 = 0 := by linear_combination x1 ^ 4 * hA - hP4
    exact hx1 (pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this)

/-- **The x2-chart of the third ordered centre is smooth over `ℂ`.** -/
theorem bZeroThirdX2Chart_smooth : Algebra.Smooth ℂ (BZeroThirdChartRing .x2) := by
  refine jacobianQuotient_smooth_of_cover (bZeroThirdRelations .x2)
    bZeroThirdX2Vars bZeroThirdX2Vars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroThirdX2_minors
  obtain ⟨f0, f1⟩ := bZeroThirdX2_relations
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m5 := hall 3
  have m4 := hall 4
  rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e3] at m5; rw [e4] at m4
  have r0 := hrel 0; have r1 := hrel 1
  rw [f0] at r0; rw [f1] at r1
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, aeval_X, map_ofNat, map_one]
    at m0 m1 m2 m5 m4 r0 r1
  have hD3 : 2 * u 3 + 4 * u 0 ^ 4 * u 3 ^ 3 = 0 := by
    rcases mul_eq_zero.mp (neg_eq_zero.mp m4) with h | h
    · have hx3 : u 3 = 0 := by linear_combination r1 - u 4 * h
      rw [hx3]; ring
    · exact h
  have hP : u 0 * u 1 * u 2 = 0 := by linear_combination -m5 - u 4 * hD3
  have hx2 : u 2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (mul_four_eq_zero (by linear_combination u 2 * m2 + u 5 * hP))
  have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
    mul_four_eq_zero (by linear_combination u 1 * m1 + u 5 * hP)
  rw [hx2] at r0 m0
  exact bZero4_final_contradiction (u 0) (u 1) (u 3) (by linear_combination r0)
    (by linear_combination m0) hD3 h1

/-! ## Smoothness of the slope chart -/

def bZeroThirdSlopeVars : Fin 5 → Fin 2 → Fin 6 :=
  ![![0, 4], ![1, 4], ![2, 4], ![3, 4], ![5, 4]]

theorem bZeroThirdSlopeVars_injective (i : Fin 5) :
    Function.Injective (bZeroThirdSlopeVars i) := by
  fin_cases i <;> decide

theorem bZeroThirdSlope_minors :
    jacobianMinor (bZeroThirdRelations .slope) (bZeroThirdSlopeVars 0) =
      4 * X 0 ^ 3 * (X 1 ^ 4 + X 3 ^ 4) - X 1 * X 5 ∧
    jacobianMinor (bZeroThirdRelations .slope) (bZeroThirdSlopeVars 1) =
      4 * X 1 ^ 3 * (X 0 ^ 4 + 1) - X 0 * X 5 ∧
    jacobianMinor (bZeroThirdRelations .slope) (bZeroThirdSlopeVars 2) =
      4 * X 5 * (X 5 * X 2) ^ 3 ∧
    jacobianMinor (bZeroThirdRelations .slope) (bZeroThirdSlopeVars 3) =
      2 * X 3 + 4 * X 0 ^ 4 * X 3 ^ 3 ∧
    jacobianMinor (bZeroThirdRelations .slope) (bZeroThirdSlopeVars 4) =
      4 * X 2 * (X 5 * X 2) ^ 3 - X 0 * X 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [jacobianMinor, Matrix.det_fin_two]
    simp [bZeroThirdRelations, bZeroThirdSlopeVars,
      BZeroSaturationTask.ambientSparse_explicit, BZeroSaturationTask.substVar,
      Function.update, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

theorem bZeroThirdSlope_relation0 :
    bZeroThirdRelations .slope 0 = X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 +
      X 1 ^ 4 + 1 + (X 5 * X 2) ^ 4 + X 0 ^ 4 * X 3 ^ 4 - X 0 * X 1 * X 5 := by
  simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update]

/-- **The slope chart (`x2 = h₂*w`) of the third ordered centre is smooth over `ℂ`.** -/
theorem bZeroThirdSlopeChart_smooth : Algebra.Smooth ℂ (BZeroThirdChartRing .slope) := by
  refine jacobianQuotient_smooth_of_cover (bZeroThirdRelations .slope)
    bZeroThirdSlopeVars bZeroThirdSlopeVars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroThirdSlope_minors
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m3 := hall 3
  have m5 := hall 4
  rw [e0] at m0; rw [e1] at m1; rw [e2] at m2; rw [e3] at m3; rw [e4] at m5
  have r := hrel 0
  rw [bZeroThirdSlope_relation0] at r
  simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat, map_one]
    at m0 m1 m2 m3 m5 r
  have hP : u 0 * u 1 * u 5 = 0 := by linear_combination u 2 * m2 - u 5 * m5
  have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
    mul_four_eq_zero (by linear_combination u 1 * m1 + hP)
  have hz : u 5 * u 2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (mul_four_eq_zero (by linear_combination u 2 * m2))
  have hm0 : 4 * u 0 ^ 3 * (u 1 ^ 4 + u 3 ^ 4) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · have hx1 : u 1 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h
      linear_combination m0 + u 5 * hx1
    · have hx0 : u 0 ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hx5 : u 5 = 0 := by
        have : u 0 * u 5 = 0 := by linear_combination -m1 + 4 * u 1 ^ 3 * h
        exact (mul_eq_zero.mp this).resolve_left hx0
      linear_combination m0 + u 1 * hx5
  exact bZero4_final_contradiction (u 0) (u 1) (u 3)
    (by linear_combination r - (u 5 * u 2) ^ 3 * hz + hP) hm0 m3 h1

end
end E11Paper1.Chart4

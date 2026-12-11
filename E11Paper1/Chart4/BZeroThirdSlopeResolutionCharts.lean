module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1QuadraticGate

@[expose] public section

/-!
# BZERO-THIRDSLOPE-QUADRATIC-RESOLUTION, part 1: the two strict-transform charts

The ACTUAL third-slope quadratic chart is `T = BZeroChart1QuadChartRing .thirdSlope`
(`= A_R[s]/(s² - t)`, `A_R = BZeroThirdChartRing .slope`).  By `bZeroQuadSubstEquiv` it is
identified with the raw quotient `S = ℂ[x0,x1,w,x3,s,h₂] ⧸ (B(x0,x1,h₂w,x3) - x0x1h₂, wx3 + s²)`
(coordinate 4 is now `s`).  We resolve it along the ideal `(w, s)` with the two standard charts:

* `w` chart, coordinates `(x0,x1,w,r,h₂)` (`Fin 5`), `s = w r`, `x3 = -w r²`, relation
  `B(x0,x1,h₂w,-wr²) - x0x1h₂`;
* `s` chart, coordinates `(x0,x1,x3,v,h₂)` (`Fin 5`), `w = s v`, `s = -v x3`, `w = -v² x3`,
  relation `B(x0,x1,-h₂v²x3,x3) - x0x1h₂`.

Both are ACTUAL unlocalized hypersurface quotients of `ℂ[y0,…,y4]`, with ACTUAL ℂ-algebra maps
from `S` (hence from `T`).  Each relation is literally the image of the first relation of `S`
under the chart substitution, and the second relation `wx3 + s²` maps to `0`.  Both charts are
smooth over `ℂ` (global Jacobian cover criterion).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The ambient polynomial ring of the two resolution charts. -/
abbrev BZeroResAmbient := MvPolynomial (Fin 5) ℂ

/-- The two charts of the resolution of the third-slope quadratic chart along `(w, s)`. -/
inductive BZeroResSide
  | w
  | s
  deriving DecidableEq

/-- The actual third-slope quadratic chart algebra `A_R[s]/(s² - t)`. -/
abbrev BZeroThirdSlopeQuadRing := BZeroChart1QuadChartRing .thirdSlope

/-- Its raw quotient presentation after `t ↦ s²` (coordinate 4 is `s`). -/
abbrev BZeroThirdSlopeSubstRing := BZeroQuadSubstRing (bZeroThirdRelations .slope)

/-- The explicit `ℂ`-algebra isomorphism `T ≃ S` (from the accepted R61 sources). -/
abbrev bZeroThirdSlopeSubstEquiv : BZeroThirdSlopeQuadRing ≃ₐ[ℂ] BZeroThirdSlopeSubstRing :=
  bZeroQuadSubstEquiv (bZeroThirdRelations .slope)

/-- The relations of `S`, explicitly. -/
theorem bZeroThirdSlopeSubst_relations :
    bZeroQuadSubstRelations (bZeroThirdRelations .slope) 0 =
      X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + (X 5 * X 2) ^ 4 +
        X 0 ^ 4 * X 3 ^ 4 - X 0 * X 1 * X 5 ∧
    bZeroQuadSubstRelations (bZeroThirdRelations .slope) 1 = X 2 * X 3 + X 4 ^ 2 := by
  constructor <;>
  simp [bZeroQuadSubstRelations, bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update]

/-- The chart substitutions `S`-coordinates `(x0,x1,w,x3,s,h₂) ↦ chart coordinates`:
`w` chart `(x0,x1,w,-wr²,wr,h₂)`, `s` chart `(x0,x1,-v²x3,x3,-vx3,h₂)`. -/
def bZeroResSubst : BZeroResSide → Fin 6 → BZeroResAmbient
  | .w => ![X 0, X 1, X 2, -(X 2 * X 3 ^ 2), X 2 * X 3, X 4]
  | .s => ![X 0, X 1, -(X 3 ^ 2 * X 2), X 2, -(X 3 * X 2), X 4]

/-- The literal chart relation: the image of the first relation of `S`. -/
def bZeroResRelation (side : BZeroResSide) : BZeroResAmbient :=
  aeval (bZeroResSubst side) (bZeroQuadSubstRelations (bZeroThirdRelations .slope) 0)

/-- The one-relation vector (for the Jacobian criterion). -/
def bZeroResRelations (side : BZeroResSide) : Fin 1 → BZeroResAmbient :=
  ![bZeroResRelation side]

abbrev bZeroResIdeal (side : BZeroResSide) : Ideal BZeroResAmbient :=
  Ideal.span (Set.range (bZeroResRelations side))

/-- **The two actual resolution chart algebras** `ℂ[y0,…,y4] ⧸ (F_side)`. -/
abbrev BZeroResChartRing (side : BZeroResSide) := BZeroResAmbient ⧸ bZeroResIdeal side

theorem bZeroResIdeal_eq (side : BZeroResSide) :
    bZeroResIdeal side = Ideal.span {bZeroResRelation side} := by
  rw [bZeroResIdeal, bZeroResRelations, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty]

/-- Coordinate `k` of a resolution chart. -/
abbrev resX {side : BZeroResSide} (k : Fin 5) : BZeroResChartRing side :=
  Ideal.Quotient.mk _ (X k)

theorem bZeroResRelation_mem (side : BZeroResSide) : bZeroResRelation side ∈ bZeroResIdeal side :=
  Ideal.subset_span ⟨0, rfl⟩

/-- **Literal relation of the `w` chart**: `B(x0,x1,h₂w,-wr²) - x0x1h₂`, coordinates
`(x0,x1,w,r,h₂) = (y0,y1,y2,y3,y4)`. -/
theorem bZeroResRelation_w :
    bZeroResRelation .w =
      (-(X 2 * X 3 ^ 2)) ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 +
        (X 4 * X 2) ^ 4 + X 0 ^ 4 * (-(X 2 * X 3 ^ 2)) ^ 4 - X 0 * X 1 * X 4 := by
  rw [bZeroResRelation, bZeroThirdSlopeSubst_relations.1]
  simp [bZeroResSubst]

/-- **Literal relation of the `s` chart**: `B(x0,x1,-h₂v²x3,x3) - x0x1h₂`, coordinates
`(x0,x1,x3,v,h₂) = (y0,y1,y2,y3,y4)`. -/
theorem bZeroResRelation_s :
    bZeroResRelation .s =
      X 2 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 +
        (X 4 * -(X 3 ^ 2 * X 2)) ^ 4 + X 0 ^ 4 * X 2 ^ 4 - X 0 * X 1 * X 4 := by
  rw [bZeroResRelation, bZeroThirdSlopeSubst_relations.1]
  simp [bZeroResSubst]

/-- The second relation `w x3 + s²` of `S` maps to zero already in the polynomial ring. -/
theorem bZeroResSubst_second (side : BZeroResSide) :
    aeval (bZeroResSubst side) (bZeroQuadSubstRelations (bZeroThirdRelations .slope) 1) = 0 := by
  rw [bZeroThirdSlopeSubst_relations.2]
  cases side <;> simp [bZeroResSubst] <;> ring

/-- **The actual chart maps** `S → R_side` (`x_k ↦ bZeroResSubst side k`). -/
def bZeroResFromSubst (side : BZeroResSide) :
    BZeroThirdSlopeSubstRing →ₐ[ℂ] BZeroResChartRing side :=
  chartQuotLift _ (fun k => Ideal.Quotient.mk _ (bZeroResSubst side k)) (by
    intro j
    have hcomp : ∀ p : BZeroIncidenceAmbient,
        aeval (fun k => Ideal.Quotient.mk (bZeroResIdeal side) (bZeroResSubst side k)) p =
          Ideal.Quotient.mk _ (aeval (bZeroResSubst side) p) := by
      intro p
      have : (aeval (fun k => Ideal.Quotient.mk (bZeroResIdeal side) (bZeroResSubst side k))) =
          (Ideal.Quotient.mkₐ ℂ (bZeroResIdeal side)).comp (aeval (bZeroResSubst side)) := by
        apply MvPolynomial.algHom_ext; intro k; simp
      rw [this]; rfl
    rw [hcomp]
    fin_cases j
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (bZeroResRelation_mem side)
    · change Ideal.Quotient.mk _ (aeval (bZeroResSubst side)
        (bZeroQuadSubstRelations (bZeroThirdRelations .slope) 1)) = 0
      rw [bZeroResSubst_second, map_zero])

theorem bZeroResFromSubst_X (side : BZeroResSide) (k : Fin 6) :
    bZeroResFromSubst side (chartX k) = Ideal.Quotient.mk _ (bZeroResSubst side k) := by
  rw [show bZeroResFromSubst side (chartX k) =
    aeval (fun k => Ideal.Quotient.mk (bZeroResIdeal side) (bZeroResSubst side k)) (X k) from rfl,
    aeval_X]

/-- **The actual chart maps from the third-slope quadratic chart** `T = A_R[s]/(s² - t) → R_side`. -/
def bZeroResFromQuad (side : BZeroResSide) :
    BZeroThirdSlopeQuadRing →ₐ[ℂ] BZeroResChartRing side :=
  (bZeroResFromSubst side).comp bZeroThirdSlopeSubstEquiv.toAlgHom

/-- The new parameter `s` (the adjoined root) on each chart: `s = w r`, resp. `s = -v x3`. -/
theorem bZeroResFromQuad_root :
    bZeroResFromQuad .w (AdjoinRoot.root _) = resX 2 * resX 3 ∧
    bZeroResFromQuad .s (AdjoinRoot.root _) = -(resX 3 * resX 2) := by
  have h : bZeroThirdSlopeSubstEquiv (AdjoinRoot.root _) = chartX 4 :=
    bZeroQuadSubstEquiv_root _
  constructor
  · exact (congrArg (bZeroResFromSubst .w) h).trans <| by
      rw [bZeroResFromSubst_X]
      simp [bZeroResSubst]
  · exact (congrArg (bZeroResFromSubst .s) h).trans <| by
      rw [bZeroResFromSubst_X]
      simp [bZeroResSubst]

/-- The coordinates of `S` on each chart. -/
theorem bZeroResFromSubst_coords :
    (fun k => bZeroResFromSubst .w (chartX k)) =
      ![resX 0, resX 1, resX 2, -(resX 2 * resX 3 ^ 2), resX 2 * resX 3, resX 4] ∧
    (fun k => bZeroResFromSubst .s (chartX k)) =
      ![resX 0, resX 1, -(resX 3 ^ 2 * resX 2), resX 2, -(resX 3 * resX 2), resX 4] := by
  constructor <;>
  · funext k
    rw [bZeroResFromSubst_X]
    fin_cases k <;> simp [bZeroResSubst]

/-! ## Smoothness of both charts -/

/-- One-variable Jacobian minors. -/
def bZeroResVars : Fin 5 → Fin 1 → Fin 5 := fun i => ![i]

theorem bZeroResVars_injective (i : Fin 5) : Function.Injective (bZeroResVars i) :=
  fun a b _ => Subsingleton.elim a b

theorem bZeroRes_minor (side : BZeroResSide) (i : Fin 5) :
    jacobianMinor (bZeroResRelations side) (bZeroResVars i) = pderiv i (bZeroResRelation side) := by
  rw [jacobianMinor, Matrix.det_fin_one]
  simp [bZeroResRelations, bZeroResVars]

theorem bZeroResW_minors :
    pderiv 0 (bZeroResRelation .w) =
      4 * X 0 ^ 3 * (X 1 ^ 4 + (X 2 * X 3 ^ 2) ^ 4) - X 1 * X 4 ∧
    pderiv 1 (bZeroResRelation .w) =
      4 * X 1 ^ 3 * (X 0 ^ 4 + 1) - X 0 * X 4 ∧
    pderiv 2 (bZeroResRelation .w) =
      X 4 * (4 * (X 4 * X 2) ^ 3) -
        X 3 ^ 2 * (2 * (-(X 2 * X 3 ^ 2)) + 4 * X 0 ^ 4 * (-(X 2 * X 3 ^ 2)) ^ 3) ∧
    pderiv 3 (bZeroResRelation .w) =
      -(2 * X 2 * X 3) * (2 * (-(X 2 * X 3 ^ 2)) + 4 * X 0 ^ 4 * (-(X 2 * X 3 ^ 2)) ^ 3) ∧
    pderiv 4 (bZeroResRelation .w) =
      X 2 * (4 * (X 4 * X 2) ^ 3) - X 0 * X 1 := by
  rw [bZeroResRelation_w]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

theorem bZeroResS_minors :
    pderiv 0 (bZeroResRelation .s) =
      4 * X 0 ^ 3 * (X 1 ^ 4 + X 2 ^ 4) - X 1 * X 4 ∧
    pderiv 1 (bZeroResRelation .s) =
      4 * X 1 ^ 3 * (X 0 ^ 4 + 1) - X 0 * X 4 ∧
    pderiv 2 (bZeroResRelation .s) =
      (2 * X 2 + 4 * X 0 ^ 4 * X 2 ^ 3) -
        X 4 * X 3 ^ 2 * (4 * (X 4 * -(X 3 ^ 2 * X 2)) ^ 3) ∧
    pderiv 3 (bZeroResRelation .s) =
      -(2 * X 4 * X 3 * X 2) * (4 * (X 4 * -(X 3 ^ 2 * X 2)) ^ 3) ∧
    pderiv 4 (bZeroResRelation .s) =
      -(X 3 ^ 2 * X 2) * (4 * (X 4 * -(X 3 ^ 2 * X 2)) ^ 3) -
        X 0 * X 1 := by
  rw [bZeroResRelation_s]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    ring

/-- **The `w` chart of the resolution is smooth over `ℂ`.** -/
theorem bZeroResChart_w_smooth : Algebra.Smooth ℂ (BZeroResChartRing .w) := by
  refine jacobianQuotient_smooth_of_cover (bZeroResRelations .w) bZeroResVars
    bZeroResVars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroResW_minors
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m3 := hall 3; have m4 := hall 4
  rw [bZeroRes_minor, e0] at m0; rw [bZeroRes_minor, e1] at m1; rw [bZeroRes_minor, e2] at m2
  rw [bZeroRes_minor, e3] at m3; rw [bZeroRes_minor, e4] at m4
  have r := hrel 0
  rw [show bZeroResRelations .w 0 = bZeroResRelation .w from rfl, bZeroResRelation_w] at r
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, aeval_X, map_ofNat, map_one]
    at m0 m1 m2 m3 m4 r
  by_cases hw : u 2 = 0
  · rw [hw] at m4 r
    exact domain_four_ne_zero (D := D) (by
      linear_combination 4 * r - u 1 * m1 - 3 * u 4 * m4)
  · -- `r * B₃ = 0`
    have hrB : u 3 * (2 * (-(u 2 * u 3 ^ 2)) + 4 * u 0 ^ 4 * (-(u 2 * u 3 ^ 2)) ^ 3) = 0 := by
      have h2 : u 2 * (u 3 * (2 * (-(u 2 * u 3 ^ 2)) + 4 * u 0 ^ 4 * (-(u 2 * u 3 ^ 2)) ^ 3)) =
          0 := mul_two_eq_zero (by linear_combination -m3)
      exact (mul_eq_zero.mp h2).resolve_left hw
    have hB2 : u 4 * (4 * (u 4 * u 2) ^ 3) = 0 := by
      linear_combination m2 + u 3 * hrB
    have hP : u 0 * u 1 * u 4 = 0 := by linear_combination -(u 4 * m4) + u 2 * hB2
    have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
      mul_four_eq_zero (by linear_combination u 1 * m1 + hP)
    have hz : u 4 * u 2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
      (mul_four_eq_zero (by linear_combination u 2 * hB2))
    have hD : 2 * (-(u 2 * u 3 ^ 2)) + 4 * u 0 ^ 4 * (-(u 2 * u 3 ^ 2)) ^ 3 = 0 := by
      rcases mul_eq_zero.mp hrB with h | h
      · rw [h]; ring
      · exact h
    have hm0 : 4 * u 0 ^ 3 * (u 1 ^ 4 + (-(u 2 * u 3 ^ 2)) ^ 4) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · have hx1 : u 1 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h
        linear_combination m0 + u 4 * hx1
      · have hx0 : u 0 ≠ 0 := by
          intro h0
          rw [h0] at h
          simp at h
        have hx4 : u 4 = 0 := by
          have : u 0 * u 4 = 0 := by linear_combination -m1 + 4 * u 1 ^ 3 * h
          exact (mul_eq_zero.mp this).resolve_left hx0
        linear_combination m0 + u 1 * hx4
    exact bZero4_final_contradiction (u 0) (u 1) (-(u 2 * u 3 ^ 2))
      (by linear_combination r - (u 4 * u 2) ^ 3 * hz + hP) hm0 hD h1

/-- **The `s` chart of the resolution is smooth over `ℂ`.** -/
theorem bZeroResChart_s_smooth : Algebra.Smooth ℂ (BZeroResChartRing .s) := by
  refine jacobianQuotient_smooth_of_cover (bZeroResRelations .s) bZeroResVars
    bZeroResVars_injective ?_
  intro D _ _ _ u hrel
  by_contra hall
  push_neg at hall
  obtain ⟨e0, e1, e2, e3, e4⟩ := bZeroResS_minors
  have m0 := hall 0; have m1 := hall 1; have m2 := hall 2; have m3 := hall 3; have m4 := hall 4
  rw [bZeroRes_minor, e0] at m0; rw [bZeroRes_minor, e1] at m1; rw [bZeroRes_minor, e2] at m2
  rw [bZeroRes_minor, e3] at m3; rw [bZeroRes_minor, e4] at m4
  have r := hrel 0
  rw [show bZeroResRelations .s 0 = bZeroResRelation .s from rfl, bZeroResRelation_s] at r
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, aeval_X, map_ofNat, map_one]
    at m0 m1 m2 m3 m4 r
  set x2 := u 4 * -(u 3 ^ 2 * u 2) with hx2def
  have hB : u 4 * u 3 * u 2 * (4 * x2 ^ 3) = 0 := mul_two_eq_zero (by linear_combination -m3)
  have hP : u 0 * u 1 * u 4 = 0 := by linear_combination -(u 4 * m4) - u 3 * hB
  have h1 : u 1 ^ 4 * (u 0 ^ 4 + 1) = 0 :=
    mul_four_eq_zero (by linear_combination u 1 * m1 + hP)
  have hz : x2 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
    (mul_four_eq_zero (by rw [hx2def]; linear_combination (-u 3) * hB))
  have hB3 : 2 * u 2 + 4 * u 0 ^ 4 * u 2 ^ 3 = 0 := by
    linear_combination m2 + u 4 * u 3 ^ 2 * 4 * x2 ^ 2 * hz
  have hm0 : 4 * u 0 ^ 3 * (u 1 ^ 4 + u 2 ^ 4) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · have hx1 : u 1 = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h
      linear_combination m0 + u 4 * hx1
    · have hx0 : u 0 ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hx4 : u 4 = 0 := by
        have : u 0 * u 4 = 0 := by linear_combination -m1 + 4 * u 1 ^ 3 * h
        exact (mul_eq_zero.mp this).resolve_left hx0
      linear_combination m0 + u 1 * hx4
  exact bZero4_final_contradiction (u 0) (u 1) (u 2)
    (by linear_combination r - x2 ^ 3 * hz + hP) hm0 hB3 h1

theorem bZeroResChart_smooth (side : BZeroResSide) : Algebra.Smooth ℂ (BZeroResChartRing side) := by
  cases side
  · exact bZeroResChart_w_smooth
  · exact bZeroResChart_s_smooth

end
end E11Paper1.Chart4

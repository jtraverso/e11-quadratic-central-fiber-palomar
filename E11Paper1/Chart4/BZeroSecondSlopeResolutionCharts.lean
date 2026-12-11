module

public import E11Paper1.Chart4.HypersurfaceChartLogSNC

@[expose] public section

/-!
# BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION, part 1: the four toric resolution charts

The ACTUAL second-slope quadratic chart is `T = BZeroChart1QuadChartRing .secondSlope`
(`= A_P[s]/(s² - t)`, `A_P = BZeroSecondChartRing .slope`).  By `bZeroQuadSubstEquiv` it is
identified with the raw quotient
`S = ℂ[x0,h₂,x2,x3,s,h] ⧸ (B(x0,h·h₂,x2,x3) - x0·h, h₂·x2·x3 + s²)`
(raw coordinate 1 is `h₂`, coordinate 4 is now `s`, coordinate 5 is `h`), where
`B = x3² + x0⁴x1⁴x2⁴ + x1⁴ + 1 + x2⁴ + x0⁴x3⁴`.

Put `a = x2`, `b = h₂`, `c = x3`; the second relation is `abc + s² = 0`.  It is resolved by the
four toric charts (each with five coordinates `(x0, ·, ·, ·, h)`, `h` last):

* `U1` `(x0,a,b,q,h)`:  `c = -a b q²`,  `s = a b q`;
* `U2` `(x0,a,p,c,h)`:  `b = -a p² c`,  `s = -a p c`;
* `U3` `(x0,v,p,r,h)`:  `a = v p`, `b = r v`, `c = -p r`, `s = v p r`;
* `U4` `(x0,b,v,c,h)`:  `a = -b v² c`,  `s = -b v c`.

(These arise from the strict transforms along `(a,s)`, then `(b,r)` on its `a`-chart, then
`(a,v)` on the conifold `a r + v c = 0`.)  Each chart is the ACTUAL hypersurface quotient of
`ℂ[y0,…,y4]` by the image of the FIRST relation of `S` under the chart substitution; the second
relation maps to `0` identically.  We construct the actual chart maps `S → U_i`, `T → U_i`,
certify the logarithmic non-degeneracy identity of each chart, and deduce smoothness over `ℂ`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The four charts of the toric resolution of the second-slope quadratic chart. -/
inductive BZeroSSChart
  | u1
  | u2
  | u3
  | u4
  deriving DecidableEq

/-- The actual second-slope quadratic chart algebra `A_P[s]/(s² - t)`. -/
abbrev BZeroSecondSlopeQuadRing := BZeroChart1QuadChartRing .secondSlope

/-- Its raw quotient presentation after `t ↦ s²` (coordinate 4 is `s`). -/
abbrev BZeroSecondSlopeSubstRing := BZeroQuadSubstRing (bZeroSecondRelations .slope)

/-- The explicit `ℂ`-algebra isomorphism `T ≃ S` (accepted R61 sources). -/
abbrev bZeroSecondSlopeSubstEquiv : BZeroSecondSlopeQuadRing ≃ₐ[ℂ] BZeroSecondSlopeSubstRing :=
  bZeroQuadSubstEquiv (bZeroSecondRelations .slope)

/-- The relations of `S`, explicitly: `B(x0,h·h₂,x2,x3) - x0·h` and `h₂·x2·x3 + s²`. -/
theorem bZeroSecondSlopeSubst_relations :
    bZeroQuadSubstRelations (bZeroSecondRelations .slope) 0 =
      X 3 ^ 2 + X 0 ^ 4 * (X 5 * X 1) ^ 4 + (X 5 * X 1) ^ 4 + 1 + X 2 ^ 4 +
        X 0 ^ 4 * X 3 ^ 4 - X 0 * X 5 ∧
    bZeroQuadSubstRelations (bZeroSecondRelations .slope) 1 = X 1 * X 2 * X 3 + X 4 ^ 2 := by
  constructor <;>
  simp [bZeroQuadSubstRelations, bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
    BZeroSaturationTask.substVar, Function.update]

/-- `B(x0, h·b, a, c) - x0·h` in the chart variables (`x0 = y0`, `h = y4`). -/
def bZeroSSBRel (a b c : HypAmbient) : HypAmbient :=
  c ^ 2 + X 0 ^ 4 * (X 4 * b) ^ 4 + (X 4 * b) ^ 4 + 1 + a ^ 4 + X 0 ^ 4 * c ^ 4 -
    X 0 * X 4

/-- The toric parametrisation `(a, b, c, s)` of each chart. -/
def bZeroSSToric : BZeroSSChart → Fin 4 → HypAmbient
  | .u1 => ![X 1, X 2, -(X 1 * X 2 * X 3 ^ 2), X 1 * X 2 * X 3]
  | .u2 => ![X 1, -(X 1 * X 2 ^ 2 * X 3), X 3, -(X 1 * X 2 * X 3)]
  | .u3 => ![X 1 * X 2, X 3 * X 1, -(X 2 * X 3), X 1 * X 2 * X 3]
  | .u4 => ![-(X 1 * X 2 ^ 2 * X 3), X 1, X 3, -(X 1 * X 2 * X 3)]

/-- The chart substitutions `S`-coordinates `(x0,h₂,x2,x3,s,h) ↦ (y0, b, a, c, s, y4)`. -/
def bZeroSSSubst (c : BZeroSSChart) : Fin 6 → HypAmbient :=
  ![X 0, bZeroSSToric c 1, bZeroSSToric c 0, bZeroSSToric c 2, bZeroSSToric c 3, X 4]

/-- **The literal chart relation**: the image of the first relation of `S`. -/
def bZeroSSRelation (c : BZeroSSChart) : HypAmbient :=
  aeval (bZeroSSSubst c) (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 0)

/-- **The four actual resolution chart algebras** `ℂ[y0,…,y4] ⧸ (F_c)`. -/
abbrev BZeroSSChartRing (c : BZeroSSChart) := HypChartRing (bZeroSSRelation c)

/-- Coordinate `k` of a chart. -/
abbrev ssX {c : BZeroSSChart} (k : Fin 5) : BZeroSSChartRing c := Ideal.Quotient.mk _ (X k)

/-- The chart relation is literally `B(x0, h·b, a, c) - x0·h` after the substitution. -/
theorem bZeroSSRelation_eq (c : BZeroSSChart) :
    bZeroSSRelation c = bZeroSSBRel (bZeroSSToric c 0) (bZeroSSToric c 1) (bZeroSSToric c 2) := by
  rw [bZeroSSRelation, bZeroSecondSlopeSubst_relations.1]
  simp [bZeroSSSubst, bZeroSSBRel]

/-- Explicit chart relations. -/
theorem bZeroSSRelation_explicit :
    bZeroSSRelation .u1 = bZeroSSBRel (X 1) (X 2) (-(X 1 * X 2 * X 3 ^ 2)) ∧
    bZeroSSRelation .u2 = bZeroSSBRel (X 1) (-(X 1 * X 2 ^ 2 * X 3)) (X 3) ∧
    bZeroSSRelation .u3 = bZeroSSBRel (X 1 * X 2) (X 3 * X 1) (-(X 2 * X 3)) ∧
    bZeroSSRelation .u4 = bZeroSSBRel (-(X 1 * X 2 ^ 2 * X 3)) (X 1) (X 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [bZeroSSRelation_eq] <;> rfl

/-- The second relation `h₂·x2·x3 + s²` maps to zero already in the polynomial ring. -/
theorem bZeroSSSubst_second (c : BZeroSSChart) :
    aeval (bZeroSSSubst c) (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 1) = 0 := by
  rw [bZeroSecondSlopeSubst_relations.2]
  cases c <;> simp [bZeroSSSubst, bZeroSSToric] <;> ring

theorem bZeroSSRelation_mem (c : BZeroSSChart) :
    bZeroSSRelation c ∈ Ideal.span {bZeroSSRelation c} := Ideal.mem_span_singleton_self _

/-- **The actual chart maps** `S → U_c` (`x_k ↦ bZeroSSSubst c k`). -/
def bZeroSSFromSubst (c : BZeroSSChart) : BZeroSecondSlopeSubstRing →ₐ[ℂ] BZeroSSChartRing c :=
  chartQuotLift _ (fun k => Ideal.Quotient.mk _ (bZeroSSSubst c k)) (by
    intro j
    have hcomp : ∀ p : BZeroIncidenceAmbient,
        aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSSRelation c}) (bZeroSSSubst c k)) p =
          Ideal.Quotient.mk _ (aeval (bZeroSSSubst c) p) := by
      intro p
      have : (aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSSRelation c})
          (bZeroSSSubst c k))) =
          (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSSRelation c})).comp
            (aeval (bZeroSSSubst c)) := by
        apply MvPolynomial.algHom_ext; intro k; simp
      rw [this]; rfl
    rw [hcomp]
    fin_cases j
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (bZeroSSRelation_mem c)
    · change Ideal.Quotient.mk _ (aeval (bZeroSSSubst c)
        (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 1)) = 0
      rw [bZeroSSSubst_second, map_zero])

theorem bZeroSSFromSubst_X (c : BZeroSSChart) (k : Fin 6) :
    bZeroSSFromSubst c (chartX k) = Ideal.Quotient.mk _ (bZeroSSSubst c k) := by
  rw [show bZeroSSFromSubst c (chartX k) =
    aeval (fun k => Ideal.Quotient.mk (Ideal.span {bZeroSSRelation c}) (bZeroSSSubst c k)) (X k)
      from rfl, aeval_X]

theorem bZeroSSFromSubst_mk (c : BZeroSSChart) (q : BZeroIncidenceAmbient) :
    bZeroSSFromSubst c (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ (aeval (bZeroSSSubst c) q) := by
  have : (bZeroSSFromSubst c).comp (Ideal.Quotient.mkₐ ℂ _) =
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSSRelation c})).comp (aeval (bZeroSSSubst c)) := by
    apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk,
      aeval_X]
    exact bZeroSSFromSubst_X c k
  exact congrArg (fun f => f q) this

/-- **The actual chart maps from the second-slope quadratic chart** `T → U_c`. -/
def bZeroSSFromQuad (c : BZeroSSChart) : BZeroSecondSlopeQuadRing →ₐ[ℂ] BZeroSSChartRing c :=
  (bZeroSSFromSubst c).comp bZeroSecondSlopeSubstEquiv.toAlgHom

/-- The new parameter `s` (the adjoined root) on each chart. -/
theorem bZeroSSFromQuad_root (c : BZeroSSChart) :
    bZeroSSFromQuad c (AdjoinRoot.root _) = Ideal.Quotient.mk _ (bZeroSSToric c 3) := by
  simp only [bZeroSSFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  erw [show bZeroSecondSlopeSubstEquiv (AdjoinRoot.root _) = chartX 4 from
    bZeroQuadSubstEquiv_root _, bZeroSSFromSubst_X]
  rfl

/-- Explicitly: `s = a b q`, `-a p c`, `v p r`, `-b v c`. -/
theorem bZeroSSFromQuad_root_explicit :
    bZeroSSFromQuad .u1 (AdjoinRoot.root _) = ssX 1 * ssX 2 * ssX 3 ∧
    bZeroSSFromQuad .u2 (AdjoinRoot.root _) = -(ssX 1 * ssX 2 * ssX 3) ∧
    bZeroSSFromQuad .u3 (AdjoinRoot.root _) = ssX 1 * ssX 2 * ssX 3 ∧
    bZeroSSFromQuad .u4 (AdjoinRoot.root _) = -(ssX 1 * ssX 2 * ssX 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [bZeroSSFromQuad_root] <;> simp [bZeroSSToric]

/-! ## Logarithmic non-degeneracy certificates and smoothness -/

theorem bZeroSS_identity_u1 :
    (8 : HypAmbient) + 8 * X 0 ^ 4 * (X 4 * X 2) ^ 4 = 8 * bZeroSSRelation .u1 +
      ((-2 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u1)) +
      ((8 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u1)) +
      ((-5 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u1)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u1)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u1)) := by
  rw [bZeroSSRelation_explicit.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity_u2 :
    (8 : HypAmbient) + 8 * X 0 ^ 4 * (X 4 * (-(X 1 * X 2 ^ 2 * X 3))) ^ 4 = 8 * bZeroSSRelation .u2 +
      ((-2 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u2)) +
      ((7 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u2)) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u2)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u2)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u2)) := by
  rw [bZeroSSRelation_explicit.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity_u3 :
    (8 : HypAmbient) + 8 * X 0 ^ 4 * (X 4 * (X 3 * X 1)) ^ 4 = 8 * bZeroSSRelation .u3 +
      ((5 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u3)) +
      ((-7 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u3)) +
      ((3 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u3)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u3)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u3)) := by
  rw [bZeroSSRelation_explicit.2.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity_u4 :
    (8 : HypAmbient) + 8 * X 0 ^ 4 * (X 4 * X 1) ^ 4 = 8 * bZeroSSRelation .u4 +
      ((8 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u4)) +
      ((-3 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u4)) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u4)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u4)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u4)) := by
  rw [bZeroSSRelation_explicit.2.2.2]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity'_u1 :
    (8 : HypAmbient) - 8 * (X 4 * X 2) ^ 4 = 8 * bZeroSSRelation .u1 +
      ((-2 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u1)) +
      ((6 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u1)) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u1)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u1)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u1)) := by
  rw [bZeroSSRelation_explicit.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_d4_u1 :
    pderiv 4 (bZeroSSRelation .u1) = 4 * (X 0 ^ 4 + 1) * (X 4 ^ 3 * X 2 ^ 4) - X 0 := by
  rw [bZeroSSRelation_explicit.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity'_u2 :
    (8 : HypAmbient) - 8 * (X 4 * (-(X 1 * X 2 ^ 2 * X 3))) ^ 4 = 8 * bZeroSSRelation .u2 +
      ((-2 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u2)) +
      ((6 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u2)) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u2)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u2)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u2)) := by
  rw [bZeroSSRelation_explicit.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_d4_u2 :
    pderiv 4 (bZeroSSRelation .u2) = 4 * (X 0 ^ 4 + 1) * (X 4 ^ 3 * (-(X 1 * X 2 ^ 2 * X 3)) ^ 4) - X 0 := by
  rw [bZeroSSRelation_explicit.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity'_u3 :
    (8 : HypAmbient) - 8 * (X 4 * (X 3 * X 1)) ^ 4 = 8 * bZeroSSRelation .u3 +
      ((4 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u3)) +
      ((-6 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u3)) +
      ((2 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u3)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u3)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u3)) := by
  rw [bZeroSSRelation_explicit.2.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_d4_u3 :
    pderiv 4 (bZeroSSRelation .u3) = 4 * (X 0 ^ 4 + 1) * (X 4 ^ 3 * (X 3 * X 1) ^ 4) - X 0 := by
  rw [bZeroSSRelation_explicit.2.2.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_identity'_u4 :
    (8 : HypAmbient) - 8 * (X 4 * X 1) ^ 4 = 8 * bZeroSSRelation .u4 +
      ((6 : ℤ) : HypAmbient) * (X 1 * pderiv 1 (bZeroSSRelation .u4)) +
      ((-2 : ℤ) : HypAmbient) * (X 2 * pderiv 2 (bZeroSSRelation .u4)) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 (bZeroSSRelation .u4)) +
      2 * (X 0 * pderiv 0 (bZeroSSRelation .u4)) - 10 * (X 4 * pderiv 4 (bZeroSSRelation .u4)) := by
  rw [bZeroSSRelation_explicit.2.2.2]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

theorem bZeroSS_d4_u4 :
    pderiv 4 (bZeroSSRelation .u4) = 4 * (X 0 ^ 4 + 1) * (X 4 ^ 3 * X 1 ^ 4) - X 0 := by
  rw [bZeroSSRelation_explicit.2.2.2]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Pi.single_apply]
  simp
  ring

/-- **Logarithmic non-degeneracy** of every chart relation. -/
theorem bZeroSS_logNondeg (c : BZeroSSChart) : HypLogNondeg (bZeroSSRelation c) := by
  cases c
  · exact hypLogNondeg_of_two_identities _ _ _ _ _ _ _ _ _ bZeroSS_identity_u1
      bZeroSS_identity'_u1 bZeroSS_d4_u1
  · exact hypLogNondeg_of_two_identities _ _ _ _ _ _ _ _ _ bZeroSS_identity_u2
      bZeroSS_identity'_u2 bZeroSS_d4_u2
  · exact hypLogNondeg_of_two_identities _ _ _ _ _ _ _ _ _ bZeroSS_identity_u3
      bZeroSS_identity'_u3 bZeroSS_d4_u3
  · exact hypLogNondeg_of_two_identities _ _ _ _ _ _ _ _ _ bZeroSS_identity_u4
      bZeroSS_identity'_u4 bZeroSS_d4_u4

/-- `F_c(0) = 1`. -/
theorem bZeroSSRelation_constantCoeff (c : BZeroSSChart) :
    constantCoeff (bZeroSSRelation c) = 1 := by
  rw [bZeroSSRelation_eq]
  cases c <;> simp [bZeroSSBRel, bZeroSSToric]

/-- **Each of the four resolution charts is smooth over `ℂ`.** -/
theorem bZeroSSChart_smooth (c : BZeroSSChart) : Algebra.Smooth ℂ (BZeroSSChartRing c) :=
  hypChart_smooth _ (bZeroSS_logNondeg c)

end
end E11Paper1.Chart4

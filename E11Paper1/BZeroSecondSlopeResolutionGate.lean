module

public import E11Paper1.BZeroSecondSlopeResolutionBlowup

@[expose] public section

/-!
# BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION: the complete bounded gate (P1–P5)

This file combines `HypersurfaceChartLogSNC`, `BZeroSecondSlopeResolutionCharts`, `…Overlaps`,
`…Gluing`, `…Fiber` and `…Blowup` into the single hypothesis-free theorem
`bZeroSecondSlopeQuadraticResolution_completeGate`, and gives typed example consumers.

SCOPE.  This resolves ONLY the actual `secondSlope` chart `BZeroChart1QuadChart .secondSlope`
(`≃ ℂ[x0,h₂,x2,x3,s,h]/(B(x0,h·h₂,x2,x3) - x0·h, h₂·x2·x3 + s²)`) of the quadratic family by the
four-chart toric resolution of `a b c + s² = 0` (`a = x2`, `b = h₂`, `c = x3`).  It is NOT the
global T1-F root (F1–F5): it does not treat the other charts of the modified family, the
normalization/global refinement, cross-sector gluing, or the whole-family SNC.

NOT CLAIMED: the identification of the glued resolved scheme with `Proj` of an iterated Rees
algebra, or any blow-up universal property.  What IS proved is that each chart ring is
isomorphic (compatibly with the maps from the second-slope chart) to the affine blow-up
algebra of the ordered route inside the corresponding localization.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The deepest locus `a = b = c = s = 0` -/

/-- On the actual second-slope chart, the deepest locus `h₂ = x2 = x3 = s = 0` is cut out
inside `B = x0·h` by `x0·h = 1`: there `B(x0, 0, 0, 0) = 1`.  In particular the deepest locus
is NOT empty and lies on the chart (it is resolved by the charts, see the surjectivity). -/
theorem bZeroSS_deepest_locus :
    (chartX 0 * chartX 5 - 1 : BZeroSecondSlopeSubstRing) ∈
      Ideal.span {chartX 1, chartX 2, chartX 3, chartX 4} := by
  have hrel := chart_relation_apply (AlgHom.id ℂ BZeroSecondSlopeSubstRing) 0
  rw [bZeroSecondSlopeSubst_relations.1] at hrel
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, AlgHom.id_apply] at hrel
  have e : (chartX 0 * chartX 5 - 1 : BZeroSecondSlopeSubstRing) =
      chartX 3 * (chartX 3 + chartX 0 ^ 4 * chartX 3 ^ 3) +
        chartX 2 * (chartX 0 ^ 4 * (chartX 5 * chartX 1) ^ 4 * chartX 2 ^ 3 + chartX 2 ^ 3) +
        chartX 1 * (chartX 5 ^ 4 * chartX 1 ^ 3) := by
    linear_combination (-1 : BZeroSecondSlopeSubstRing) * hrel
  rw [e]
  refine add_mem (add_mem ?_ ?_) ?_ <;> apply Ideal.mul_mem_right <;> apply Ideal.subset_span <;>
    simp

/-- The deepest point `x0 = h = 1`, `y1 = y2 = y3 = 0` of the conifold chart `U3`. -/
def bZeroSSTriplePointHom : BZeroSSChartRing .u3 →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (Ideal.span {bZeroSSRelation .u3}) (aeval ![1, 0, 0, 0, 1]) (by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [bZeroSSRelation_explicit.2.2.1, bZeroSSBRel])

/-- The prime of the triple point of `U3`. -/
def bZeroSSTriplePrime : Ideal (BZeroSSChartRing .u3) := RingHom.ker bZeroSSTriplePointHom

instance bZeroSSTriplePrime_isPrime : bZeroSSTriplePrime.IsPrime := RingHom.ker_isPrime _

theorem bZeroSSTriplePrime_mem (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (ssX k : BZeroSSChartRing .u3) ∈ bZeroSSTriplePrime := by
  rw [bZeroSSTriplePrime, RingHom.mem_ker]
  rcases hk with rfl | rfl | rfl <;> simp [bZeroSSTriplePointHom]

/-- The triple point of `U3` lies over the deepest locus `a = b = c = s = 0` of the actual
second-slope chart. -/
theorem bZeroSSTriplePrime_over_deepest (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    bZeroSSFromSubst .u3 (chartX k) ∈ bZeroSSTriplePrime := by
  rw [bZeroSSFromSubst_X, bZeroSSTriplePrime, RingHom.mem_ker]
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [bZeroSSTriplePointHom, bZeroSSSubst, bZeroSSToric]

/-- All three labelled components of `U3` pass through the triple point. -/
theorem bZeroSSTriplePrime_labels :
    ∀ r ∈ bZeroSSLabels .u3, bZeroSSComponentEq .u3 r ∈ bZeroSSTriplePrime := by
  intro r hr
  rw [bZeroSSComponentEq_mem _ _ hr]
  simp only [bZeroSSLabels, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact bZeroSSTriplePrime_mem 1 (Or.inl rfl)
  · exact bZeroSSTriplePrime_mem 2 (Or.inr (Or.inl rfl))
  · exact bZeroSSTriplePrime_mem 3 (Or.inr (Or.inr rfl))

/-! ## The complete gate -/

/-- **The complete bounded gate BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION (P1–P4 combined)**.
No hypotheses. -/
theorem bZeroSecondSlopeQuadraticResolution_completeGate :
    -- P1: literal chart relations, the maps, original coordinates, `t = s²`, deepest locus
    (bZeroSSRelation .u1 = bZeroSSBRel (X 1) (X 2) (-(X 1 * X 2 * X 3 ^ 2)) ∧
      bZeroSSRelation .u2 = bZeroSSBRel (X 1) (-(X 1 * X 2 ^ 2 * X 3)) (X 3) ∧
      bZeroSSRelation .u3 = bZeroSSBRel (X 1 * X 2) (X 3 * X 1) (-(X 2 * X 3)) ∧
      bZeroSSRelation .u4 = bZeroSSBRel (-(X 1 * X 2 ^ 2 * X 3)) (X 1) (X 3)) ∧
    (bZeroSSFromQuad .u1 (AdjoinRoot.root _) = ssX 1 * ssX 2 * ssX 3 ∧
      bZeroSSFromQuad .u2 (AdjoinRoot.root _) = -(ssX 1 * ssX 2 * ssX 3) ∧
      bZeroSSFromQuad .u3 (AdjoinRoot.root _) = ssX 1 * ssX 2 * ssX 3 ∧
      bZeroSSFromQuad .u4 (AdjoinRoot.root _) = -(ssX 1 * ssX 2 * ssX 3)) ∧
    (∀ c, (fun k => bZeroSSOriginalHom c (chartX k)) =
      ![ssX 0, ssX 4 * Ideal.Quotient.mk _ (bZeroSSToric c 1), Ideal.Quotient.mk _ (bZeroSSToric c 0),
        Ideal.Quotient.mk _ (bZeroSSToric c 2), Ideal.Quotient.mk _ (bZeroSSToric c 3) ^ 2,
        ssX 4]) ∧
    (∀ c, bZeroSSι c ≫ bZeroSSToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroSSFromQuad c).toRingHom)) ∧
    (∀ c, bZeroSSι c ≫ bZeroSSToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroSSOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal) ∧
    (bZeroSSOriginalParameter = bZeroSSParameter ≫ bZeroIncidenceSquareParameter) ∧
    (bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSSParameter ≫ bZeroIncidenceSquareParameter) ∧
    ((chartX 0 * chartX 5 - 1 : BZeroSecondSlopeSubstRing) ∈
      Ideal.span {chartX 1, chartX 2, chartX 3, chartX 4}) ∧
    -- P2: reciprocal overlaps, compatibility, gluing, open embeddings, all-point cover
    (∀ e : BZeroSSArm,
      bZeroSSArmOverlapEquiv e (ssLocX e.chart e.slope e.slope) * ssLocX .u3 e.slope3 e.slope3 = 1 ∧
      bZeroSSArmOverlapEquiv e (algebraMap _ _ (bZeroSSFromQuad e.chart (AdjoinRoot.root _))) =
        algebraMap _ _ (bZeroSSFromQuad .u3 (AdjoinRoot.root _))) ∧
    (∀ e : BZeroSSArm,
      (algebraMap (BZeroSSChartRing e.chart) (SSArmAway e)).comp (bZeroSSFromSubst e.chart).toRingHom =
        (bZeroSSU3ToArm e).toRingHom.comp (bZeroSSFromSubst .u3).toRingHom) ∧
    (∀ e : BZeroSSArm, IsOpenImmersion (bZeroSSInclArm e) ∧ IsOpenImmersion (bZeroSSInclU3 e)) ∧
    (IsPullback (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)
        (spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2))
        (spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)) ∧
      IsPullback bZeroSSInclU3to32 (bZeroSSInclArm .u1)
        (spanι₁ bZeroSSInclU3to32 (bZeroSSInclArm .u1))
        (spanι₂ bZeroSSInclU3to32 (bZeroSSInclArm .u1)) ∧
      IsPullback bZeroSSInclU3to321 (bZeroSSInclArm .u4)
        (spanι₁ bZeroSSInclU3to321 (bZeroSSInclArm .u4))
        (spanι₂ bZeroSSInclU3to321 (bZeroSSInclArm .u4))) ∧
    (∀ e : BZeroSSArm, bZeroSSInclU3 e ≫ bZeroSSι .u3 = bZeroSSInclArm e ≫ bZeroSSι e.chart) ∧
    (∀ c, IsOpenImmersion (bZeroSSι c)) ∧
    (∀ x : BZeroSecondSlopeResolved, ∃ c y, bZeroSSι c y = x) ∧
    -- P3: surjectivity on ALL scheme points; charts = affine blow-up algebras
    Surjective bZeroSSToQuadChart ∧
    (∀ c, Function.Injective (bZeroSSToBlowup c) ∧
      (bZeroSSToBlowup c).range = bZeroSSBlowupAlgebra c) ∧
    (∀ c (y : BZeroSecondSlopeSubstRing),
      ((bZeroSSBlowupEquiv c (bZeroSSFromSubst c y) : Localization.Away (bZeroSSDenom c)) =
        algebraMap _ _ y)) ∧
    -- P4: smoothness, literal fibre, reducedness, SNC, strata, transport
    (∀ c, Algebra.Smooth ℂ (BZeroSSChartRing c)) ∧
    Smooth bZeroSSStructureMap ∧
    (∀ c, bZeroSSι c ≫ bZeroSSParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (Ideal.Quotient.mk _ (bZeroSSToric c 3) : BZeroSSChartRing c)))) ∧
    (∀ c, IsOpenImmersion (bZeroSSZeroFiberι c)) ∧
    (∀ z : BZeroSSZeroFiber, ∃ c y, bZeroSSZeroFiberι c y = z) ∧
    (∀ c, Ideal.span {bZeroSSFiberEq c} =
        Ideal.span {∏ r ∈ bZeroSSLabels c, bZeroSSComponentEq c r} ∧
      Ideal.span {bZeroSSFiberEq c} =
        Ideal.span {(ssX 1 * ssX 2 * ssX 3 : BZeroSSChartRing c)}) ∧
    (∀ c, IsReduced (BZeroSSChartRing c ⧸ Ideal.span {bZeroSSFiberEq c})) ∧
    AlgebraicGeometry.IsReduced BZeroSSZeroFiber ∧
    (∀ c (p : Ideal (BZeroSSChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p) ∧
    (∀ c (S : Finset BZeroSSComponent), S ⊆ bZeroSSLabels c →
      Algebra.Smooth ℂ
        (BZeroSSChartRing c ⧸ (S.sup fun r => Ideal.span {bZeroSSComponentEq c r}))) ∧
    (∀ c (S : Finset BZeroSSComponent), S ⊆ bZeroSSLabels c →
      ∀ (q : Ideal (BZeroSSChartRing c)) [q.IsPrime],
        (S.sup fun r => Ideal.span {bZeroSSComponentEq c r}) ≤ q →
        @ringKrullDim _ (Ideal.Quotient.commSemiring
            ((S.sup fun r => Ideal.span {bZeroSSComponentEq c r}).map
              (algebraMap _ (Localization.AtPrime q)))) + S.card =
          ringKrullDim (Localization.AtPrime q)) ∧
    (∀ (e : BZeroSSArm) (r : BZeroSSComponent),
      (Ideal.span {algebraMap _ (SSArmAway e) (bZeroSSComponentEq e.chart r)}).map
          (bZeroSSArmOverlapEquiv e) =
        Ideal.span {algebraMap _ (SSArmAway3 e) (bZeroSSComponentEq .u3 r)}) ∧
    (∀ r ∈ bZeroSSLabels .u3, bZeroSSComponentEq .u3 r ∈ bZeroSSTriplePrime) :=
  ⟨bZeroSSRelation_explicit, bZeroSSFromQuad_root_explicit, bZeroSSOriginalHom_coords,
    bZeroSSι_toQuadChart, bZeroSSι_toGlobal, bZeroSS_t_eq_s_sq, bZeroSS_literal_square,
    bZeroSS_deepest_locus,
    bZeroSSArm_reciprocal, bZeroSSArm_compat, fun _ => ⟨inferInstance, inferInstance⟩,
    bZeroSS_overlap_isPullback, bZeroSS_glue_condition, fun _ => inferInstance,
    bZeroSS_chart_cover,
    bZeroSSToQuadChart_surjective,
    fun c => ⟨bZeroSSToBlowup_injective c, bZeroSSToBlowup_range c⟩,
    bZeroSSBlowupEquiv_compat,
    bZeroSSChart_smooth, bZeroSecondSlopeResolved_smooth, bZeroSSι_parameter,
    fun _ => inferInstance, bZeroSSZeroFiber_cover, bZeroSSFiberEq_span,
    bZeroSSFiberChart_isReduced, bZeroSSZeroFiber_isReduced,
    fun c p _ => bZeroSS_isStrictNormalCrossingsAt c p,
    bZeroSS_stratum_smooth,
    fun c S hS q _ hq => bZeroSS_stratum_dimDrop c S hS q hq,
    bZeroSSArm_componentIdeals, bZeroSSTriplePrime_labels⟩

/-! ## P5: typed example consumers -/

/-- Consumer: total smoothness of the glued resolved scheme over `Spec ℂ`. -/
example : Smooth bZeroSSStructureMap := bZeroSecondSlopeResolved_smooth

/-- Consumer: EVERY scheme point of the actual second-slope quadratic chart (including every
point of the deepest locus `a = b = c = s = 0`, where `x0·h = 1`) is hit. -/
example (y : BZeroChart1QuadChart .secondSlope) :
    ∃ x : BZeroSecondSlopeResolved, bZeroSSToQuadChart x = y :=
  bZeroSSToQuadChart_surjective_points y

/-- Consumer: every point of the resolved scheme lies in one of the four whole charts. -/
example (x : BZeroSecondSlopeResolved) : ∃ c y, bZeroSSι c y = x := bZeroSS_chart_cover x

/-- Consumer: the original parameter is `t = s²` through the fixed ORIGINAL global family. -/
example : bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
    bZeroSSParameter ≫ bZeroIncidenceSquareParameter :=
  bZeroSecondSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.1

/-- Consumer: the literal `s = 0` fibre (actual pullback of the parameter along `0`) is covered
by the four affine chart fibres and is reduced. -/
example (z : BZeroSSZeroFiber) :
    (∃ c y, bZeroSSZeroFiberι c y = z) ∧ AlgebraicGeometry.IsReduced BZeroSSZeroFiber :=
  ⟨bZeroSSZeroFiber_cover z, bZeroSSZeroFiber_isReduced⟩

/-- Consumer: at the triple point of `U3` (over the deepest locus), the three components
`E_ab, E_ac, E_bc` meet in a regular local domain stratum of codimension EXACTLY three, with
pairwise distinct local equations (multiplicity one, actual regular parameters). -/
example :
    IsRegularLocalDomainQuotient (Ideal.span ((algebraMap _ (Localization.AtPrime
        bZeroSSTriplePrime) ∘ bZeroSSComponentEq .u3) '' bZeroSSLabels .u3)) ∧
    @ringKrullDim _ (Ideal.Quotient.commSemiring (Ideal.span ((algebraMap _
        (Localization.AtPrime bZeroSSTriplePrime) ∘ bZeroSSComponentEq .u3) '' bZeroSSLabels .u3))) +
        3 = ringKrullDim (Localization.AtPrime bZeroSSTriplePrime) ∧
    Set.InjOn (algebraMap _ (Localization.AtPrime bZeroSSTriplePrime) ∘ bZeroSSComponentEq .u3)
      (bZeroSSLabels .u3) := by
  haveI := bZeroSSChart_smooth .u3
  haveI : IsNoetherianRing (BZeroSSChartRing .u3) := Algebra.FiniteType.isNoetherianRing ℂ _
  exact (bZeroSS_isStrictNormalCrossingsAt .u3 bZeroSSTriplePrime).stratum_regular
    (bZeroSSLabels .u3) subset_rfl bZeroSSTriplePrime_labels

/-- Consumer: intrinsic strict SNC at an arbitrary prime of an arbitrary chart. -/
example (c : BZeroSSChart) (p : Ideal (BZeroSSChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p :=
  bZeroSecondSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    c p

/-- Consumer: the fibre is `y1·y2·y3 = 0` on every chart. -/
example (c : BZeroSSChart) :
    Ideal.span {bZeroSSFiberEq c} = Ideal.span {(ssX 1 * ssX 2 * ssX 3 : BZeroSSChartRing c)} :=
  (bZeroSSFiberEq_span c).2

/-- Consumer: the deepest locus of the second-slope chart satisfies `x0·h = 1`. -/
example : (chartX 0 * chartX 5 - 1 : BZeroSecondSlopeSubstRing) ∈
    Ideal.span {chartX 1, chartX 2, chartX 3, chartX 4} := bZeroSS_deepest_locus

end
end E11Paper1

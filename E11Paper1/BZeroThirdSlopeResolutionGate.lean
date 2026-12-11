module

public import E11Paper1.BZeroThirdSlopeResolutionBlowup

@[expose] public section

/-!
# BZERO-THIRDSLOPE-QUADRATIC-RESOLUTION: the complete bounded gate (R1–R5)

This file combines the results of
`BZeroThirdSlopeResolutionCharts`, `…Gluing`, `…SNC`, `…Fiber` and `…Blowup` into the single
hypothesis-free theorem `bZeroThirdSlopeQuadraticResolution_completeGate`, and gives typed
example consumers.

SCOPE.  This resolves ONLY the actual `thirdSlope` chart `BZeroChart1QuadChart .thirdSlope`
(`= A_R[s]/(s² - t)`, residual equation `s² + w x3 = 0`) of the four-chart quadratic family, by
the toroidal blow-up of the ideal `(w, s)`.  It does not treat the other S/P/Q charts, the
normalization/global refinement, cross-sector gluing or the global T1-F root.

NOT CLAIMED: the identification of the glued resolved scheme with `Proj` of the Rees algebra of
`(w, s)` and the universal property of the blow-up.  What IS proved is that each chart ring is
isomorphic (compatibly with the maps from the third-slope chart) to the affine blow-up algebra
`S[s/w]`, resp. `S[w/s]`, inside the corresponding localization.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- **The complete bounded gate BZERO-THIRDSLOPE-QUADRATIC-RESOLUTION (R1–R4 combined)**.
No hypotheses. -/
theorem bZeroThirdSlopeQuadraticResolution_completeGate :
    -- R1: literal relations, new parameter, original coordinates (incl. `t = s²`), maps
    (bZeroResRelation .w =
      (-(X 2 * X 3 ^ 2)) ^ 2 + X 0 ^ 4 * X 1 ^ 4 * (X 4 * X 2) ^ 4 + X 1 ^ 4 + 1 +
        (X 4 * X 2) ^ 4 + X 0 ^ 4 * (-(X 2 * X 3 ^ 2)) ^ 4 - X 0 * X 1 * X 4) ∧
    (bZeroResRelation .s =
      X 2 ^ 2 + X 0 ^ 4 * X 1 ^ 4 * (X 4 * -(X 3 ^ 2 * X 2)) ^ 4 + X 1 ^ 4 + 1 +
        (X 4 * -(X 3 ^ 2 * X 2)) ^ 4 + X 0 ^ 4 * X 2 ^ 4 - X 0 * X 1 * X 4) ∧
    (bZeroResFromQuad .w (AdjoinRoot.root _) = resX 2 * resX 3 ∧
      bZeroResFromQuad .s (AdjoinRoot.root _) = -(resX 3 * resX 2)) ∧
    ((fun k => bZeroResOriginalHom .w (chartX k)) =
        ![resX 0, resX 1, resX 4 * resX 2, -(resX 2 * resX 3 ^ 2), (resX 2 * resX 3) ^ 2,
          resX 1 * resX 4] ∧
      (fun k => bZeroResOriginalHom .s (chartX k)) =
        ![resX 0, resX 1, resX 4 * -(resX 3 ^ 2 * resX 2), resX 2, (-(resX 3 * resX 2)) ^ 2,
          resX 1 * resX 4]) ∧
    (∀ side, bZeroResι side ≫ bZeroResToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroResFromQuad side).toRingHom)) ∧
    (∀ side, bZeroResι side ≫ bZeroResToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroResOriginalHom side)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal) ∧
    (bZeroResOriginalParameter = bZeroResParameter ≫ bZeroIncidenceSquareParameter) ∧
    (bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResParameter ≫ bZeroIncidenceSquareParameter) ∧
    -- R1: strict-transform charts = affine blow-up algebras `S[s/w]`, `S[w/s]`
    (Function.Injective bZeroResToBlowupW ∧ bZeroResToBlowupW.range = bZeroBlowupAlgebraW) ∧
    (Function.Injective bZeroResToBlowupS ∧ bZeroResToBlowupS.range = bZeroBlowupAlgebraS) ∧
    -- R2: reciprocal overlap, gluing, open embeddings, all-point cover, surjectivity
    (bZeroResOverlapEquiv (resLocX .w 3) * resLocX .s 3 = 1 ∧
      bZeroResOverlapEquiv (algebraMap _ _ (bZeroResFromQuad .w (AdjoinRoot.root _))) =
        algebraMap _ _ (bZeroResFromQuad .s (AdjoinRoot.root _))) ∧
    ((algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)).comp
        (bZeroResFromSubst .w).toRingHom =
      bZeroResStoW.toRingHom.comp (bZeroResFromSubst .s).toRingHom) ∧
    IsPullback bZeroResInclW bZeroResInclS (bZeroResι .w) (bZeroResι .s) ∧
    (∀ side, IsOpenImmersion (bZeroResι side)) ∧
    (∀ x : BZeroThirdSlopeResolved, ∃ side y, bZeroResι side y = x) ∧
    Surjective bZeroResToQuadChart ∧
    -- R3: smoothness of both chart algebras and of the glued total scheme over `ℂ`
    (∀ side, Algebra.Smooth ℂ (BZeroResChartRing side)) ∧
    Smooth bZeroResStructureMap ∧
    -- R4: the literal `s = 0` fibre
    (∀ side, bZeroResι side ≫ bZeroResParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroResFiberEq side)))) ∧
    (∀ side, IsOpenImmersion (bZeroResZeroFiberι side)) ∧
    (∀ z : BZeroResZeroFiber, ∃ side y, bZeroResZeroFiberι side y = z) ∧
    (∀ side, Ideal.span {bZeroResFiberEq side} =
        Ideal.span {∏ c ∈ bZeroResLabels side, bZeroResComponentEq side c} ∧
      Ideal.span {bZeroResFiberEq side} =
        Ideal.span {(resX 2 * resX 3 : BZeroResChartRing side)}) ∧
    (∀ side, IsReduced (BZeroResChartRing side ⧸ Ideal.span {bZeroResFiberEq side})) ∧
    AlgebraicGeometry.IsReduced BZeroResZeroFiber ∧
    (∀ side (p : Ideal (BZeroResChartRing side)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroResLabels side) (bZeroResComponentEq side) p) ∧
    (∀ side (rs : List (BZeroResChartRing side)),
      (rs = [] ∨ rs = [resX 2] ∨ rs = [resX 3] ∨ rs = [resX 2, resX 3]) →
        Algebra.Smooth ℂ (BZeroResChartRing side ⧸ Ideal.ofList rs)) ∧
    (∀ side (p : Ideal (BZeroResChartRing side)) [p.IsPrime] (T : Finset BZeroResComponent),
      T ⊆ bZeroResLabels side → (∀ r ∈ T, bZeroResComponentEq side r ∈ p) →
        @ringKrullDim _ (Ideal.Quotient.commSemiring (Ideal.span
          ((algebraMap _ (Localization.AtPrime p) ∘ bZeroResComponentEq side) '' T))) + T.card =
          ringKrullDim (Localization.AtPrime p)) ∧
    ((Ideal.span {algebraMap _ (BZeroResOverlap .w) (bZeroResComponentEq .w .exceptional)}).map
        bZeroResOverlapEquiv =
      Ideal.span {algebraMap _ (BZeroResOverlap .s) (bZeroResComponentEq .s .exceptional)} ∧
      IsUnit (algebraMap _ (BZeroResOverlap .w) (bZeroResComponentEq .w .rStrict)) ∧
      IsUnit (algebraMap _ (BZeroResOverlap .s) (bZeroResComponentEq .s .vStrict)) ∧
      bZeroResComponentEq .w .vStrict = 1 ∧ bZeroResComponentEq .s .rStrict = 1 ∧
      (Ideal.span {algebraMap _ (BZeroResOverlap .w) (bZeroResFiberEq .w)}).map
          bZeroResOverlapEquiv =
        Ideal.span {algebraMap _ (BZeroResOverlap .s) (bZeroResFiberEq .s)}) ∧
    (∀ side,
      (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∈ p ∧ resX 3 ∈ p) ∧
      (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∈ p ∧ resX 3 ∉ p) ∧
      (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∉ p ∧ resX 3 ∈ p)) :=
  ⟨bZeroResRelation_w, bZeroResRelation_s, bZeroResFromQuad_root, bZeroResOriginalHom_coords,
    bZeroResι_toQuadChart, bZeroResι_toGlobal, bZeroRes_t_eq_s_sq, bZeroRes_literal_square,
    ⟨bZeroResToBlowupW_injective, bZeroResToBlowupW_range⟩,
    ⟨bZeroResToBlowupS_injective, bZeroResToBlowupS_range⟩,
    bZeroResOverlap_reciprocal, bZeroResOverlap_compat, bZeroRes_overlap_isPullback,
    fun side => inferInstance, bZeroRes_chart_cover, bZeroResToQuadChart_surjective,
    bZeroResChart_smooth, bZeroThirdSlopeResolved_smooth,
    bZeroResι_parameter', fun side => inferInstance, bZeroResZeroFiber_cover,
    bZeroResFiberEq_span, bZeroResFiberChart_isReduced, bZeroResZeroFiber_isReduced,
    fun side p _ => bZeroRes_isStrictNormalCrossingsAt side p,
    bZeroRes_stratum_smooth,
    fun side p _ T hT hp => by
      haveI := bZeroResChart_smooth side
      haveI : IsNoetherianRing (BZeroResChartRing side) := Algebra.FiniteType.isNoetherianRing ℂ _
      exact ((bZeroRes_isStrictNormalCrossingsAt side p).stratum_regular T hT hp).2.1,
    bZeroResOverlap_componentIdeals, bZeroRes_strata_nonempty⟩

/-! ## R5: typed example consumers -/

/-- Consumer: total smoothness of the resolved chart over `Spec ℂ`. -/
example : Smooth bZeroResStructureMap :=
  bZeroThirdSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Consumer: EVERY scheme point of the actual third-slope quadratic chart is hit. -/
example (y : BZeroChart1QuadChart .thirdSlope) :
    ∃ x : BZeroThirdSlopeResolved, bZeroResToQuadChart x = y :=
  bZeroThirdSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 y

/-- Consumer: every point of the resolved scheme lies in one of the two charts. -/
example (x : BZeroThirdSlopeResolved) : ∃ side y, bZeroResι side y = x :=
  bZeroThirdSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x

/-- Consumer: the literal `s = 0` fibre (the actual pullback of the parameter) is covered by the
two chart fibres and is reduced. -/
example (z : BZeroResZeroFiber) :
    (∃ side y, bZeroResZeroFiberι side y = z) ∧ AlgebraicGeometry.IsReduced BZeroResZeroFiber :=
  ⟨bZeroResZeroFiber_cover z, bZeroResZeroFiber_isReduced⟩

/-- Consumer: prime-level strict SNC yields, at every prime through both components on the
`w` chart, a regular local domain stratum of codimension two with distinct local equations. -/
example (p : Ideal (BZeroResChartRing .w)) [p.IsPrime] (h2 : resX 2 ∈ p) (h3 : resX 3 ∈ p) :
    IsRegularLocalDomainQuotient (Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘
        bZeroResComponentEq .w) '' bZeroResLabels .w)) ∧
    @ringKrullDim _ (Ideal.Quotient.commSemiring (Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘
        bZeroResComponentEq .w) '' bZeroResLabels .w))) + 2 =
      ringKrullDim (Localization.AtPrime p) ∧
    Set.InjOn (algebraMap _ (Localization.AtPrime p) ∘ bZeroResComponentEq .w)
      (bZeroResLabels .w) := by
  haveI := bZeroResChart_smooth .w
  haveI : IsNoetherianRing (BZeroResChartRing .w) := Algebra.FiniteType.isNoetherianRing ℂ _
  have h := (bZeroRes_isStrictNormalCrossingsAt .w p).stratum_regular (bZeroResLabels .w)
    subset_rfl (by
      intro r hr
      simp only [bZeroResLabels, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h2
      · exact h3)
  exact h

/-- Consumer: the same on the `s` chart, at an arbitrary prime through the exceptional divisor. -/
example (p : Ideal (BZeroResChartRing .s)) [p.IsPrime] (h2 : resX 2 ∈ p) :
    @ringKrullDim _ (Ideal.Quotient.commSemiring (Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘
        bZeroResComponentEq .s) '' {BZeroResComponent.exceptional}))) + 1 =
      ringKrullDim (Localization.AtPrime p) := by
  have h :=
    bZeroThirdSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      .s p {BZeroResComponent.exceptional} (by decide)
      (by intro r hr; rw [Finset.mem_singleton] at hr; subst hr; exact h2)
  rw [Finset.card_singleton, Finset.coe_singleton, Nat.cast_one] at h
  exact h

/-- Consumer: `t = s²` through the fixed original global family. -/
example : bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter =
    bZeroResParameter ≫ bZeroIncidenceSquareParameter :=
  bZeroThirdSlopeQuadraticResolution_completeGate.2.2.2.2.2.2.2.1

/-- Consumer: the exceptional ideals agree on the reciprocal overlap. -/
example : (Ideal.span (Set.singleton (algebraMap _ (BZeroResOverlap .w)
      (bZeroResComponentEq .w .exceptional)))).map bZeroResOverlapEquiv =
    Ideal.span (Set.singleton (algebraMap _ (BZeroResOverlap .s)
      (bZeroResComponentEq .s .exceptional))) :=
  bZeroResOverlap_componentIdeals.1

end
end E11Paper1

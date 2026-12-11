module

public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapComponents

@[expose] public section

/-!
# BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON, part 5: explicit transitions, consumer, examples

* Explicit reciprocal coordinate formulas on the three NONCENTRAL overlaps (computed in `K` and
  pulled back by injectivity, no hand checks):
  - `U1 ∩ U2`: `p₂ · (a q) = 1`, `q · (a p₂) = 1`, `c₂ = -a b q²`;
  - `U1 ∩ U4`: `v₄ · (b q) = 1`, `a₄`-side `a = -b v₄² c`;
  - `U2 ∩ U4`: `v₄ · (p₂ c) = -1`, `b₄ = -a p₂² c`.
* The cross-chart triple `U1 ∩ U2 ∩ U4` is the torus: its image in `K` is `Λ(∅)`.
* `bZeroSecondSlopeFullOverlapComparison_completeGate`: O1–O4 bundled, NO hypotheses.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Explicit coordinate transitions on the noncentral overlaps -/

theorem ssChi_prod3 (c1 c2 c3 : BZeroSSChart) (m1 m2 m3 : Fin 3 → ℤ) :
    (ssChi c1 m1 : BZeroSSTorusRing) * ((ssChi c2 m2 : BZeroSSTorusRing) * ssChi c3 m3) =
      algebraMap ℂ BZeroSSTorusRing ((ssSign c1 m1 : ℂ) * ssSign c2 m2 * ssSign c3 m3) *
        (ssChi .u3 (m1 + m2 + m3) : BZeroSSTorusRing) := by
  rw [ssChi_sign c1, ssChi_sign c2, ssChi_sign c3, ssChi_add, ssChi_add, Units.val_mul,
    Units.val_mul, map_mul, map_mul]
  ring

/-- Reduce an identity `tau i j (y_j) * (y_i y_i') = ε` to an identity of characters in `K`. -/
theorem ssTransition_mul_eq (i j : BZeroSSChart) (k l l' : Fin 5) (ε : ℂ)
    (h : ssVals j k * (ssVals i l * ssVals i l') = algebraMap ℂ BZeroSSTorusRing ε) :
    bZeroSSFullRingTransition i j (algebraMap (BZeroSSChartRing j) (Localization.Away (ssG j i)) (ssX k)) *
        algebraMap (BZeroSSChartRing i) (Localization.Away (ssG i j)) (ssX l * ssX l' : BZeroSSChartRing i) =
      algebraMap ℂ _ ε := by
  apply ssLoc2_injective i j
  rw [map_mul, ssLoc2_transition, ssLoc2_algebraMap, ssLoc2_algebraMap, map_mul, ssPhi_X,
    ssPhi_X, ssPhi_X, h]
  change _ = ssLoc2 i j (algebraMap (BZeroSSChartRing i) _ (algebraMap ℂ _ ε))
  rw [ssLoc2_algebraMap, AlgHom.commutes]

/-- **`U1 ∩ U2`**: the `U2`-coordinate `p` is `1/(a q)` on `U1[1/(a q)]`. -/
theorem bZeroSS_U1U2_p :
    bZeroSSFullRingTransition .u1 .u2 (algebraMap (BZeroSSChartRing .u2) (Localization.Away (ssG .u2 .u1)) (ssX 2)) *
        algebraMap (BZeroSSChartRing .u1) (Localization.Away (ssG .u1 .u2)) (ssX 1 * ssX 3 : BZeroSSChartRing .u1) =
      1 := by
  have := ssTransition_mul_eq .u1 .u2 2 1 3 1 (by
    simp only [ssVals, Matrix.cons_val, ssChi_prod3]
    rw [show ssDual .u2 1 + ssDual .u1 0 + ssDual .u1 2 = 0 by decide, ssChi_zero]
    simp [ssSign, ssEps, ssDual, Fin.prod_univ_three])
  rwa [map_one] at this

/-- **`U2 ∩ U1`**: the `U1`-coordinate `q` is `1/(a p)` on `U2[1/(a p)]`. -/
theorem bZeroSS_U2U1_q :
    bZeroSSFullRingTransition .u2 .u1 (algebraMap (BZeroSSChartRing .u1) (Localization.Away (ssG .u1 .u2)) (ssX 3)) *
        algebraMap (BZeroSSChartRing .u2) (Localization.Away (ssG .u2 .u1)) (ssX 1 * ssX 2 : BZeroSSChartRing .u2) =
      1 := by
  have := ssTransition_mul_eq .u2 .u1 3 1 2 1 (by
    simp only [ssVals, Matrix.cons_val, ssChi_prod3]
    rw [show ssDual .u1 2 + ssDual .u2 0 + ssDual .u2 1 = 0 by decide, ssChi_zero]
    simp [ssSign, ssEps, ssDual, Fin.prod_univ_three])
  rwa [map_one] at this

/-- **`U1 ∩ U4`**: the `U4`-coordinate `v` is `1/(b q)` on `U1[1/(b q)]`. -/
theorem bZeroSS_U1U4_v :
    bZeroSSFullRingTransition .u1 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u1)) (ssX 2)) *
        algebraMap (BZeroSSChartRing .u1) (Localization.Away (ssG .u1 .u4)) (ssX 2 * ssX 3 : BZeroSSChartRing .u1) =
      1 := by
  have := ssTransition_mul_eq .u1 .u4 2 2 3 1 (by
    simp only [ssVals, Matrix.cons_val, ssChi_prod3]
    rw [show ssDual .u4 1 + ssDual .u1 1 + ssDual .u1 2 = 0 by decide, ssChi_zero]
    simp [ssSign, ssEps, ssDual, Fin.prod_univ_three])
  rwa [map_one] at this

/-- **`U2 ∩ U4`**: the `U4`-coordinate `v` is `-1/(p c)` on `U2[1/(p c)]`. -/
theorem bZeroSS_U2U4_v :
    bZeroSSFullRingTransition .u2 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u2)) (ssX 2)) *
        algebraMap (BZeroSSChartRing .u2) (Localization.Away (ssG .u2 .u4)) (ssX 2 * ssX 3 : BZeroSSChartRing .u2) =
      -1 := by
  have := ssTransition_mul_eq .u2 .u4 2 2 3 (-1) (by
    simp only [ssVals, Matrix.cons_val, ssChi_prod3]
    rw [show ssDual .u4 1 + ssDual .u2 1 + ssDual .u2 2 = 0 by decide, ssChi_zero]
    simp [ssSign, ssEps, ssDual, Fin.prod_univ_three])
  rwa [map_neg, map_one] at this

/-- On every overlap the ORIGINAL `S`-coordinates correspond; e.g. on `U1 ∩ U2` the `U2`
coordinate `c` is `-a b q²`. -/
theorem bZeroSS_U1U2_c :
    bZeroSSFullRingTransition .u1 .u2 (algebraMap (BZeroSSChartRing .u2) (Localization.Away (ssG .u2 .u1)) (ssX 3)) =
      algebraMap _ (Localization.Away (ssG .u1 .u2))
        (-(ssX 1 * ssX 2 * ssX 3 ^ 2) : BZeroSSChartRing .u1) := by
  have h := bZeroSSFullRingTransition_fromSubst .u1 .u2 (chartX 3)
  rw [bZeroSSFromSubst_X, bZeroSSFromSubst_X] at h
  simpa [bZeroSSSubst, bZeroSSToric] using h

/-- On `U2 ∩ U4` the `U4`-coordinate `b` is `-a p² c`. -/
theorem bZeroSS_U2U4_b :
    bZeroSSFullRingTransition .u2 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u2)) (ssX 1)) =
      algebraMap _ (Localization.Away (ssG .u2 .u4))
        (-(ssX 1 * ssX 2 ^ 2 * ssX 3) : BZeroSSChartRing .u2) := by
  have h := bZeroSSFullRingTransition_fromSubst .u2 .u4 (chartX 1)
  rw [bZeroSSFromSubst_X, bZeroSSFromSubst_X] at h
  simpa [bZeroSSSubst, bZeroSSToric] using h

/-- On `U1 ∩ U4` the `U4`-coordinate `c` is `-a b q²` (and `a = -b v² c` on the `U4` side). -/
theorem bZeroSS_U1U4_c :
    bZeroSSFullRingTransition .u1 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u1)) (ssX 3)) =
      algebraMap _ (Localization.Away (ssG .u1 .u4))
        (-(ssX 1 * ssX 2 * ssX 3 ^ 2) : BZeroSSChartRing .u1) := by
  have h := bZeroSSFullRingTransition_fromSubst .u1 .u4 (chartX 3)
  rw [bZeroSSFromSubst_X, bZeroSSFromSubst_X] at h
  simpa [bZeroSSSubst, bZeroSSToric] using h

/-! ## The cross-chart triple `U1 ∩ U2 ∩ U4` -/

theorem bZeroSS_labels_124 :
    bZeroSSLabels .u1 ∩ bZeroSSLabels .u2 ∩ bZeroSSLabels .u4 = ∅ := by decide

/-- **The triple `U1 ∩ U2 ∩ U4 = U1[1/(a q · b q)]` maps onto the torus subalgebra `Λ(∅)`.** -/
theorem bZeroSS_triple124_range :
    ((kLoc (ssPhi .u1).toRingHom (ssG .u1 .u2 * ssG .u1 .u4)
        (isUnit_mul_of_kLoc _ (ssG_unit .u1 .u2) (ssG_unit .u1 .u4))).range :
          Set BZeroSSTorusRing) =
      (ssLam ∅ : Set BZeroSSTorusRing) := by
  rw [← bZeroSS_labels_124]
  exact ssTriple_range .u1 .u2 .u4 _

/-- On the triple overlap `U1[1/(a q · b q)]` all three toric coordinates `a, b, q` are units. -/
theorem bZeroSS_triple124_units (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    IsUnit (algebraMap _ (Localization.Away (ssG .u1 .u2 * ssG .u1 .u4))
      (ssX k : BZeroSSChartRing .u1)) := by
  refine IsLocalization.Away.isUnit_of_dvd (ssG .u1 .u2 * ssG .u1 .u4) ?_
  rcases hk with rfl | rfl | rfl
  · exact ⟨ssX 3 * (ssX 2 * ssX 3), by simp only [ssG]; ring⟩
  · exact ⟨ssX 1 * ssX 3 * ssX 3, by simp only [ssG]; ring⟩
  · exact ⟨ssX 1 * (ssX 2 * ssX 3), by simp only [ssG]; ring⟩

/-! ## The complete bounded gate -/

/-- **BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON (O1–O4), unconditional.** -/
theorem bZeroSecondSlopeFullOverlapComparison_completeGate :
    -- O1: exact overlaps of ALL ordered pairs, both sides, reciprocal, compatible, `s`
    (∀ i j, ssG i j = ssH i (ssOut i j)) ∧
    (ssG .u1 .u2 = ssX 1 * ssX 3 ∧ ssG .u2 .u1 = ssX 1 * ssX 2 ∧
      ssG .u1 .u4 = ssX 2 * ssX 3 ∧ ssG .u4 .u1 = ssX 1 * ssX 2 ∧
      ssG .u2 .u4 = ssX 2 * ssX 3 ∧ ssG .u4 .u2 = ssX 2 * ssX 3) ∧
    (∀ i j, IsPullback (bZeroSSFullOverlapIncl i j)
      (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i) (bZeroSSι i) (bZeroSSι j)) ∧
    (∀ i j (x : Localization.Away (ssG i j)),
      bZeroSSFullRingTransition i j (bZeroSSFullRingTransition j i x) = x) ∧
    (∀ i j, bZeroSSFullTransition i j ≫ bZeroSSFullTransition j i = 𝟙 _) ∧
    (∀ i j (x : BZeroSecondSlopeQuadRing),
      bZeroSSFullRingTransition i j (algebraMap _ _ (bZeroSSFromQuad j x)) =
        algebraMap _ _ (bZeroSSFromQuad i x)) ∧
    (∀ i j, bZeroSSFullRingTransition i j
        (algebraMap _ _ (Ideal.Quotient.mk _ (bZeroSSToric j 3) : BZeroSSChartRing j)) =
      algebraMap _ _ (Ideal.Quotient.mk _ (bZeroSSToric i 3) : BZeroSSChartRing i)) ∧
    (∀ i j, ((kLoc (ssPhi i).toRingHom (ssG i j) (ssG_unit i j)).range : Set BZeroSSTorusRing) =
      (ssLam (bZeroSSLabels i ∩ bZeroSSLabels j) : Set BZeroSSTorusRing)) ∧
    -- O2: injective embeddings, triple localizations, triple cocycle
    (∀ c, Function.Injective (ssPhi c)) ∧
    (∀ c, (ssPhi c).toRingHom.comp (bZeroSSFromSubst c).toRingHom =
      (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing).comp (bZeroSSFromSubst .u3).toRingHom) ∧
    (∀ i j k, Nonempty (pullback (bZeroSSFullOverlapIncl i j) (bZeroSSFullOverlapIncl i k) ≅
      Spec (CommRingCat.of (Localization.Away (ssG i j * ssG i k))))) ∧
    (∀ i j k, bZeroSSGlueInput.t' i j k ≫ bZeroSSGlueInput.t' j k i ≫
      bZeroSSGlueInput.t' k i j = 𝟙 _) ∧
    (∀ i j k (hu : IsUnit ((ssPhi i).toRingHom (ssG i j * ssG i k))),
      ((kLoc (ssPhi i).toRingHom (ssG i j * ssG i k) hu).range : Set BZeroSSTorusRing) =
        (ssLam (bZeroSSLabels i ∩ bZeroSSLabels j ∩ bZeroSSLabels k) : Set BZeroSSTorusRing)) ∧
    -- O3: full glue datum, open immersions, cover, comparison iso with the EXISTING scheme
    (∀ c, IsOpenImmersion (bZeroSSFullι c)) ∧
    (∀ x : BZeroSSFullGlued, ∃ c y, bZeroSSFullι c y = x) ∧
    (∀ i j, IsPullback (bZeroSSFullOverlapIncl i j)
      (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i) (bZeroSSFullι i) (bZeroSSFullι j)) ∧
    (∀ c, bZeroSSFullι c ≫ bZeroSSFullIso.hom = bZeroSSι c) ∧
    (∀ c, bZeroSSι c ≫ bZeroSSFullIso.inv = bZeroSSFullι c) ∧
    (bZeroSSFullIso.hom ≫ bZeroSSToSubst = bZeroSSFullToSubst) ∧
    (bZeroSSFullIso.hom ≫ bZeroSSToQuadChart = bZeroSSFullToQuadChart) ∧
    (∀ c, bZeroSSFullι c ≫ bZeroSSFullIso.hom ≫ bZeroSSParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (Ideal.Quotient.mk _ (bZeroSSToric c 3) : BZeroSSChartRing c)))) ∧
    (bZeroSSFullIso.hom ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSSFullIso.hom ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter) ∧
    (∀ c, bZeroSSFullι c ≫ bZeroSSFullIso.hom ≫ bZeroSSToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroSSOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal) ∧
    Nonempty (pullback (bZeroSSFullIso.hom ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ≅
      BZeroSSZeroFiber) ∧
    -- O4: component ideals on EVERY overlap; fibre, smoothness, surjectivity, SNC, same model
    (∀ i j r, (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing j)
        (Localization.Away (ssG j i)) (bZeroSSComponentEq j r)))).map
        (bZeroSSFullRingTransition i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing i)
        (Localization.Away (ssG i j)) (bZeroSSComponentEq i r)))) ∧
    (∀ i j r, r ∈ bZeroSSLabels i → r ∉ bZeroSSLabels j →
      IsUnit (algebraMap _ (Localization.Away (ssG i j)) (bZeroSSComponentEq i r))) ∧
    (∀ i j, (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing j)
        (Localization.Away (ssG j i)) (bZeroSSFiberEq j)))).map
        (bZeroSSFullRingTransition i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing i)
        (Localization.Away (ssG i j)) (bZeroSSFiberEq i)))) ∧
    Smooth bZeroSSStructureMap ∧
    Surjective bZeroSSToQuadChart ∧
    (∀ z : BZeroSSZeroFiber, ∃ c y, bZeroSSZeroFiberι c y = z) ∧
    AlgebraicGeometry.IsReduced BZeroSSZeroFiber ∧
    (∀ c (p : Ideal (BZeroSSChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p) :=
  ⟨ssG_eq, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, bZeroSSResolved_overlap_isPullback,
    bZeroSSFullRingTransition_reciprocal, bZeroSSFullTransition_reciprocal,
    bZeroSSFullRingTransition_fromQuad, bZeroSSFullRingTransition_s, ssPair_range,
    ssPhi_injective, ssPhi_comp_fromSubst, fun i j k => ⟨bZeroSSFullTriplePullbackIso i j k⟩,
    bZeroSSFull_cocycle, ssTriple_range,
    bZeroSSFullι_isOpenImmersion, bZeroSSFull_chart_cover, bZeroSSFull_overlap_isPullback,
    bZeroSSFullIso_ι, bZeroSSFullIso_inv_ι, bZeroSSFullIso_toSubst, bZeroSSFullIso_toQuadChart,
    bZeroSSFullIso_parameter, bZeroSSFull_literal_square, bZeroSSFullIso_toGlobal,
    ⟨bZeroSSFullZeroFiberIso⟩,
    bZeroSSFull_componentIdeals, bZeroSSFull_absent_unit, bZeroSSFull_fiberIdeals,
    bZeroSecondSlopeResolved_smooth, bZeroSSToQuadChart_surjective, bZeroSSZeroFiber_cover,
    bZeroSSZeroFiber_isReduced, fun c p _ => bZeroSS_isStrictNormalCrossingsAt c p⟩

/-! ## Typed consumer examples -/

/-- Noncentral pair `U1/U2`: in the EXISTING scheme the charts meet exactly in `U1[1/(a q)]`. -/
example : IsPullback (bZeroSSFullOverlapIncl .u1 .u2)
    (bZeroSSFullTransition .u1 .u2 ≫ bZeroSSFullOverlapIncl .u2 .u1)
    (bZeroSSι .u1) (bZeroSSι .u2) ∧ ssG .u1 .u2 = ssX 1 * ssX 3 ∧ ssG .u2 .u1 = ssX 1 * ssX 2 :=
  ⟨bZeroSecondSlopeFullOverlapComparison_completeGate.2.2.1 .u1 .u2, rfl, rfl⟩

/-- Noncentral pair `U1/U4`: intersection `U1[1/(b q)] ≅ U4[1/(b v)]`, `v · (b q) = 1`. -/
example : IsPullback (bZeroSSFullOverlapIncl .u1 .u4)
    (bZeroSSFullTransition .u1 .u4 ≫ bZeroSSFullOverlapIncl .u4 .u1)
    (bZeroSSι .u1) (bZeroSSι .u4) ∧
    bZeroSSFullRingTransition .u1 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u1)) (ssX 2)) *
        algebraMap (BZeroSSChartRing .u1) (Localization.Away (ssG .u1 .u4)) (ssX 2 * ssX 3 : BZeroSSChartRing .u1) =
      1 :=
  ⟨bZeroSSResolved_overlap_isPullback .u1 .u4, bZeroSS_U1U4_v⟩

/-- Noncentral pair `U2/U4`: intersection `U2[1/(p c)] ≅ U4[1/(v c)]`, `v · (p c) = -1`, and the
labelled component `Ebc` (`c = 0`) is carried to itself while `Db`, `Da` become units. -/
example : IsPullback (bZeroSSFullOverlapIncl .u2 .u4)
    (bZeroSSFullTransition .u2 .u4 ≫ bZeroSSFullOverlapIncl .u4 .u2)
    (bZeroSSι .u2) (bZeroSSι .u4) ∧
    bZeroSSFullRingTransition .u2 .u4 (algebraMap (BZeroSSChartRing .u4) (Localization.Away (ssG .u4 .u2)) (ssX 2)) *
        algebraMap (BZeroSSChartRing .u2) (Localization.Away (ssG .u2 .u4)) (ssX 2 * ssX 3 : BZeroSSChartRing .u2) =
      -1 ∧
    (Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u4)
        (Localization.Away (ssG .u4 .u2)) (bZeroSSComponentEq .u4 .Eab)))).map
        (bZeroSSFullRingTransition .u2 .u4) =
      Ideal.span (Set.singleton (algebraMap (BZeroSSChartRing .u2)
        (Localization.Away (ssG .u2 .u4)) (bZeroSSComponentEq .u2 .Eab))) ∧
    IsUnit (algebraMap _ (Localization.Away (ssG .u2 .u4)) (bZeroSSComponentEq .u2 .Db)) :=
  ⟨bZeroSSResolved_overlap_isPullback .u2 .u4, bZeroSS_U2U4_v,
    bZeroSSFull_componentIdeals .u2 .u4 .Eab,
    bZeroSSFull_absent_unit .u2 .u4 .Db (by decide) (by decide)⟩

/-- Cross-chart triple `U1 ∩ U2 ∩ U4`: actual triple localization, torus image, cocycle. -/
example : Nonempty (pullback (bZeroSSFullOverlapIncl .u1 .u2) (bZeroSSFullOverlapIncl .u1 .u4) ≅
      Spec (CommRingCat.of (Localization.Away (ssG .u1 .u2 * ssG .u1 .u4)))) ∧
    ((kLoc (ssPhi .u1).toRingHom (ssG .u1 .u2 * ssG .u1 .u4)
        (isUnit_mul_of_kLoc _ (ssG_unit .u1 .u2) (ssG_unit .u1 .u4))).range :
          Set BZeroSSTorusRing) =
      (ssLam ∅ : Set BZeroSSTorusRing) ∧
    bZeroSSGlueInput.t' .u1 .u2 .u4 ≫ bZeroSSGlueInput.t' .u2 .u4 .u1 ≫
      bZeroSSGlueInput.t' .u4 .u1 .u2 = 𝟙 _ :=
  ⟨⟨bZeroSSFullTriplePullbackIso _ _ _⟩, bZeroSS_triple124_range, bZeroSSFull_cocycle _ _ _⟩

/-- The comparison is with the SAME existing model: same chart embeddings, same map to the
second-slope quadratic chart, same literal `t = s²` through the original global family. -/
example : (∀ c, bZeroSSFullι c ≫ bZeroSSFullIso.hom = bZeroSSι c) ∧
    bZeroSSFullIso.hom ≫ bZeroSSToQuadChart = bZeroSSFullToQuadChart ∧
    bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSSParameter ≫ bZeroIncidenceSquareParameter :=
  ⟨bZeroSSFullIso_ι, bZeroSSFullIso_toQuadChart, bZeroSS_literal_square⟩

/-- The full gluing is smooth over `ℂ` and surjects onto ALL points of the second-slope chart
(transported along the comparison iso). -/
example : Smooth (bZeroSSFullIso.hom ≫ bZeroSSStructureMap) ∧
    ∀ y : BZeroChart1QuadChart .secondSlope, ∃ x : BZeroSSFullGlued, bZeroSSFullToQuadChart x = y := by
  refine ⟨?_, fun y => ?_⟩
  · haveI := bZeroSecondSlopeResolved_smooth
    infer_instance
  · obtain ⟨x, hx⟩ := bZeroSSToQuadChart_surjective_points y
    refine ⟨bZeroSSFullIso.inv x, ?_⟩
    have hinv : bZeroSSFullIso.hom (bZeroSSFullIso.inv x) = x := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [← bZeroSSFullIso_toQuadChart, Scheme.Hom.comp_apply, hinv, hx]

end
end E11Paper1.Chart4

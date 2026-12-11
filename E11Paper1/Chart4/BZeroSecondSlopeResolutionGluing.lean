module

public import E11Paper1.Chart4.BZeroSecondSlopeResolutionOverlaps

@[expose] public section

/-!
# BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION, part 3: one glued scheme, maps, all-point surjectivity

* ONE glued resolved scheme `BZeroSecondSlopeResolved`, built by three genuine two-piece
  `Scheme.GlueData` gluings along the actual reciprocal overlaps (star-shaped around `U3`):
  1. `U3 ∪ U2` along `U2[1/p] ≃ U3[1/p]` (small resolution of the conifold),
  2. `(U3 ∪ U2) ∪ U1` along `U1[1/q] ≃ U3[1/v] ⊆ U3`,
  3. `(U3 ∪ U2 ∪ U1) ∪ U4` along `U4[1/v] ≃ U3[1/r] ⊆ U3`;
  its four open embeddings are the four whole unlocalized charts, and they cover every point;
* the morphism to the SAME actual chart `BZeroChart1QuadChart .secondSlope`, hence to
  `BZeroChart1QuadraticFamily` and to the fixed `OriginalPencilGlobalFamily`;
* the new parameter `s`, the full original `t = s²`, the original coordinates on every chart;
* surjectivity onto ALL scheme points of the second-slope chart (including the whole locus
  `a = b = c = s = 0`), proved by lifting every prime.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The chart and overlap schemes -/

abbrev BZeroSSChartScheme (c : BZeroSSChart) : Scheme :=
  Spec (CommRingCat.of (BZeroSSChartRing c))

/-- The overlap `U_arm ∩ U3`, as an open of the arm chart. -/
abbrev BZeroSSArmOverlapScheme (e : BZeroSSArm) : Scheme := Spec (CommRingCat.of (SSArmAway e))

def bZeroSSInclArm (e : BZeroSSArm) : BZeroSSArmOverlapScheme e ⟶ BZeroSSChartScheme e.chart :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance bZeroSSInclArm_isOpenImmersion (e : BZeroSSArm) : IsOpenImmersion (bZeroSSInclArm e) := by
  unfold bZeroSSInclArm; infer_instance

def bZeroSSInclU3 (e : BZeroSSArm) : BZeroSSArmOverlapScheme e ⟶ BZeroSSChartScheme .u3 :=
  Spec.map (CommRingCat.ofHom (bZeroSSArmOverlapEquiv e).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ (SSArmAway3 e)))

instance bZeroSSInclU3_isOpenImmersion (e : BZeroSSArm) : IsOpenImmersion (bZeroSSInclU3 e) := by
  unfold bZeroSSInclU3
  haveI := isIso_spec_ringEquiv (bZeroSSArmOverlapEquiv e).symm
  infer_instance

theorem bZeroSSInclU3_eq (e : BZeroSSArm) :
    bZeroSSInclU3 e = Spec.map (CommRingCat.ofHom (bZeroSSU3ToArm e).toRingHom) := by
  rw [bZeroSSInclU3, spec_map_comp_ofHom]
  congr 2
  refine RingHom.ext fun x => ?_
  exact bZeroSSArmOverlapEquiv_symm_algebraMap e x

/-- Scheme-level compatibility of the two chart maps to `Spec S` on each overlap. -/
theorem bZeroSSArm_spec_compat (e : BZeroSSArm) :
    bZeroSSInclU3 e ≫ Spec.map (CommRingCat.ofHom (bZeroSSFromSubst .u3).toRingHom) =
      bZeroSSInclArm e ≫ Spec.map (CommRingCat.ofHom (bZeroSSFromSubst e.chart).toRingHom) := by
  rw [bZeroSSInclU3_eq, bZeroSSInclArm, spec_map_comp_ofHom, spec_map_comp_ofHom,
    bZeroSSArm_compat]

/-! ## The three gluing steps -/

/-- Step 1: `U3 ∪ U2` (the small resolution of the conifold `a r + v c = 0`). -/
abbrev BZeroSSGlued32 : Scheme := spanGlued (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)

def bZeroSSInclU3to32 : BZeroSSArmOverlapScheme .u1 ⟶ BZeroSSGlued32 :=
  bZeroSSInclU3 .u1 ≫ spanι₁ _ _

instance : IsOpenImmersion bZeroSSInclU3to32 := by unfold bZeroSSInclU3to32; infer_instance

/-- Step 2: `(U3 ∪ U2) ∪ U1`. -/
abbrev BZeroSSGlued321 : Scheme := spanGlued bZeroSSInclU3to32 (bZeroSSInclArm .u1)

def bZeroSSInclU3to321 : BZeroSSArmOverlapScheme .u4 ⟶ BZeroSSGlued321 :=
  bZeroSSInclU3 .u4 ≫ spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫ spanι₁ _ _

instance : IsOpenImmersion bZeroSSInclU3to321 := by unfold bZeroSSInclU3to321; infer_instance

/-- **The resolved second-slope chart**: ONE scheme glued from the four whole toric charts
along the actual reciprocal overlaps. -/
abbrev BZeroSecondSlopeResolved : Scheme := spanGlued bZeroSSInclU3to321 (bZeroSSInclArm .u4)

/-- The four open embeddings of the whole unlocalized charts. -/
def bZeroSSι : (c : BZeroSSChart) → (BZeroSSChartScheme c ⟶ BZeroSecondSlopeResolved)
  | .u3 => spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫
      spanι₁ bZeroSSInclU3to32 (bZeroSSInclArm .u1) ≫ spanι₁ _ _
  | .u2 => spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫
      spanι₁ bZeroSSInclU3to32 (bZeroSSInclArm .u1) ≫ spanι₁ _ _
  | .u1 => spanι₂ bZeroSSInclU3to32 (bZeroSSInclArm .u1) ≫ spanι₁ _ _
  | .u4 => spanι₂ _ _

instance bZeroSSι_isOpenImmersion (c : BZeroSSChart) : IsOpenImmersion (bZeroSSι c) := by
  cases c <;> (unfold bZeroSSι; infer_instance)

/-- **All-point cover** of the resolved scheme by its four whole charts. -/
theorem bZeroSS_chart_cover (x : BZeroSecondSlopeResolved) : ∃ c y, bZeroSSι c y = x := by
  rcases span_jointly_surjective _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
  · rcases span_jointly_surjective _ _ y with ⟨z, hz⟩ | ⟨z, hz⟩
    · rcases span_jointly_surjective _ _ z with ⟨w, hw⟩ | ⟨w, hw⟩
      · refine ⟨.u3, w, ?_⟩
        rw [← hy, ← hz, ← hw]; rfl
      · refine ⟨.u2, w, ?_⟩
        rw [← hy, ← hz, ← hw]; rfl
    · refine ⟨.u1, z, ?_⟩
      rw [← hy, ← hz]; rfl
  · exact ⟨.u4, y, hy⟩

/-- The glue conditions and the overlaps as actual intersections (pullback squares) at each
gluing step. -/
theorem bZeroSS_overlap_isPullback :
    IsPullback (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)
      (spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2))
      (spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)) ∧
    IsPullback bZeroSSInclU3to32 (bZeroSSInclArm .u1)
      (spanι₁ bZeroSSInclU3to32 (bZeroSSInclArm .u1))
      (spanι₂ bZeroSSInclU3to32 (bZeroSSInclArm .u1)) ∧
    IsPullback bZeroSSInclU3to321 (bZeroSSInclArm .u4)
      (spanι₁ bZeroSSInclU3to321 (bZeroSSInclArm .u4))
      (spanι₂ bZeroSSInclU3to321 (bZeroSSInclArm .u4)) :=
  ⟨span_isPullback _ _, span_isPullback _ _, span_isPullback _ _⟩

/-- The glue condition in the final scheme for each arm: the two chart embeddings agree on the
overlap. -/
theorem bZeroSS_glue_condition (e : BZeroSSArm) :
    bZeroSSInclU3 e ≫ bZeroSSι .u3 = bZeroSSInclArm e ≫ bZeroSSι e.chart := by
  cases e
  · change bZeroSSInclU3 .u1 ≫ _ = bZeroSSInclArm .u1 ≫ spanι₂ bZeroSSInclU3to32 _ ≫ spanι₁ _ _
    rw [← Category.assoc, ← span_glue_condition]
    simp only [bZeroSSι, bZeroSSInclU3to32, Category.assoc] <;> rfl
  · change bZeroSSInclU3 .u2 ≫ _ = bZeroSSInclArm .u2 ≫ spanι₂ (bZeroSSInclU3 .u2) _ ≫ _
    rw [← Category.assoc (bZeroSSInclArm .u2), ← span_glue_condition]
    simp only [bZeroSSι, Category.assoc]
  · change bZeroSSInclU3 .u4 ≫ _ = bZeroSSInclArm .u4 ≫ spanι₂ bZeroSSInclU3to321 _
    rw [← span_glue_condition]
    simp only [bZeroSSι, bZeroSSInclU3to321, Category.assoc] <;> rfl

/-! ## The morphism to `Spec S` and to the actual second-slope quadratic chart -/

def bZeroSSGlued32ToSubst : BZeroSSGlued32 ⟶ Spec (CommRingCat.of BZeroSecondSlopeSubstRing) :=
  spanDesc _ _ (Spec.map (CommRingCat.ofHom (bZeroSSFromSubst .u3).toRingHom))
    (Spec.map (CommRingCat.ofHom (bZeroSSFromSubst .u2).toRingHom)) (bZeroSSArm_spec_compat .u2)

def bZeroSSGlued321ToSubst : BZeroSSGlued321 ⟶ Spec (CommRingCat.of BZeroSecondSlopeSubstRing) :=
  spanDesc _ _ bZeroSSGlued32ToSubst
    (Spec.map (CommRingCat.ofHom (bZeroSSFromSubst .u1).toRingHom)) (by
      rw [bZeroSSInclU3to32, Category.assoc, bZeroSSGlued32ToSubst, spanι₁_desc]
      exact bZeroSSArm_spec_compat .u1)

/-- The morphism of the resolved scheme to `Spec S`. -/
def bZeroSSToSubst : BZeroSecondSlopeResolved ⟶ Spec (CommRingCat.of BZeroSecondSlopeSubstRing) :=
  spanDesc _ _ bZeroSSGlued321ToSubst
    (Spec.map (CommRingCat.ofHom (bZeroSSFromSubst .u4).toRingHom)) (by
      rw [bZeroSSInclU3to321, Category.assoc, Category.assoc, bZeroSSGlued321ToSubst, spanι₁_desc,
        bZeroSSGlued32ToSubst, spanι₁_desc]
      exact bZeroSSArm_spec_compat .u4)

theorem bZeroSSι_toSubst (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSToSubst = Spec.map (CommRingCat.ofHom (bZeroSSFromSubst c).toRingHom) := by
  cases c <;>
  simp only [bZeroSSι, bZeroSSToSubst, bZeroSSGlued321ToSubst, bZeroSSGlued32ToSubst,
    Category.assoc, spanι₁_desc, spanι₂_desc, spanι₁_desc_assoc, spanι₂_desc_assoc]

/-- **The resolution morphism to the SAME actual second-slope quadratic chart**
`BZeroChart1QuadChart .secondSlope = Spec (A_P[s]/(s² - t))`. -/
def bZeroSSToQuadChart : BZeroSecondSlopeResolved ⟶ BZeroChart1QuadChart .secondSlope :=
  bZeroSSToSubst ≫
    Spec.map (CommRingCat.ofHom bZeroSecondSlopeSubstEquiv.toRingEquiv.toRingHom)

theorem bZeroSSι_toQuadChart (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroSSFromQuad c).toRingHom) := by
  rw [bZeroSSToQuadChart, ← Category.assoc, bZeroSSι_toSubst, spec_map_comp_ofHom]
  rfl

/-- The morphism to the actual quadratic family `BZeroChart1QuadraticFamily`. -/
def bZeroSSToQuadFamily : BZeroSecondSlopeResolved ⟶ BZeroChart1QuadraticFamily :=
  bZeroSSToQuadChart ≫ bZeroChart1QuadChartι .secondSlope

/-- The morphism to the fixed ORIGINAL global family. -/
def bZeroSSToGlobal : BZeroSecondSlopeResolved ⟶ OriginalPencilGlobalFamily :=
  bZeroSSToQuadFamily ≫ bZeroChart1QuadToGlobal

/-- The morphism to the R54 patch. -/
def bZeroSSToIncidence : BZeroSecondSlopeResolved ⟶ BZeroIncidenceGluedFamily :=
  bZeroSSToQuadFamily ≫ bZeroChart1QuadToIncidence

/-- The new parameter `s`. -/
def bZeroSSParameter : BZeroSecondSlopeResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroSSToQuadFamily ≫ bZeroChart1QuadParameter

/-- The full ORIGINAL parameter `t`. -/
def bZeroSSOriginalParameter : BZeroSecondSlopeResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroSSToQuadFamily ≫ bZeroChart1QuadOriginalParameter

/-- **`t = s²`** on the resolved scheme. -/
theorem bZeroSS_t_eq_s_sq :
    bZeroSSOriginalParameter = bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSSOriginalParameter, bZeroSSParameter, bZeroChart1Quad_t_eq_s_sq, Category.assoc]

/-- **`t = s²`** through the fixed ORIGINAL global family. -/
theorem bZeroSS_literal_square :
    bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSSToGlobal, Category.assoc, bZeroChart1Quad_literal_square, bZeroSSParameter,
    Category.assoc]

theorem bZeroSSOriginalParameter_eq_global :
    bZeroSSOriginalParameter = bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter := by
  rw [bZeroSS_t_eq_s_sq, bZeroSS_literal_square]

/-- The new parameter on each chart: `s = a b q`, `-a p c`, `v p r`, `-b v c`. -/
theorem bZeroSSι_parameter (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (Ideal.Quotient.mk _ (bZeroSSToric c 3) : BZeroSSChartRing c))) := by
  rw [bZeroSSParameter, bZeroSSToQuadFamily, ← Category.assoc, ← Category.assoc,
    bZeroSSι_toQuadChart, Category.assoc, bZeroChart1QuadChartι_parameter, spec_map_comp_ofHom,
    principalParameterHom_comp_algHom, bZeroSSFromQuad_root]

/-! ## The original coordinates on every chart -/

/-- The composite actual ring map from the R54 x0-chart to each resolution chart. -/
def bZeroSSOriginalHom (c : BZeroSSChart) :
    BZeroIncidenceChartRing .x0 →+* BZeroSSChartRing c :=
  ((bZeroSSFromQuad c).toRingHom.comp (AdjoinRoot.of _)).comp bZeroHomP.toRingHom

theorem bZeroSSOriginalHom_mk (c : BZeroSSChart) (p : BZeroIncidenceAmbient) :
    bZeroSSOriginalHom c (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (aeval (bZeroSSSubst c) (BZeroSaturationTask.substVar 4 (X 4 ^ 2)
        (bZeroSecondSubst .slope p))) := by
  erw [bZeroSSOriginalHom, RingHom.comp_apply, RingHom.comp_apply]
  change bZeroSSFromQuad c (AdjoinRoot.of _ (bZeroHomP (Ideal.Quotient.mk _ p))) = _
  rw [bZeroHomP_mk]
  change bZeroSSFromSubst c (bZeroQuadSubstEquiv (bZeroSecondRelations .slope)
    (AdjoinRoot.of _ (Ideal.Quotient.mk _ _))) = _
  rw [bZeroQuadSubstEquiv_of, bZeroSSFromSubst_mk]

/-- **Original coordinates** `(x0,x1,x2,x3,t,h)` of the R54 x0-chart on each chart:
`(x0, h·b, a, c, s², h)` with the toric `(a,b,c,s)` of the chart. -/
theorem bZeroSSOriginalHom_coords (c : BZeroSSChart) :
    (fun k => bZeroSSOriginalHom c (chartX k)) =
      ![ssX 0, ssX 4 * Ideal.Quotient.mk _ (bZeroSSToric c 1), Ideal.Quotient.mk _ (bZeroSSToric c 0),
        Ideal.Quotient.mk _ (bZeroSSToric c 2), Ideal.Quotient.mk _ (bZeroSSToric c 3) ^ 2,
        ssX 4] := by
  funext k
  rw [show (chartX k : BZeroIncidenceChartRing .x0) = Ideal.Quotient.mk _ (X k) from rfl,
    bZeroSSOriginalHom_mk, congrFun bZeroSubstP_X k]
  fin_cases k <;> simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst]

/-- On each chart, the morphism to the R54 patch is `Spec` of the composite original ring map. -/
theorem bZeroSSι_toIncidence (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSToIncidence =
      Spec.map (CommRingCat.ofHom (bZeroSSOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .x0 := by
  calc bZeroSSι c ≫ bZeroSSToIncidence
      = (bZeroSSι c ≫ bZeroSSToQuadChart) ≫
          (bZeroChart1QuadChartι .secondSlope ≫ bZeroChart1QuadToModified) ≫
            bZeroChart1ToIncidence := by
        simp only [bZeroSSToIncidence, bZeroSSToQuadFamily, bZeroChart1QuadToIncidence,
          Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (bZeroSSFromQuad c).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫
            (bZeroChart1ι .secondSlope ≫ bZeroChart1ToIncidence) := by
        rw [bZeroSSι_toQuadChart, bZeroChart1QuadChartι_toModified, Category.assoc,
          show bZeroChart1RawChartι .secondSlope = bZeroChart1ι .secondSlope from rfl]
    _ = _ := by
        erw [bZeroChart1ι_secondSlope_toIncidence, ← Category.assoc, ← Category.assoc,
          spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroSSOriginalHom]

/-- On each chart, the morphism to the original global family. -/
theorem bZeroSSι_toGlobal (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroSSOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal := by
  calc bZeroSSι c ≫ bZeroSSToGlobal
      = (bZeroSSι c ≫ bZeroSSToIncidence) ≫ bZeroIncidenceGluedToGlobal := by
        simp only [bZeroSSToGlobal, bZeroSSToIncidence, bZeroChart1QuadToGlobal_eq,
          Category.assoc]
    _ = _ := by erw [bZeroSSι_toIncidence, Category.assoc]

/-! ## Surjectivity on ALL scheme points -/

/-- Field-valued point lift: every `K`-point of `S` (any field `K` over `ℂ`) is the image of a
`K`-point of one of the four charts: `U3` if `s ≠ 0`; `U4` if `s = 0 = a`; `U1` if `s = 0 = c`,
`a ≠ 0`; `U2` if `s = 0 = b`, `a, c ≠ 0`. -/
theorem bZeroSS_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (a : Fin 6 → K)
    (h1 : aeval a (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 1) = 0) :
    ∃ c d, ∀ k, aeval d (bZeroSSSubst c k) = a k := by
  rw [bZeroSecondSlopeSubst_relations.2] at h1
  simp only [map_add, map_mul, map_pow, aeval_X] at h1
  by_cases hs : a 4 = 0
  · rw [hs] at h1
    by_cases ha : a 2 = 0
    · refine ⟨.u4, ![a 0, a 1, 0, a 3, a 5], ?_⟩
      intro k; fin_cases k <;> simp [bZeroSSSubst, bZeroSSToric, ha, hs]
    · by_cases hc : a 3 = 0
      · refine ⟨.u1, ![a 0, a 2, a 1, 0, a 5], ?_⟩
        intro k; fin_cases k <;> simp [bZeroSSSubst, bZeroSSToric, hc, hs]
      · have hb : a 1 = 0 := by
          have : a 1 * a 2 * a 3 = 0 := by linear_combination h1
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact h
            · exact absurd h ha
          · exact absurd h hc
        refine ⟨.u2, ![a 0, a 2, 0, a 3, a 5], ?_⟩
        intro k; fin_cases k <;> simp [bZeroSSSubst, bZeroSSToric, hb, hs]
  · have hprod : a 1 * a 2 * a 3 ≠ 0 := by
      intro h
      apply hs
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h1 - h)
    have ha : a 2 ≠ 0 := fun h => hprod (by rw [h]; ring)
    have hb : a 1 ≠ 0 := fun h => hprod (by rw [h]; ring)
    refine ⟨.u3, ![a 0, a 2 * a 1 / a 4, a 4 / a 1, a 4 / a 2, a 5], ?_⟩
    intro k; fin_cases k <;> simp [bZeroSSSubst, bZeroSSToric]
    · field_simp
    · field_simp
    · field_simp; linear_combination -h1
    · field_simp

/-- **Prime lift**: every prime of the actual second-slope quadratic chart `T` is the
contraction of a prime of one of the four resolution charts. -/
theorem bZeroSS_prime_lift (p : PrimeSpectrum BZeroSecondSlopeQuadRing) :
    ∃ c, ∃ q : PrimeSpectrum (BZeroSSChartRing c),
      PrimeSpectrum.comap (bZeroSSFromQuad c).toRingHom q = p := by
  let K := FractionRing (BZeroSecondSlopeQuadRing ⧸ p.asIdeal)
  let π : BZeroSecondSlopeQuadRing →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (BZeroSecondSlopeQuadRing ⧸ p.asIdeal) K).comp
      (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  have hker : RingHom.ker π.toRingHom = p.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    change algebraMap (BZeroSecondSlopeQuadRing ⧸ p.asIdeal) K (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let ρS : BZeroSecondSlopeSubstRing →ₐ[ℂ] K := π.comp bZeroSecondSlopeSubstEquiv.symm.toAlgHom
  obtain ⟨c, d, hd⟩ := bZeroSS_point_lift_field (fun k => ρS (chartX k))
    (chart_relation_apply ρS 1)
  have hrel := ssRelation_vanish_of_coords c ρS d hd
  let ρ := ssLift c d hrel
  have hρ : ρ.comp (bZeroSSFromSubst c) = ρS := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      show Ideal.Quotient.mk _ (X k) = (chartX k : BZeroSecondSlopeSubstRing) from rfl,
      bZeroSSFromSubst_X, ssLift_mk, hd k]
    exact (AlgHom.comp_apply ρS (Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range
      (bZeroQuadSubstRelations (bZeroSecondRelations .slope))))) (X k)).symm
  have hρ' : ρ.comp (bZeroSSFromQuad c) = π := by
    rw [bZeroSSFromQuad, ← AlgHom.comp_assoc, hρ]
    apply AlgHom.ext; intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change π (bZeroSecondSlopeSubstEquiv.symm (bZeroSecondSlopeSubstEquiv x)) = π x
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨c, ⟨RingHom.ker ρ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  change Ideal.comap (bZeroSSFromQuad c).toRingHom (RingHom.ker ρ.toRingHom) = _
  rw [RingHom.comap_ker]
  rw [show ρ.toRingHom.comp (bZeroSSFromQuad c).toRingHom = π.toRingHom from
    congrArg AlgHom.toRingHom hρ']
  exact hker

/-- **The resolution morphism is surjective on ALL scheme points** of the actual second-slope
quadratic chart (in particular over the whole locus `a = b = c = s = 0`). -/
theorem bZeroSSToQuadChart_surjective_points (y : BZeroChart1QuadChart .secondSlope) :
    ∃ x : BZeroSecondSlopeResolved, bZeroSSToQuadChart x = y := by
  obtain ⟨c, q, hq⟩ := bZeroSS_prime_lift y
  refine ⟨bZeroSSι c q, ?_⟩
  erw [← Scheme.Hom.comp_apply, bZeroSSι_toQuadChart]
  exact hq

theorem bZeroSSToQuadChart_surjective : Surjective bZeroSSToQuadChart :=
  ⟨fun y => bZeroSSToQuadChart_surjective_points y⟩

/-- Surjectivity onto the open second-slope chart inside the quadratic family. -/
theorem bZeroSSToQuadFamily_onto_chart (z : BZeroChart1QuadraticFamily)
    (hz : z ∈ Set.range (bZeroChart1QuadChartι .secondSlope)) :
    ∃ x : BZeroSecondSlopeResolved, bZeroSSToQuadFamily x = z := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨x, hx⟩ := bZeroSSToQuadChart_surjective_points y
  exact ⟨x, by rw [bZeroSSToQuadFamily, Scheme.Hom.comp_apply, hx]⟩

end
end E11Paper1.Chart4

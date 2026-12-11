module

public import E11Paper1.Chart4.BZeroQuadChartDivisor
public import E11Paper1.Chart4.BZeroPROverlapMaps
public import E11Paper1.Chart4.BZeroSPOverlapMaps
public import E11Paper1.Chart4.BZeroQuadraticQROverlap
public import E11Paper1.SmoothIntegrallyClosed
public import E11Paper1.Chart4.ReducedDivisorIntegralExtension

@[expose] public section

/-!
# AN1/AN2 (ring part): the four actual quadratic charts are reduced and integrally closed in
their total quotient rings

For each of the four actual charts `R_c = BZeroChart1QuadChartRing c` of
`BZeroChart1QuadraticFamily` (literal `AdjoinRoot` algebras `A_c[s]/(s² - t)`):

* the third x2 chart `Q` is smooth (`bZeroChart1QuadChart_thirdX2_algebraSmooth`);
* for `c = S, P, R` the toric element `τ_c` (`k x1 x2`, `v x2`, `w`) is a non-zero-divisor
  dividing `s²`, and EVERY point of `D(τ_c)` is sent into the open Q chart of the SAME quadratic
  family, through the actual chart gluings (`S → P` via `spoTheta`, `P → R` via `prTheta`,
  `R → Q` via the actual Q/R intersection).  Hence `R_c[1/τ_c]` is smooth over `ℂ`.
* `R_c` is reduced (it embeds in the smooth `R_c[1/τ_c]`);
* integral elements of `R_c[1/τ_c]` have no poles along the regular radical divisor `(s)`
  (denominator multiplicities retained: `τ_c ∣ s²`), and smooth algebras are integrally closed in
  every localization at non-zero-divisors; descent along `τ_c` gives that `R_c` is integrally
  closed in its total quotient ring `FractionRing R_c` (localization at ALL non-zero-divisors, no
  domain hypothesis, not claimed to be a field).

Consequently the absolute normalization chart ring `integralClosure R_c (FractionRing R_c)` is
canonically `R_c`-isomorphic to `R_c`.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Points of `D(τ_c)` lie in the smooth Q chart -/

theorem prTheta_w :
    prTheta (AdjoinRoot.of _ (chartX 2)) =
      algebraMap PRQuadP PRQuadPLoc (AdjoinRoot.of _ (chartX 1 * chartX 2)) := by
  erw [prTheta_of, bZeroRtoPv_X]
  simp only [bZeroRtoPvVals, Matrix.cons_val, map_mul]
  rw [prPsiP_algebraMap, prPsiP_algebraMap, prOfP_apply, prOfP_apply]
  exact mul_comm _ _

theorem spoTheta_vx2 :
    spoTheta (AdjoinRoot.of _ (chartX 1 * chartX 2)) =
      algebraMap SPQuadS SPQuadSLoc (AdjoinRoot.of _ (chartX 5 * chartX 1 * chartX 2)) := by
  erw [map_mul, map_mul, spoTheta_of, spoTheta_of, bZeroPtoSk_X, bZeroPtoSk_X]
  simp only [bZeroPtoSkVals, Matrix.cons_val, map_mul]
  rw [spPsiS_algebraMap, spPsiS_algebraMap, spPsiS_algebraMap, spOfS_apply, spOfS_apply,
    spOfS_apply]
  exact congrArg (· * _) (mul_comm _ _)

theorem notMem_of_mul_notMem {A : Type} [CommRing A] {I : Ideal A} {a b : A}
    (h : a * b ∉ I) : a ∉ I := fun ha => h (I.mul_mem_right b ha)

theorem quadR_mem_Q (p : BZeroChart1QuadChart .thirdSlope)
    (hp : (AdjoinRoot.of _ (chartX 2) : BZeroChart1QuadChartRing .thirdSlope) ∉ p.asIdeal) :
    bZeroChart1QuadChartι .thirdSlope p ∈ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  obtain ⟨z, hz⟩ := (bZeroQuadQR_range_iff p).mpr hp
  refine ⟨bZeroQuadQRInclQ z, ?_⟩
  rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

theorem quadP_mem_Q (p : BZeroChart1QuadChart .secondSlope)
    (hp : (AdjoinRoot.of _ (chartX 1 * chartX 2) : BZeroChart1QuadChartRing .secondSlope) ∉
      p.asIdeal) :
    bZeroChart1QuadChartι .secondSlope p ∈ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  have hb : p ∈ (PrimeSpectrum.basicOpen prQb : Set (PrimeSpectrum PRQuadP)) := by
    rw [map_mul] at hp
    exact notMem_of_mul_notMem hp
  rw [← range_specAway] at hb
  obtain ⟨p', rfl⟩ := hb
  rw [← Scheme.Hom.comp_apply, prQuad_glueP, Scheme.Hom.comp_apply]
  apply quadR_mem_Q
  have h := (spec_map_mem_basicOpen prTheta.toRingHom (AdjoinRoot.of _ (chartX 2)) p').mpr
  apply h
  change prTheta (AdjoinRoot.of _ (chartX 2)) ∉ p'.asIdeal
  rw [prTheta_w]
  exact hp

theorem quadS_mem_Q (p : BZeroChart1QuadChart .sparse)
    (hp : (AdjoinRoot.of _ (chartX 5 * chartX 1 * chartX 2) : BZeroChart1QuadChartRing .sparse) ∉
      p.asIdeal) :
    bZeroChart1QuadChartι .sparse p ∈ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  have hb : p ∈ (PrimeSpectrum.basicOpen spQk : Set (PrimeSpectrum SPQuadS)) := by
    rw [map_mul, map_mul] at hp
    exact notMem_of_mul_notMem (notMem_of_mul_notMem hp)
  rw [← range_specAway] at hb
  obtain ⟨p', rfl⟩ := hb
  rw [← Scheme.Hom.comp_apply, spoQuad_glueS, Scheme.Hom.comp_apply]
  apply quadP_mem_Q
  have h := (spec_map_mem_basicOpen spoTheta.toRingHom
    (AdjoinRoot.of _ (chartX 1 * chartX 2)) p').mpr
  apply h
  change spoTheta (AdjoinRoot.of _ (chartX 1 * chartX 2)) ∉ p'.asIdeal
  rw [spoTheta_vx2]
  exact hp

/-- **Every point of `D(τ_c)` of the actual chart `c` lies in the smooth Q chart.** -/
theorem quadDivTau_mem_Q (c : BZeroQuadDivChart) (p : BZeroChart1QuadChart c.chart)
    (hp : quadDivTau c ∉ p.asIdeal) :
    bZeroChart1QuadChartι c.chart p ∈ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  cases c
  · exact quadS_mem_Q p hp
  · exact quadP_mem_Q p hp
  · exact quadR_mem_Q p hp

/-! ## Smoothness of `R_c[1/τ_c]` -/

/-- An affine open of a scheme over `Spec ℂ`, lying inside a smooth open, is smooth over `ℂ`. -/
theorem algebraSmooth_of_range_sub {A : Type} [CommRing A] [Algebra ℂ A] {Y Q : Scheme}
    (S : Y ⟶ Spec (CommRingCat.of ℂ)) (κ : Q ⟶ Y) [IsOpenImmersion κ] (hκ : Smooth (κ ≫ S))
    (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ S = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hr : Set.range j ⊆ Set.range κ) : Algebra.Smooth ℂ A := by
  let l := IsOpenImmersion.lift κ j hr
  have hl : l ≫ κ = j := IsOpenImmersion.lift_fac κ j hr
  haveI : IsOpenImmersion (l ≫ κ) := by rw [hl]; infer_instance
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l κ
  have h : Smooth (l ≫ κ ≫ S) := by
    haveI := hκ
    infer_instance
  rw [← Category.assoc, hl, hj] at h
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)

theorem principalParameterHom_comp_C {A : Type} [CommRing A] [Algebra ℂ A] (b : A) :
    (principalParameterHom (R := ℂ) b).comp Polynomial.C = algebraMap ℂ A := by
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, principalParameterHom, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C]

theorem quadChart_away_structure (c : BZeroChart1Chart) (τ : BZeroChart1QuadChartRing c) :
    (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away τ))) ≫
        bZeroChart1QuadChartι c) ≫ bZeroChart1QuadStructureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away τ))) := by
  rw [bZeroChart1QuadStructureMap, Category.assoc, ← Category.assoc (bZeroChart1QuadChartι c),
    bZeroChart1QuadChartι_parameter, ← Category.assoc, spec_map_comp_ofHom, spec_map_comp_ofHom,
    RingHom.comp_assoc, principalParameterHom_comp_C, ← IsScalarTower.algebraMap_eq]

/-- **`R_c[1/τ_c]` is smooth over `ℂ`.** -/
theorem quadDivTau_away_smooth (c : BZeroQuadDivChart) :
    Algebra.Smooth ℂ (Localization.Away (quadDivTau c)) := by
  apply algebraSmooth_of_range_sub bZeroChart1QuadStructureMap (bZeroChart1QuadChartι .thirdX2)
    bZeroChart1QuadChart_thirdX2_smooth
    (Spec.map (CommRingCat.ofHom (algebraMap (QuadDivRing c) (Localization.Away (quadDivTau c)))) ≫
      bZeroChart1QuadChartι c.chart) (quadChart_away_structure _ _)
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  apply quadDivTau_mem_Q
  have hy : Spec.map (CommRingCat.ofHom (algebraMap (QuadDivRing c) (Localization.Away (quadDivTau c)))) y ∈
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap (QuadDivRing c) (Localization.Away (quadDivTau c))))) :=
    ⟨y, rfl⟩
  rw [range_specAway] at hy
  exact hy

theorem algebraMap_away_injective_of_isRegular {A : Type} [CommRing A] {a : A}
    (ha : IsRegular a) : Function.Injective (algebraMap A (Localization.Away a)) := by
  apply (IsLocalization.injective_iff_isRegular (S := Localization.Away a)
    (Submonoid.powers a)).mpr
  rintro ⟨_, n, rfl⟩
  exact ha.pow n

/-! ## AN1: reducedness of all four whole charts -/

theorem quadDiv_isReduced (c : BZeroQuadDivChart) : IsReduced (QuadDivRing c) := by
  haveI := quadDivTau_away_smooth c
  haveI := isReduced_of_smooth (Localization.Away (quadDivTau c))
  exact isReduced_of_injective _ (algebraMap_away_injective_of_isRegular (quadDivTau_isRegular c))

/-- **AN1: every actual quadratic chart ring is reduced** (proved on the whole unlocalized chart,
not merely on a torus or via the resolution). -/
theorem bZeroChart1QuadChart_isReduced (c : BZeroChart1Chart) :
    IsReduced (BZeroChart1QuadChartRing c) := by
  cases c
  · exact quadDiv_isReduced .sparse
  · exact quadDiv_isReduced .secondSlope
  · haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
    exact isReduced_of_smooth _
  · exact quadDiv_isReduced .thirdSlope

/-! ## Integral closedness -/

theorem quadDiv_awayIntegrallyClosed (c : BZeroQuadDivChart) :
    AwayIntegrallyClosed (QuadDivRing c) := by
  haveI := quadDivTau_away_smooth c
  apply AwayIntegrallyClosed.of_away (quadDivTau c) (quadDivTau_isRegular c).mem_nonZeroDivisors
  · intro z hz
    obtain ⟨x, hx, -⟩ := integral_element_extends_with_supported_denominator (quadDivS c)
      (quadDivTau c) (quadDivS_isRegular c) (quadDivS_isRadical c) 2 (quadDivTau_dvd c) hz
    exact ⟨x, hx⟩
  · exact awayIntegrallyClosed_of_smooth ℂ _

/-- Every actual quadratic chart ring is integrally closed in all localizations at
non-zero-divisors (`Away` form). -/
theorem bZeroChart1QuadChart_awayIntegrallyClosed (c : BZeroChart1Chart) :
    AwayIntegrallyClosed (BZeroChart1QuadChartRing c) := by
  cases c
  · exact quadDiv_awayIntegrallyClosed .sparse
  · exact quadDiv_awayIntegrallyClosed .secondSlope
  · haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
    exact awayIntegrallyClosed_of_smooth ℂ _
  · exact quadDiv_awayIntegrallyClosed .thirdSlope

/-! ## AN1/AN2: total quotient rings and absolute normalization chart rings -/

/-- The actual total quotient ring of a chart: Mathlib `FractionRing`, i.e. localization at ALL
non-zero-divisors (no domain hypothesis; not claimed to be a field). -/
abbrev BZeroQuadTotalQuotient (c : BZeroChart1Chart) := FractionRing (BZeroChart1QuadChartRing c)

/-- The chart embeds into its total quotient ring. -/
theorem bZeroQuadTotalQuotient_injective (c : BZeroChart1Chart) :
    Function.Injective (algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)) :=
  IsLocalization.injective _ le_rfl

/-- The total quotient ring is reduced. -/
theorem bZeroQuadTotalQuotient_isReduced (c : BZeroChart1Chart) :
    IsReduced (BZeroQuadTotalQuotient c) := by
  haveI := bZeroChart1QuadChart_isReduced c
  infer_instance

/-- **AN2 input: every actual chart is integrally closed in its total quotient ring.** -/
theorem bZeroChart1QuadChart_isIntegrallyClosedIn (c : BZeroChart1Chart) :
    IsIntegrallyClosedIn (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c) :=
  (bZeroChart1QuadChart_awayIntegrallyClosed c).isIntegrallyClosedIn _ (nonZeroDivisors _) le_rfl

/-- **AN2: the absolute normalization chart ring** `integralClosure R_c (FractionRing R_c)`. -/
abbrev BZeroQuadAbsNormRing (c : BZeroChart1Chart) :=
  integralClosure (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)

theorem bZeroQuadAbsNorm_algebraMap_bijective (c : BZeroChart1Chart) :
    Function.Bijective (algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadAbsNormRing c)) := by
  obtain ⟨hinj, hint⟩ := isIntegrallyClosedIn_iff.mp (bZeroChart1QuadChart_isIntegrallyClosedIn c)
  constructor
  · intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := hint hz
    exact ⟨x, Subtype.ext hx⟩

/-- **The canonical map of the original chart to its absolute normalization is an isomorphism**
(over the original chart ring). -/
def bZeroQuadAbsNormEquiv (c : BZeroChart1Chart) :
    BZeroChart1QuadChartRing c ≃ₐ[BZeroChart1QuadChartRing c] BZeroQuadAbsNormRing c :=
  AlgEquiv.ofBijective (Algebra.ofId _ _) (bZeroQuadAbsNorm_algebraMap_bijective c)

theorem bZeroQuadAbsNormEquiv_apply (c : BZeroChart1Chart) (x : BZeroChart1QuadChartRing c) :
    bZeroQuadAbsNormEquiv c x = algebraMap _ _ x := rfl

/-- The image of the original chart in its total quotient ring is the FULL integral closure. -/
theorem bZeroQuadAbsNorm_range (c : BZeroChart1Chart) :
    (Algebra.ofId (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)).range =
      (integralClosure (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact isIntegral_algebraMap
  · intro hz
    obtain ⟨x, hx⟩ := (isIntegrallyClosedIn_iff.mp
      (bZeroChart1QuadChart_isIntegrallyClosedIn c)).2 hz
    exact ⟨x, hx⟩

end
end E11Paper1.Chart4

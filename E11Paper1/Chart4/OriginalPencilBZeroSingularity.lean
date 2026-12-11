module

public import E11Paper1.OriginalPencilGlobalSourceConsumer
public import E11Paper1.OriginalPencilSmoothCoordinates
public import E11Paper1.SingularHypersurfacePoint
public import E11Paper1.OriginalPencilGlobalFaceRanges

@[expose] public section

/-!
# The B-zero locus of the ACTUAL original pencil carries singular points

This module is the precise obstruction behind condition F3 of the T1-F root.  On the
first smooth original chart (cone `![0, 1, 2, 4]`, original index `1`), in the literal
polynomial coordinates of `OriginalPencilSmoothCoordinates`, the sparse section is

  `B = x₃² + x₀⁴x₁⁴x₂⁴ + x₁⁴ + 1 + x₂⁴ + x₀⁴x₃⁴`

(all six original coefficients equal to one).  At the closed point
`x₀ = x₁ = x₃ = 0`, `x₂ = ζ`, `t = 0` with `ζ⁴ = -1` we have `B = 0`, the point lies on
the literal central fibre, and the differential of `x₀x₁x₂x₃ + tB` vanishes.  Hence:

* no basic open neighbourhood of that point in the actual chart is formally smooth over `ℂ`;
* the same holds after the literal quadratic base change `t = s²`;
* the ACTUAL glued eleven-chart original family is not smooth over `ℂ`.

Consequently the B-nonzero opens cannot be enlarged to a smooth model of the whole pencil
without modifying the B-zero locus: the ordered small modifications are mandatory input
to F1-F4, not an optional restriction.
-/

namespace E11Paper1.Chart4

noncomputable section

open Polynomial CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- A fourth root of `-1`. -/
def bZeroRoot : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 4))

theorem bZeroRoot_pow_four : bZeroRoot ^ 4 = -1 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 4))

/-- The coefficient coordinates `(x₀, x₁, x₂, x₃) = (0, 0, ζ, 0)` of the B-zero point. -/
def bZeroPoint : Fin 4 → ℂ := ![0, 0, bZeroRoot, 0]

/-- Evaluation at the B-zero point of the literal central fibre (`t = 0`). -/
def bZeroEval : Polynomial (MvPolynomial (Fin 4) ℂ) →+* ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval bZeroPoint) 0

/-- Exponents of the six sparse monomials in ORIGINAL chart 4 (cone `[0,1,3,4]`). -/
def bZeroChartExponent : Fin 6 → Fin 4 → ℕ :=
  ![![0, 0, 0, 2], ![4, 4, 0, 0], ![0, 4, 0, 0], ![0, 0, 4, 0], ![0, 0, 0, 0], ![4, 0, 0, 4]]

theorem bZeroChartExponent_spec (v : DeltaVertex) (k : Fin 4) :
    originalPencilSmoothExponentEquiv 3 (originalPencilSparseExponent 4 v) k =
      bZeroChartExponent v k := by
  apply Int.ofNat_inj.mp
  rw [originalPencilSmoothExponentEquiv_apply]
  revert v k
  decide

/-- The literal sparse section of the first smooth original chart vanishes at the point. -/
theorem bZeroPoint_sparse_eq_zero :
    MvPolynomial.eval bZeroPoint (originalPencilSmoothSparsePolynomial 3) = 0 := by
  rw [originalPencilSmoothSparsePolynomial, map_sum]
  simp only [MvPolynomial.eval_monomial, one_mul, Fin.succ_zero_eq_one,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  erw [Finset.sum_congr rfl (fun v _ => Finset.prod_congr rfl
    (fun k _ => congrArg (bZeroPoint k ^ ·) (bZeroChartExponent_spec v k)))]
  simp only [Fin.sum_univ_six, Fin.prod_univ_four, bZeroChartExponent, bZeroPoint]
  simp [bZeroRoot_pow_four]

theorem originalPencilSmoothChart_polynomial_shape :
    rawAffinePencilPolynomial (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3) =
      C (MvPolynomial.X 0) * C (MvPolynomial.X 1) * C (MvPolynomial.X 2) *
          C (MvPolynomial.X 3) + X * C (originalPencilSmoothSparsePolynomial 3) := by
  simp [rawAffinePencilPolynomial, Fin.prod_univ_four, mul_assoc]

theorem originalPencilSmoothChart_polynomial_ne_zero :
    rawAffinePencilPolynomial (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f => Polynomial.coeff f 0) h
  simp only [rawAffinePencilPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_zero,
    Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_zero] at h0
  exact (Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero k) h0

instance polynomialMvPolynomial_formallySmooth :
    Algebra.FormallySmooth ℂ (Polynomial (MvPolynomial (Fin 4) ℂ)) :=
  Algebra.FormallySmooth.comp ℂ (MvPolynomial (Fin 4) ℂ) _

/-- **The actual first smooth original chart is singular at the B-zero point.**
For every `g` not vanishing at the point (i.e. every basic open neighbourhood), the
localization of the literal chart algebra is not formally smooth over `ℂ`. -/
theorem originalPencilSmoothChart_bZero_not_formallySmooth
    (g : Polynomial (MvPolynomial (Fin 4) ℂ)) (hg : bZeroEval g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ
      (Localization.Away (Ideal.Quotient.mk _ g : OriginalPencilSmoothChartAlgebra 3)) :=
  not_formallySmooth_localizedQuotient_of_singular_point ℂ bZeroEval _ _ _ _ _ _ _ g
    originalPencilSmoothChart_polynomial_shape originalPencilSmoothChart_polynomial_ne_zero
    (by simp [bZeroEval, bZeroPoint]) (by simp [bZeroEval, bZeroPoint])
    (by simp [bZeroEval]) (by simp [bZeroEval, bZeroPoint_sparse_eq_zero]) hg

/-- The point lies on the literal central fibre and on the zero locus of the ORIGINAL sparse
section: it is NOT in the B-nonzero open of this chart. -/
theorem bZeroEval_parameter_and_sparse :
    bZeroEval X = 0 ∧ bZeroEval (C (originalPencilSmoothSparsePolynomial 3)) = 0 ∧
      bZeroEval (rawAffinePencilPolynomial (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3)) = 0 := by
  refine ⟨by simp [bZeroEval], by simp [bZeroEval, bZeroPoint_sparse_eq_zero], ?_⟩
  rw [originalPencilSmoothChart_polynomial_shape]
  simp [bZeroEval, bZeroPoint]

/-- The literal quadratic base change `t = s²` of the same chart: `x₀x₁x₂x₃ + s²B`. -/
def originalPencilSmoothQuadraticPolynomial : Polynomial (MvPolynomial (Fin 4) ℂ) :=
  C (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ)) +
    X ^ 2 * C (originalPencilSmoothSparsePolynomial 3)

theorem originalPencilSmoothQuadraticPolynomial_eq_compose :
    originalPencilSmoothQuadraticPolynomial =
      (rawAffinePencilPolynomial (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
        (originalPencilSmoothSparsePolynomial 3)).comp (X ^ 2) := by
  rw [originalPencilSmoothQuadraticPolynomial, rawAffinePencilPolynomial, Polynomial.add_comp,
    Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.C_comp]

/-- **Quadratic base change does not remove the B-zero singularity.** -/
theorem originalPencilSmoothQuadraticChart_bZero_not_formallySmooth
    (g : Polynomial (MvPolynomial (Fin 4) ℂ)) (hg : bZeroEval g ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ
      (Localization.Away (Ideal.Quotient.mk
        (Ideal.span {originalPencilSmoothQuadraticPolynomial}) g)) := by
  refine not_formallySmooth_localizedQuotient_of_singular_point ℂ bZeroEval _
    (C (MvPolynomial.X 0)) (C (MvPolynomial.X 1)) (C (MvPolynomial.X 2)) (C (MvPolynomial.X 3))
    (X ^ 2) (C (originalPencilSmoothSparsePolynomial 3)) g ?_ ?_
    (by simp [bZeroEval, bZeroPoint]) (by simp [bZeroEval, bZeroPoint])
    (by simp [bZeroEval]) (by simp [bZeroEval, bZeroPoint_sparse_eq_zero]) hg
  · simp [originalPencilSmoothQuadraticPolynomial, Fin.prod_univ_four, mul_assoc]
  · intro h
    have h0 := congrArg (fun f => Polynomial.coeff f 0) h
    simp only [originalPencilSmoothQuadraticPolynomial, Polynomial.coeff_add,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
    have hc : (X ^ 2 * C (originalPencilSmoothSparsePolynomial 3)).coeff 0 = 0 := by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    rw [hc, add_zero] at h0
    exact (Finset.prod_ne_zero_iff.mpr fun k _ => MvPolynomial.X_ne_zero k) h0

/-! ## Transport to the ORIGINAL chart algebra and the ACTUAL global family -/

/-- The B-zero point as a `ℂ`-point of the literal ORIGINAL chart algebra (original index 1). -/
def bZeroChartHom : OriginalPencilChartAlgebra (3 : Fin 10).succ →+* ℂ :=
  (Ideal.Quotient.lift _ bZeroEval (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, bZeroEval_parameter_and_sparse.2.2, mul_zero])).comp
    (originalPencilSmoothChartEquiv 3).toRingEquiv.toRingHom

theorem bZeroChartHom_parameter :
    bZeroChartHom (originalPencilChartParameter (3 : Fin 10).succ) = 0 := by
  simp only [bZeroChartHom, RingHom.comp_apply]
  change Ideal.Quotient.lift _ bZeroEval _
    (originalPencilSmoothChartEquiv 3 (originalPencilChartParameter (3 : Fin 10).succ)) = 0
  rw [originalPencilSmoothChartEquiv_parameter, Ideal.Quotient.lift_mk]
  exact bZeroEval_parameter_and_sparse.1

theorem bZeroChartHom_sparse :
    bZeroChartHom (Ideal.Quotient.mk _ (C (originalPencilSparseSection (3 : Fin 10).succ))) = 0 := by
  simp only [bZeroChartHom, RingHom.comp_apply]
  change Ideal.Quotient.lift _ bZeroEval _ (originalPencilSmoothChartEquiv 3
    (Ideal.Quotient.mk _ (C (originalPencilSparseSection (3 : Fin 10).succ)))) = 0
  rw [originalPencilSmoothChartEquiv_coefficient, originalPencilSmoothCoefficientEquiv_sparse,
    Ideal.Quotient.lift_mk]
  exact bZeroEval_parameter_and_sparse.2.1

/-- Localizations along a `ℂ`-algebra isomorphism. -/
def awayAlgEquivOfAlgEquiv {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (a : A) : Localization.Away a ≃ₐ[ℂ] Localization.Away (e a) :=
  AlgEquiv.ofRingEquiv (f := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers a)
    (T := Submonoid.powers (e a)) (Localization.Away a)
    (Localization.Away (e a)) e.toRingEquiv (Submonoid.map_powers _ a)) (fun c => by
    have h0 : algebraMap ℂ (Localization.Away a) c =
        algebraMap A (Localization.Away a) (algebraMap ℂ A c) := rfl
    rw [h0]
    refine (IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers a)
      (T := Submonoid.powers (e a)) (S := Localization.Away a) (Q := Localization.Away (e a))
      (j := e.toRingEquiv) (Submonoid.map_powers _ a) (algebraMap ℂ A c)).trans ?_
    change algebraMap B _ (e (algebraMap ℂ A c)) = _
    rw [AlgEquiv.commutes]
    rfl)

/-- **The literal ORIGINAL chart `1` is singular at the B-zero point**: every basic open
neighbourhood of the point is not formally smooth over `ℂ`. -/
theorem originalPencilChart_bZero_not_formallySmooth
    (a : OriginalPencilChartAlgebra (3 : Fin 10).succ) (ha : bZeroChartHom a ≠ 0) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away a) := by
  intro hsm
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (originalPencilSmoothChartEquiv 3 a)
  have hgval : bZeroEval g ≠ 0 := by
    have : bZeroChartHom a = bZeroEval g := by
      simp only [bZeroChartHom, RingHom.comp_apply]
      change Ideal.Quotient.lift _ bZeroEval _ (originalPencilSmoothChartEquiv 3 a) = _
      rw [← hg, Ideal.Quotient.lift_mk]
    rwa [← this]
  have E := awayAlgEquivOfAlgEquiv (originalPencilSmoothChartEquiv 3) a
  haveI := Algebra.FormallySmooth.of_equiv E
  rw [← hg] at this
  exact originalPencilSmoothChart_bZero_not_formallySmooth g hgval this

/-- The B-zero point as a point of the literal ORIGINAL chart scheme. -/
def bZeroChartPoint : OriginalPencilSchemeChart (3 : Fin 10).succ :=
  ⟨RingHom.ker bZeroChartHom, RingHom.ker_isPrime _⟩

/-- The B-zero point of the ACTUAL glued eleven-chart original family. -/
def bZeroGlobalPoint : OriginalPencilGlobalFamily :=
  originalPencilGlobalFamilyChart (3 : Fin 10).succ bZeroChartPoint

/-- The actual global family viewed over `Spec ℂ` through its full complex parameter. -/
def originalPencilGlobalFamilyOverComplex :
    OriginalPencilGlobalFamily ⟶ Spec (CommRingCat.of ℂ) :=
  originalPencilGlobalFamilyParameter ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* ℂ[X]))

/-- **B-zero obstruction on the ACTUAL global original family.**  No open neighbourhood of
the B-zero point `bZeroGlobalPoint` of the glued eleven-chart pencil is smooth over `ℂ`. -/
theorem originalPencilGlobalFamily_not_smooth_near_bZeroPoint
    (U : OriginalPencilGlobalFamily.Opens) (hU : bZeroGlobalPoint ∈ U) :
    ¬ Smooth (U.ι ≫ originalPencilGlobalFamilyOverComplex) := by
  intro hsm
  set ι := originalPencilGlobalFamilyChart (3 : Fin 10).succ
  have hy : bZeroChartPoint ∈ ι ⁻¹ᵁ U := hU
  obtain ⟨V, ⟨a, rfl⟩, hyV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens) hy
  have ha : bZeroChartHom a ≠ 0 := by
    intro h
    exact hyV (show a ∈ RingHom.ker bZeroChartHom from h)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (OriginalPencilChartAlgebra (3 : Fin 10).succ)
    (Localization.Away a)))
  have hrange : Set.range (j ≫ ι).base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : j.base z ∈ PrimeSpectrum.basicOpen a := by
      have hzRange : j.base z ∈ Set.range (PrimeSpectrum.comap
          (algebraMap _ (Localization.Away a))) := ⟨z, rfl⟩
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a] at hzRange
      exact hzRange
    exact hVle hz
  let lift := IsOpenImmersion.lift U.ι (j ≫ ι) hrange
  haveI : IsOpenImmersion lift := IsOpenImmersion.of_comp lift U.ι
  have hfac : lift ≫ U.ι = j ≫ ι := IsOpenImmersion.lift_fac _ _ _
  have hcomp : Smooth (j ≫ ι ≫ originalPencilGlobalFamilyOverComplex) := by
    rw [← Category.assoc, ← hfac, Category.assoc]
    infer_instance
  have hspec : j ≫ ι ≫ originalPencilGlobalFamilyOverComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away a))) := by
    simp only [originalPencilGlobalFamilyOverComplex, ι, j]
    rw [← Category.assoc (originalPencilGlobalFamilyChart _),
      originalPencilGlobalFamilyChart_over_complex_parameter, originalPencilChartToParameterSpec,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    change algebraMap _ (Localization.Away a)
      (originalPencilChartToParameterHom (3 : Fin 10).succ (Polynomial.C c)) = _
    rw [originalPencilChartToParameterHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C]
    rfl
  rw [hspec, HasRingHomProperty.Spec_iff (P := @Smooth)] at hcomp
  have hsmooth : Algebra.Smooth ℂ (Localization.Away a) :=
    RingHom.smooth_algebraMap.mp hcomp
  exact originalPencilChart_bZero_not_formallySmooth a ha inferInstance

/-- In particular the ACTUAL global original family is not smooth over `ℂ`. -/
theorem originalPencilGlobalFamily_not_smooth :
    ¬ Smooth originalPencilGlobalFamilyOverComplex := by
  intro h
  exact originalPencilGlobalFamily_not_smooth_near_bZeroPoint ⊤ trivial (by infer_instance)

/-! ## The B-zero point lies on the literal central fibre and outside EVERY B-nonzero open -/

theorem bZeroChartHom_comp_parameter :
    bZeroChartHom.comp (originalPencilChartToParameterHom (3 : Fin 10).succ) =
      Polynomial.evalRingHom 0 := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    simp only [originalPencilChartToParameterHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, bZeroChartHom]
    change Ideal.Quotient.lift _ bZeroEval _ (originalPencilSmoothChartEquiv 3
      (Ideal.Quotient.mk _ (C (algebraMap ℂ (OriginalPencilConeAlgebra (3 : Fin 10).succ) c)))) = c
    rw [originalPencilSmoothChartEquiv_coefficient, AlgEquiv.commutes, Ideal.Quotient.lift_mk]
    simp [bZeroEval]
  · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    simp only [originalPencilChartToParameterHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X]
    exact bZeroChartHom_parameter

/-- **The B-zero point lies on the literal ORIGINAL central fibre `t = 0`.** -/
theorem bZeroGlobalPoint_parameter :
    originalPencilGlobalFamilyParameter bZeroGlobalPoint =
      (⟨Ideal.span {X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr
        Polynomial.prime_X⟩ : PrimeSpectrum (Polynomial ℂ)) := by
  change (originalPencilGlobalFamilyChart (3 : Fin 10).succ ≫ originalPencilGlobalFamilyParameter)
    bZeroChartPoint = _
  rw [originalPencilGlobalFamilyChart_over_complex_parameter]
  apply PrimeSpectrum.ext
  change Ideal.comap (originalPencilChartToParameterHom (3 : Fin 10).succ)
    (RingHom.ker bZeroChartHom) = _
  rw [RingHom.comap_ker, bZeroChartHom_comp_parameter, Polynomial.ker_evalRingHom,
    map_zero, sub_zero]

theorem bZeroChartHom_coordinate_three :
    bZeroChartHom (originalPencilChartCoordinate (3 : Fin 10).succ 3) = 0 := by
  simp only [bZeroChartHom, RingHom.comp_apply]
  change Ideal.Quotient.lift _ bZeroEval _ (originalPencilSmoothChartEquiv 3
    (originalPencilChartCoordinate (3 : Fin 10).succ 3)) = 0
  rw [originalPencilChartCoordinate, originalPencilSmoothChartEquiv_coefficient,
    originalPencilSmoothCoefficientEquiv_single, Ideal.Quotient.lift_mk]
  have hexp : ∀ k : Fin 4, originalPencilSmoothExponentEquiv 3
      (originalPencilDualGenerator (3 : Fin 10).succ 3) k = (![0, 0, 0, 2] : Fin 4 → ℕ) k := by
    intro k
    apply Int.ofNat_inj.mp
    rw [originalPencilSmoothExponentEquiv_apply]
    revert k
    decide
  simp only [bZeroEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_four, hexp, hexp, hexp, hexp]
  simp [bZeroPoint]

theorem bZeroChartPoint_not_mem_overlap_with_E11_chart :
    bZeroChartPoint ∉ Set.range (originalPencilSchemeLeft (3 : Fin 10).succ 0) := by
  rw [originalPencilSchemeLeft_range]
  intro h
  have h3 : (3 : Fin 4) ∉ originalPencilRayFacePositions (3 : Fin 10).succ
      (originalPencilCommonRays (3 : Fin 10).succ 0) := by decide
  exact h 3 h3 bZeroChartHom_coordinate_three

instance mvPolynomialFin4_smooth : Algebra.Smooth ℂ (MvPolynomial (Fin 4) ℂ) where
  formallySmooth := inferInstance
  finitePresentation := inferInstance

theorem originalPencilSmoothOpenCoefficients_smooth (j : Fin 10) :
    Algebra.Smooth ℂ (OriginalPencilOpenCoefficients j.succ) := by
  haveI : Algebra.Smooth ℂ (OriginalPencilConeAlgebra j.succ) :=
    Algebra.Smooth.of_equiv (originalPencilSmoothCoefficientEquiv j).symm
  haveI : Algebra.Smooth (OriginalPencilConeAlgebra j.succ) (OriginalPencilOpenCoefficients j.succ) :=
    Algebra.Smooth.of_isLocalization_Away (originalPencilSparseSection j.succ)
  exact Algebra.Smooth.comp ℂ (OriginalPencilConeAlgebra j.succ) _

/-- **The B-nonzero opens do NOT cover the literal central fibre of the ACTUAL global
original family**: the B-zero point (which lies on `t = 0`) is outside the B-nonzero graph
open of EVERY one of the eleven original charts. -/
theorem bZeroGlobalPoint_not_mem_any_graphOpen (i : Fin 11) :
    bZeroGlobalPoint ∉ Set.range (originalPencilGlobalGraphOpen i) := by
  rintro ⟨z, hz⟩
  cases i using Fin.cases with
  | zero =>
    have heq : originalPencilGlobalFamilyChart (3 : Fin 10).succ bZeroChartPoint =
        originalPencilGlobalFamilyChart 0 (originalPencilOpenGraphSpec 0 z) := by
      rw [← Scheme.Hom.comp_apply]
      exact hz.symm
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := originalPencilGlobalFamilyChart (3 : Fin 10).succ)
      (g := originalPencilGlobalFamilyChart 0) _ _ heq
    have hpb : IsPullback (originalPencilSchemeLeft (3 : Fin 10).succ 0)
        (originalPencilSchemeRight (3 : Fin 10).succ 0)
        (originalPencilGlobalFamilyChart (3 : Fin 10).succ) (originalPencilGlobalFamilyChart 0) :=
      originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing _ _
    apply bZeroChartPoint_not_mem_overlap_with_E11_chart
    refine ⟨hpb.isoPullback.inv w, ?_⟩
    rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst]
    exact hw
  | succ j =>
    set f := originalPencilGlobalGraphOpen j.succ
    have hU : bZeroGlobalPoint ∈ f.opensRange := ⟨z, hz⟩
    apply originalPencilGlobalFamily_not_smooth_near_bZeroPoint _ hU
    have hι : f.opensRange.ι = f.isoOpensRange.inv ≫ f := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    have hspec : f ≫ originalPencilGlobalFamilyOverComplex =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (OriginalPencilOpenCoefficients j.succ))) := by
      simp only [originalPencilGlobalFamilyOverComplex, f]
      rw [← Category.assoc, originalPencilGlobalGraphOpen_over_complex_parameter, ← Spec.map_comp]
      congr 1
      ext c
      simp [polynomialParameterValueHom, originalPencilOpenComplexHom]
      rfl
    have hsm : Smooth (f ≫ originalPencilGlobalFamilyOverComplex) := by
      rw [hspec, HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr (originalPencilSmoothOpenCoefficients_smooth j)
    rw [hι, Category.assoc]
    infer_instance

end

end E11Paper1.Chart4

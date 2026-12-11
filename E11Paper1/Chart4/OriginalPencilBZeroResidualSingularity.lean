module

public import E11Paper1.Chart4.OriginalPencilBZeroResidualAlgebra

@[expose] public section

/-!
# The R54 B-zero patch and its literal quadratic pullback are NOT smooth

This module turns the ring-level computation of `OriginalPencilBZeroResidualAlgebra` into
statements about the ACTUAL glued schemes constructed in R54:

* `BZeroIncidenceGluedFamily` (the effective two-chart gluing of the `(x0, B)` incidence
  charts over original chart 1), and
* `BZeroIncidenceGluedQuadraticFamily` (its actual pullback along `t = s²`).

At the slope-zero lift of the original B-zero point (`x0 = x1 = x3 = t = h = 0`, `x2 = ζ`,
and `s = 0` on the quadratic patch) no open neighbourhood is smooth over `ℂ`.  The lifted
point maps to `bZeroGlobalPoint`.

Consequently the single `(x0, B)` modification of R54 does NOT resolve the B-zero
singularity, with or without the base change `t = s²`: every family containing either
patch as an open subscheme fails F4.  Further ordered modifications are required.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- Generic transfer: if an affine open chart `Spec A ⊆ X` over `ℂ` has a point at which no
basic open localization is formally smooth, then no open neighbourhood of its image in `X`
is smooth over `ℂ`. -/
theorem not_smooth_near_of_affine_chart {X : Scheme.{0}} (S : X ⟶ Spec (CommRingCat.of ℂ))
    {A : Type} [CommRing A] [Algebra ℂ A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (hι : ι ≫ S = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (x : PrimeSpectrum A)
    (hloc : ∀ a : A, a ∉ x.asIdeal → ¬ Algebra.FormallySmooth ℂ (Localization.Away a))
    (U : X.Opens) (hU : ι x ∈ U) : ¬ Smooth (U.ι ≫ S) := by
  intro hsm
  have hy : x ∈ ι ⁻¹ᵁ U := hU
  obtain ⟨V, ⟨a, rfl⟩, hyV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens) hy
  have ha : a ∉ x.asIdeal := hyV
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  have hrange : Set.range (j ≫ ι).base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : j.base z ∈ PrimeSpectrum.basicOpen a := by
      have hzRange : j.base z ∈ Set.range (PrimeSpectrum.comap
          (algebraMap A (Localization.Away a))) := ⟨z, rfl⟩
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a] at hzRange
      exact hzRange
    exact hVle hz
  let lift := IsOpenImmersion.lift U.ι (j ≫ ι) hrange
  have hfac : lift ≫ U.ι = j ≫ ι := IsOpenImmersion.lift_fac _ _ _
  have hcomp : Smooth (j ≫ ι ≫ S) := by
    rw [← Category.assoc, ← hfac, Category.assoc]
    infer_instance
  have hspec : j ≫ ι ≫ S =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away a))) := by
    rw [hι, ← Spec.map_comp]
    rfl
  rw [hspec, HasRingHomProperty.Spec_iff (P := @Smooth)] at hcomp
  have hsmooth : Algebra.Smooth ℂ (Localization.Away a) :=
    RingHom.smooth_algebraMap.mp hcomp
  exact hloc a ha inferInstance

/-! ## The glued incidence patch -/

/-- Structure morphism of the R54 glued incidence patch to `Spec ℂ`. -/
def bZeroIncidenceGluedOverComplex :
    BZeroIncidenceGluedFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroIncidenceGluedParameter ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem bZeroIncidenceChart_overComplex (side : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedOverComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (BZeroIncidenceChartRing side))) := by
  erw [bZeroIncidenceGluedOverComplex, ← Category.assoc, bZeroIncidenceGluedParameter_chart,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  simp [principalParameterHom]

/-- The slope-zero lift of the original B-zero point on the glued incidence patch. -/
def bZeroIncidenceGluedSlopeZeroPoint : BZeroIncidenceGluedFamily.carrier :=
  bZeroIncidenceGlueData.ι .x0 (bZeroIncidenceChartPoint .x0 0)

theorem bZeroIncidenceGluedSlopeZeroPoint_global :
    bZeroIncidenceGluedToGlobal bZeroIncidenceGluedSlopeZeroPoint = bZeroGlobalPoint :=
  bZeroIncidenceGluedPoint_global .x0 0

theorem bZeroX0Chart_localization_not_formallySmooth (a : BZeroIncidenceChartRing .x0)
    (ha : a ∉ (bZeroIncidenceChartPoint .x0 0).asIdeal) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away a) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply bZeroX0Chart_not_formallySmooth_near_slopeZero g
  intro h
  apply ha
  change bZeroIncidenceChartPointHom .x0 0 (Ideal.Quotient.mk _ g) = 0
  simpa [bZeroIncidenceChartPointHom] using h

/-- **Residual B-zero obstruction on the ACTUAL R54 glued patch.**  No open neighbourhood
of the slope-zero lift of the B-zero point is smooth over `ℂ`. -/
theorem bZeroIncidenceGlued_not_smooth_near_slopeZero
    (U : BZeroIncidenceGluedFamily.Opens) (hU : bZeroIncidenceGluedSlopeZeroPoint ∈ U) :
    ¬ Smooth (U.ι ≫ bZeroIncidenceGluedOverComplex) :=
  @not_smooth_near_of_affine_chart _ bZeroIncidenceGluedOverComplex
    (BZeroIncidenceChartRing .x0) _ _ (bZeroIncidenceGlueData.ι .x0)
    (bZeroIncidenceGlueData.ι_isOpenImmersion .x0) (bZeroIncidenceChart_overComplex .x0)
    (bZeroIncidenceChartPoint .x0 0) bZeroX0Chart_localization_not_formallySmooth U hU

theorem bZeroIncidenceGlued_not_smooth : ¬ Smooth bZeroIncidenceGluedOverComplex := by
  intro h
  exact bZeroIncidenceGlued_not_smooth_near_slopeZero ⊤ trivial (by infer_instance)

/-! ## The literal quadratic pullback -/

/-- Structure morphism of the actual quadratic pullback patch to `Spec ℂ`. -/
def bZeroIncidenceGluedQuadraticOverComplex :
    BZeroIncidenceGluedQuadraticFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroIncidenceGluedQuadraticParameter ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem squareParameterSpec_overComplex :
    bZeroIncidenceSquareParameter ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) := by
  rw [bZeroIncidenceSquareParameter, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  simp [squareParameterRingHom]

theorem bZeroIncidenceGluedQuadraticOverComplex_eq :
    bZeroIncidenceGluedQuadraticOverComplex =
      pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter ≫
        bZeroIncidenceGluedOverComplex := by
  rw [bZeroIncidenceGluedQuadraticOverComplex, ← squareParameterSpec_overComplex,
    bZeroIncidenceGluedOverComplex, bZeroIncidenceGluedQuadraticParameter,
    ← Category.assoc, ← pullback.condition, Category.assoc]

theorem bZeroIncidenceQuadraticChartι_fst (side : BZeroIncidenceSide) :
    bZeroIncidenceQuadraticChartι side ≫
        pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Polynomial.X ^ 2 -
        Polynomial.C (bZeroIncidenceChartParameter side)))) ≫
          bZeroIncidenceGlueData.ι side := by
  rw [bZeroIncidenceQuadraticChartι, Category.assoc, ← pullback.condition,
    ← Category.assoc]
  congr 1
  rw [bZeroIncidenceQuadraticChartIso]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackRightPullbackFstIso_inv_fst]
  erw [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_fst, Category.comp_id]
  exact IsPullback.isoPullback_hom_fst _

theorem bZeroIncidenceQuadraticChart_overComplex (side : BZeroIncidenceSide) :
    bZeroIncidenceQuadraticChartι side ≫ bZeroIncidenceGluedQuadraticOverComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (BZeroIncidenceQuadraticChartRing side))) := by
  let v := bZeroIncidenceQuadraticChartι side
  let p := pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter
  let q := AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (bZeroIncidenceChartParameter side))
  let a := Spec.map (CommRingCat.ofHom q)
  let j := bZeroIncidenceGlueData.ι side
  let g := bZeroIncidenceGluedOverComplex
  let β := algebraMap ℂ (BZeroIncidenceChartRing side)
  have hv : v ≫ p = a ≫ j := bZeroIncidenceQuadraticChartι_fst side
  have hg : j ≫ g = Spec.map (CommRingCat.ofHom β) := bZeroIncidenceChart_overComplex side
  exact (congrArg (v ≫ ·) bZeroIncidenceGluedQuadraticOverComplex_eq).trans <|
    (Category.assoc v p g).symm.trans <|
    (congrArg (· ≫ g) hv).trans <|
    (Category.assoc a j g).trans <|
    (congrArg (a ≫ ·) hg).trans <|
    (Spec.map_comp (CommRingCat.ofHom β) (CommRingCat.ofHom q)).symm

/-- The slope-zero, `s = 0` lift of the original B-zero point on the quadratic patch. -/
def bZeroIncidenceGluedQuadraticSlopeZeroPoint :
    BZeroIncidenceGluedQuadraticFamily.carrier :=
  bZeroIncidenceQuadraticChartι .x0 (bZeroIncidenceQuadraticChartPoint .x0 0)

theorem bZeroQuadraticChartPoint_under (side : BZeroIncidenceSide) (h : ℂ) :
    Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Polynomial.X ^ 2 -
        Polynomial.C (bZeroIncidenceChartParameter side))))
      (bZeroIncidenceQuadraticChartPoint side h) = bZeroIncidenceChartPoint side h := by
  apply PrimeSpectrum.ext
  change Ideal.comap _ (RingHom.ker (bZeroIncidenceQuadraticChartPointHom side h)) =
    RingHom.ker (bZeroIncidenceChartPointHom side h)
  rw [RingHom.comap_ker]
  congr 1
  apply RingHom.ext
  intro x
  simp [bZeroIncidenceQuadraticChartPointHom]

theorem bZeroIncidenceGluedQuadraticSlopeZeroPoint_global :
    bZeroIncidenceGluedQuadraticToGlobal bZeroIncidenceGluedQuadraticSlopeZeroPoint =
      bZeroGlobalPoint := by
  let v := bZeroIncidenceQuadraticChartι .x0
  let p := pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter
  let q := Spec.map (CommRingCat.ofHom (AdjoinRoot.of (Polynomial.X ^ 2 -
    Polynomial.C (bZeroIncidenceChartParameter .x0))))
  let j := bZeroIncidenceGlueData.ι .x0
  let x := bZeroIncidenceQuadraticChartPoint .x0 0
  have hx : p (v x) = j (bZeroIncidenceChartPoint .x0 0) :=
    (Scheme.Hom.comp_apply v p x).symm.trans <|
      (congrArg (fun m => m x) (bZeroIncidenceQuadraticChartι_fst .x0)).trans <|
      (Scheme.Hom.comp_apply q j x).trans <|
      congrArg j (bZeroQuadraticChartPoint_under .x0 0)
  exact (Scheme.Hom.comp_apply p bZeroIncidenceGluedToGlobal (v x)).trans <|
    (congrArg bZeroIncidenceGluedToGlobal hx).trans (bZeroIncidenceGluedPoint_global .x0 0)

theorem bZeroX0QuadChart_localization_not_formallySmooth (a : BZeroX0QuadRing)
    (ha : a ∉ (bZeroIncidenceQuadraticChartPoint .x0 0).asIdeal) :
    ¬ Algebra.FormallySmooth ℂ (Localization.Away a) :=
  bZeroX0QuadChart_not_formallySmooth_near_slopeZero a ha

/-- **Residual B-zero obstruction on the ACTUAL quadratic pullback `t = s²` of the R54
patch.**  No open neighbourhood of the lifted point is smooth over `ℂ`. -/
theorem bZeroIncidenceGluedQuadratic_not_smooth_near_slopeZero
    (U : BZeroIncidenceGluedQuadraticFamily.Opens)
    (hU : bZeroIncidenceGluedQuadraticSlopeZeroPoint ∈ U) :
    ¬ Smooth (U.ι ≫ bZeroIncidenceGluedQuadraticOverComplex) :=
  not_smooth_near_of_affine_chart bZeroIncidenceGluedQuadraticOverComplex
    (bZeroIncidenceQuadraticChartι .x0) (bZeroIncidenceQuadraticChart_overComplex .x0)
    (bZeroIncidenceQuadraticChartPoint .x0 0)
    bZeroX0QuadChart_localization_not_formallySmooth U hU

theorem bZeroIncidenceGluedQuadratic_not_smooth :
    ¬ Smooth bZeroIncidenceGluedQuadraticOverComplex := by
  intro h
  exact bZeroIncidenceGluedQuadratic_not_smooth_near_slopeZero ⊤ trivial (by infer_instance)

/-- Consumer: the residual obstruction left by the R54 starting blocks, on the actual glued
schemes, at points lying over the original B-zero point. -/
theorem bZeroIncidenceResidualSingularity_consumer :
    bZeroIncidenceGluedToGlobal bZeroIncidenceGluedSlopeZeroPoint = bZeroGlobalPoint ∧
    (∀ U : BZeroIncidenceGluedFamily.Opens, bZeroIncidenceGluedSlopeZeroPoint ∈ U →
      ¬ Smooth (U.ι ≫ bZeroIncidenceGluedOverComplex)) ∧
    bZeroIncidenceGluedQuadraticToGlobal bZeroIncidenceGluedQuadraticSlopeZeroPoint =
      bZeroGlobalPoint ∧
    (∀ U : BZeroIncidenceGluedQuadraticFamily.Opens,
      bZeroIncidenceGluedQuadraticSlopeZeroPoint ∈ U →
        ¬ Smooth (U.ι ≫ bZeroIncidenceGluedQuadraticOverComplex)) :=
  ⟨bZeroIncidenceGluedSlopeZeroPoint_global, bZeroIncidenceGlued_not_smooth_near_slopeZero,
    bZeroIncidenceGluedQuadraticSlopeZeroPoint_global,
    bZeroIncidenceGluedQuadratic_not_smooth_near_slopeZero⟩

end
end E11Paper1.Chart4

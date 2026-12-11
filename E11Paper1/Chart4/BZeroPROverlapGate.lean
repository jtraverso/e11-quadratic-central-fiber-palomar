module

public import E11Paper1.Chart4.BZeroPROverlapComponents

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP: the complete bounded gate PR1–PR5

`bZeroResolvedPROverlap_completeGate` bundles, unconditionally (no hypotheses at all):

* **PR1** the actual quadratic PR overlap `BZeroQuadPROverlap` (pullback of
  `bZeroChart1QuadChartι .secondSlope` and `.thirdSlope`), its identification with the base change
  of the existing raw PR overlap, and the ALL-POINT image equivalences with `D(b_P)`, `D(h₂)`;
* **PR2** the WHOLE preimages `bZeroPRPreimageP`, `bZeroPRPreimageR` (genuine opens of the EXISTING
  resolved models, equal to the set-theoretic preimages of the overlap images), the ALL-POINT
  two-chart covers (with `U2`, `U3` factored through `U1`), and the explicit mutually inverse
  algebra comparisons `bZeroPRE1`, `bZeroPRE4` with every-coordinate identities;
* **PR3** the unconditional scheme isomorphism `bZeroPRIso` of the whole preimages, the ACTUAL
  pullback squares, open immersions, compatibility with the original quadratic overlap,
  `BZeroChart1QuadraticFamily`, `s`, the original `t`, `t = s²` and the global pencil;
* **PR4** exact transport of the literal fibre equations and of the component ideals (labels
  `exceptional ↔ Eac`, `rStrict ↔ Dc`, `vStrict ↔ Da`, other components units), smoothness and
  reduced literal fibres of the whole preimages inside the SAME existing models.

This is the cross-type `P`/`R` gate only; it is NOT T1-F.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- **BZERO-RESOLVED-PR-OVERLAP (PR1–PR4), unconditional.** -/
theorem bZeroResolvedPROverlap_completeGate :
    -- PR1: the actual quadratic overlap, its identification and its images (all points)
    (bZeroQuadPROverlapIsoBaseChange.hom ≫ pullback.fst _ _ =
        bZeroChart1QuadOverlapFst (c := .secondSlope) bZeroPRInclP) ∧
    (Set.range (pullback.fst (bZeroChart1QuadChartι .secondSlope)
        (bZeroChart1QuadChartι .thirdSlope)) =
      (PrimeSpectrum.basicOpen prQb : Set (PrimeSpectrum PRQuadP))) ∧
    (Set.range (pullback.snd (bZeroChart1QuadChartι .secondSlope)
        (bZeroChart1QuadChartι .thirdSlope)) =
      (PrimeSpectrum.basicOpen prQh : Set (PrimeSpectrum PRQuadR))) ∧
    (bZeroQuadPROverlapIsoP.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap PRQuadP PRQuadPLoc))) ∧
    (bZeroQuadPROverlapIsoR.hom ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap PRQuadR PRQuadRLoc))) ∧
    -- PR2: whole preimages are the preimages of the overlap images
    ((bZeroPRPreimageP : Set BZeroSecondSlopeResolved) =
      bZeroSSToQuadChart ⁻¹' Set.range
        (pullback.fst (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))) ∧
    ((bZeroPRPreimageR : Set BZeroThirdSlopeResolved) =
      bZeroResToQuadChart ⁻¹' Set.range
        (pullback.snd (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))) ∧
    -- PR2: the restricted charts and the all-point covers
    (Set.range bZeroPRjP1 = Set.range (bZeroSSι .u1) ∩ bZeroPRPreimageP) ∧
    (Set.range bZeroPRjP4 = Set.range (bZeroSSι .u4) ∩ bZeroPRPreimageP) ∧
    (Set.range bZeroPRjRw = Set.range (bZeroResι .w) ∩ bZeroPRPreimageR) ∧
    (Set.range bZeroPRjRs = Set.range (bZeroResι .s) ∩ bZeroPRPreimageR) ∧
    (∀ x ∈ bZeroPRPreimageP, x ∈ Set.range bZeroPRjP1 ∨ x ∈ Set.range bZeroPRjP4) ∧
    (∀ x ∈ bZeroPRPreimageR, x ∈ Set.range bZeroPRjRw ∨ x ∈ Set.range bZeroPRjRs) ∧
    (∀ y, bZeroSSι .u2 y ∈ bZeroPRPreimageP → bZeroSSι .u2 y ∈ Set.range (bZeroSSι .u1)) ∧
    (∀ y, bZeroSSι .u3 y ∈ bZeroPRPreimageP → bZeroSSι .u3 y ∈ Set.range (bZeroSSι .u1)) ∧
    -- PR2: explicit mutually inverse algebra comparisons, every coordinate
    ((fun k => bZeroPRE1 (pl1 k)) = ![rlw 0, rlw 2 * rlw 4, rinvw, rlw 3, rlw 1 * rlw 4] ∧
      (fun k => bZeroPRE1.symm (rlw k)) = ![pl1 0, pl1 4 * pl1 2, pl1 1 * pl1 2, pl1 3, pinv1]) ∧
    ((fun k => bZeroPRE4 (pl4 k)) = ![rls 0, rinvs, rls 3 * rls 4, rls 2, rls 1 * rls 4] ∧
      (fun k => bZeroPRE4.symm (rls k)) = ![pl4 0, pl4 4 * pl4 1, pl4 3, pl4 1 * pl4 2, pinv4]) ∧
    (bZeroPRE1 (pl1 2) * rlw 4 = 1 ∧ bZeroPRE4 (pl4 1) * rls 4 = 1) ∧
    -- PR2: every original coordinate (and `s`) is preserved by both comparisons
    (∀ z : PRQuadR,
      bZeroPRE1.symm (algebraMap _ PRRw (bZeroResFromQuad .w z)) = prLam1 (prTheta z)) ∧
    (∀ z : PRQuadR,
      bZeroPRE4.symm (algebraMap _ PRRs (bZeroResFromQuad .s z)) = prLam4 (prTheta z)) ∧
    -- PR3: the isomorphism on the two charts
    (opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub ≫ bZeroPRIso.hom =
      Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub) ∧
    (opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub ≫ bZeroPRIso.hom =
      Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub) ∧
    -- PR3: actual pullback squares and open immersions
    IsPullback bZeroPRWholePToOverlap bZeroPRPreimageP.ι
      (pullback.fst (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))
      bZeroSSToQuadChart ∧
    IsPullback bZeroPRWholeRToOverlap bZeroPRPreimageR.ι
      (pullback.snd (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))
      bZeroResToQuadChart ∧
    (IsOpenImmersion bZeroPRPreimageP.ι ∧ IsOpenImmersion bZeroPRPreimageR.ι) ∧
    -- PR3: compatibilities
    (bZeroPRIso.hom ≫ bZeroPRWholeRToOverlap = bZeroPRWholePToOverlap) ∧
    (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResToQuadFamily =
      bZeroPRPreimageP.ι ≫ bZeroSSToQuadFamily) ∧
    (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSParameter) ∧
    (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResOriginalParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSOriginalParameter) ∧
    (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResToGlobal =
      bZeroPRPreimageP.ι ≫ bZeroSSToGlobal) ∧
    (bZeroPRPreimageP.ι ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter) ∧
    (bZeroPRPreimageR.ι ≫ bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroPRPreimageR.ι ≫ bZeroResParameter ≫ bZeroIncidenceSquareParameter) ∧
    -- PR4: literal fibre and component ideals
    (bZeroPRE1 (algebraMap _ PRU1 (bZeroSSFiberEq .u1)) = algebraMap _ PRRw (bZeroResFiberEq .w)) ∧
    (bZeroPRE4 (algebraMap _ PRU4 (bZeroSSFiberEq .u4)) = algebraMap _ PRRs (bZeroResFiberEq .s)) ∧
    (∀ r, Ideal.map bZeroPRE1
        (Ideal.span {algebraMap _ PRU1 (bZeroSSComponentEq .u1 (bZeroPRComponentLabel r))}) =
      Ideal.span {algebraMap _ PRRw (bZeroResComponentEq .w r)}) ∧
    (∀ r, Ideal.map bZeroPRE4
        (Ideal.span {algebraMap _ PRU4 (bZeroSSComponentEq .u4 (bZeroPRComponentLabel r))}) =
      Ideal.span {algebraMap _ PRRs (bZeroResComponentEq .s r)}) ∧
    (∀ r ∉ Set.range bZeroPRComponentLabel,
      IsUnit (algebraMap _ PRU1 (bZeroSSComponentEq .u1 r)) ∧
        IsUnit (algebraMap _ PRU4 (bZeroSSComponentEq .u4 r))) ∧
    -- PR4: preserved smoothness / reduced literal fibres / SNC on the SAME models
    Smooth (bZeroPRPreimageP.ι ≫ bZeroSSStructureMap) ∧
    Smooth (bZeroPRPreimageR.ι ≫ bZeroResStructureMap) ∧
    IsReduced (pullback (bZeroPRPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) ∧
    IsReduced (pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ)) ∧
    (∀ c (p : Ideal (BZeroSSChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p) ∧
    (∀ side (p : Ideal (BZeroResChartRing side)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroResLabels side) (bZeroResComponentEq side) p) :=
  ⟨bZeroQuadPROverlapIsoBaseChange_fst, bZeroQuadPR_range_fst, bZeroQuadPR_range_snd,
    bZeroQuadPROverlapIsoP_fst, bZeroQuadPROverlapIsoR_snd, bZeroPRPreimageP_eq,
    bZeroPRPreimageR_eq, range_bZeroPRjP1, range_bZeroPRjP4, range_bZeroPRjRw, range_bZeroPRjRs,
    bZeroPRPreimageP_cover, bZeroPRPreimageR_cover, bZeroPR_u2_factor, bZeroPR_u3_factor,
    bZeroPRE1_coords, bZeroPRE4_coords, bZeroPR_slopes_reciprocal, bZeroPRE1_original,
    bZeroPRE4_original, bZeroPRToR_1, bZeroPRToR_4,
    bZeroPRWholeP_isPullback, bZeroPRWholeR_isPullback, bZeroPRWhole_openImmersions,
    bZeroPRIso_overlap, bZeroPRIso_quadFamily, bZeroPRIso_parameter,
    bZeroPRIso_originalParameter, bZeroPRIso_global, bZeroPRWholeP_literal_square,
    bZeroPRWholeR_literal_square, bZeroPRE1_fiberEq, bZeroPRE4_fiberEq, bZeroPRE1_componentIdeal,
    bZeroPRE4_componentIdeal, fun r hr => ⟨bZeroPR_u1_other_units r hr, bZeroPR_u4_other_units r hr⟩,
    bZeroPRWholeP_smooth, bZeroPRWholeR_smooth, bZeroPRWholePZeroFiber_isReduced,
    bZeroPRWholeRZeroFiber_isReduced, fun c p _ => bZeroSS_isStrictNormalCrossingsAt c p,
    fun side p _ => bZeroRes_isStrictNormalCrossingsAt side p⟩

/-! ## PR5: typed example consumers -/

/-- Consumer (first affine chart): on `U1[1/b] ≃ R_w[1/h₂]`, `w = a b` and `h₂ = 1/b`. -/
example : bZeroPRE1.symm (rlw 2) = pl1 1 * pl1 2 ∧ bZeroPRE1.symm (rlw 4) = pinv1 :=
  ⟨congrFun bZeroPRE1_coords.2 2, congrFun bZeroPRE1_coords.2 4⟩

/-- Consumer (second affine chart): on `U4[1/b] ≃ R_s[1/h₂]`, `v_R = b v`, `x3 = c`. -/
example : bZeroPRE4.symm (rls 3) = pl4 1 * pl4 2 ∧ bZeroPRE4.symm (rls 2) = pl4 3 :=
  ⟨congrFun bZeroPRE4_coords.2 3, congrFun bZeroPRE4_coords.2 2⟩

/-- Consumer (intersection of the two charts of `P'`): any cone over `U1[1/b] → P ← U4[1/b]`
(i.e. any point/family of the ACTUAL intersection) is sent to the same place in `R`. -/
example {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of PRU1)) (b : Z ⟶ Spec (CommRingCat.of PRU4))
    (h : a ≫ bZeroPRjP1 = b ≫ bZeroPRjP4) :
    a ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫ bZeroPRjRw =
      b ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫ bZeroPRjRs :=
  bZeroPR_hgP a b h

/-- Consumer (whole preimage): every point of the resolved `P` over the quadratic PR overlap lies
on one of the two comparison charts, and is sent by `bZeroPRIso` into the whole preimage `R'`. -/
example (x : BZeroSecondSlopeResolved) (hx : bZeroSSToQuadChart x ∈
    Set.range (pullback.fst (bZeroChart1QuadChartι .secondSlope)
      (bZeroChart1QuadChartι .thirdSlope))) :
    (x ∈ Set.range bZeroPRjP1 ∨ x ∈ Set.range bZeroPRjP4) ∧
      ∃ x' : BZeroPRWholeP, bZeroPRPreimageP.ι x' = x ∧
        bZeroPRPreimageR.ι (bZeroPRIso.hom x') ∈ bZeroPRPreimageR := by
  have hx' : x ∈ bZeroPRPreimageP := by
    rw [← SetLike.mem_coe, bZeroPRPreimageP_eq]; exact hx
  refine ⟨bZeroPRPreimageP_cover x hx', ?_⟩
  obtain ⟨x', rfl⟩ : x ∈ Set.range bZeroPRPreimageP.ι := by rwa [Scheme.Opens.range_ι]
  exact ⟨x', rfl, opens_ι_mem _ _⟩

/-- Consumer (compatibility): the comparison commutes with the map to the fixed global pencil
and hence with the original parameter `t = s²`. -/
example : bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResToGlobal ≫
      originalPencilGlobalFamilyParameter =
    bZeroPRPreimageP.ι ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [← bZeroPRWholeP_literal_square, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc bZeroPRIso.hom, bZeroPRIso_global, Category.assoc]

/-- Consumer (literal fibre): the literal `s = 0` fibres of the two whole preimages are
isomorphic via the comparison, and both are reduced. -/
example : Nonempty (pullback (bZeroPRPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ≅
      pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ)) ∧
    IsReduced (pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ)) :=
  ⟨⟨bZeroPRZeroFiberIso⟩, bZeroPRWholeRZeroFiber_isReduced⟩

end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroSPOverlapComponents

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP: the complete bounded gate SP1–SP5

`bZeroResolvedSPOverlap_completeGate` bundles, unconditionally (no hypotheses at all):

* **SP1** the actual quadratic S/P overlap `BZeroQuadSPOverlap` (pullback of the two EXISTING
  quadratic chart embeddings `bZeroChart1QuadChartι .sparse`, `.secondSlope`), its identification
  with the base change of the EXISTING raw reciprocal overlap `S[1/k] ≃ P[1/h]`, the ALL-POINT image
  equivalences with `D(k)` and `D(h)`, and the explicit ring maps `Θ : T_P → T_S[1/k]`,
  `Θ' : T_S → T_P[1/h]` (both literal first relations and both hypersurface relations are respected;
  `s` is the actual root, `Θ(s) = s`, `Θ'(s) = s`);
* **SP2** the WHOLE preimages `bZeroSPPreimageS ⊆ BZeroSparseResolved` and
  `bZeroSPPreimageP ⊆ BZeroSecondSlopeResolved` (genuine opens, equal to the set-theoretic preimages
  of the overlap images, ACTUAL pullback squares), the restricted comparison charts, the ALL-POINT
  four-piece covers (the charts `cA, m1, m2, m4` of `S` are factored through `cB`, `m3` by the actual
  intersections), the mutually inverse localization equivalences `spoE p` (every coordinate, both
  literal first relations, `k = 1/h`), and the preservation of every original coordinate and `s`;
* **SP3** the unconditional scheme isomorphism `bZeroSPIso : S' ≅ P'` and its compatibilities with
  the overlap, `BZeroChart1QuadraticFamily`, `s`, the original `t`, `t = s²` and the global pencil;
* **SP4** exact transport of the literal fibre equation and of every component ideal (label map
  `bZeroSPRayLabel`; the unused rays `A, AB, AC, AD` are units; every `P` component is a label),
  smoothness, reduced literal fibres and intrinsic SNC on the SAME existing models.

This is the cross-type `S`/`P` gate only; it is NOT T1-F.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Derived consumer facts -/

/-- **The slopes are reciprocal on every comparison chart**: `h ↦ 1/k`. -/
theorem bZeroSP_reciprocal (p : BZeroSPPiece) : spoE p (spoPl p 4) = spoAinv p := by
  rw [spoE_algebraMap, spoF_X]
  cases p <;> rfl

/-- `k · h = 1` on every comparison chart. -/
theorem bZeroSP_slopes_mul (p : BZeroSPPiece) :
    algebraMap _ (SPOS p) (spoA p) * spoE p (spoPl p 4) = 1 := by
  rw [bZeroSP_reciprocal]; exact spoA_mul_inv p

/-- **Every original coordinate and `s` is preserved (P side)**: the value on `U_P` of any element
`z` of the actual second-slope quadratic chart ring, transported by `spoE p`, equals the value on
`U_S` of its reciprocal substitute `Θ z ∈ T_S[1/k]`. -/
theorem bZeroSP_original_P (p : BZeroSPPiece) (z : SPQuadP) :
    spoE p (algebraMap _ (SPOP p) (bZeroSSFromQuad (spoP p) z)) = spoLamS p (spoTheta z) := by
  rw [spoE_algebraMap]
  exact (congrArg (fun φ => φ z) (spoLamS_theta p)).symm

/-- **Every original coordinate and `s` is preserved (S side).** -/
theorem bZeroSP_original_S (p : BZeroSPPiece) (z : SPQuadS) :
    (spoE p).symm (algebraMap _ (SPOS p) (bZeroSpFromQuad (spoS p) z)) =
      spoLamP p (spoTheta' z) := by
  rw [spoE_symm_algebraMap]
  exact (congrArg (fun φ => φ z) (spoLamP_theta' p)).symm

/-- **BZERO-RESOLVED-SP-OVERLAP (SP1–SP4), unconditional.** -/
theorem bZeroResolvedSPOverlap_completeGate :
    -- SP1: the actual quadratic overlap, identification with the raw base change, images
    (bZeroQuadSPOverlapIsoBaseChange.hom ≫ pullback.fst _ _ =
        bZeroChart1QuadOverlapFst (c := .sparse) (bZeroIncidenceOverlapInclusion .sparse)) ∧
    (Set.range (pullback.fst (bZeroChart1QuadChartι .sparse)
        (bZeroChart1QuadChartι .secondSlope)) =
      (PrimeSpectrum.basicOpen spQk : Set (PrimeSpectrum SPQuadS))) ∧
    (Set.range (pullback.snd (bZeroChart1QuadChartι .sparse)
        (bZeroChart1QuadChartι .secondSlope)) =
      (PrimeSpectrum.basicOpen spQh : Set (PrimeSpectrum SPQuadP))) ∧
    (bZeroQuadSPOverlapIsoS.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap SPQuadS SPQuadSLoc))) ∧
    (bZeroQuadSPOverlapIsoS.hom ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom spoTheta.toRingHom)) ∧
    (bZeroQuadSPOverlapIsoP.hom ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap SPQuadP SPQuadPLoc))) ∧
    (bZeroQuadSPOverlapIsoP.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom spoTheta'.toRingHom)) ∧
    (spoTheta (AdjoinRoot.root _) = algebraMap SPQuadS SPQuadSLoc (AdjoinRoot.root _) ∧
      spoTheta' (AdjoinRoot.root _) = algebraMap SPQuadP SPQuadPLoc (AdjoinRoot.root _)) ∧
    -- SP2: whole preimages are the preimages of the overlap images; actual pullback squares
    ((bZeroSPPreimageS : Set BZeroSparseResolved) =
      bZeroSpToQuadChart ⁻¹' Set.range
        (pullback.fst (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))) ∧
    ((bZeroSPPreimageP : Set BZeroSecondSlopeResolved) =
      bZeroSSToQuadChart ⁻¹' Set.range
        (pullback.snd (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))) ∧
    IsPullback bZeroSPWholeSToOverlap bZeroSPPreimageS.ι
      (pullback.fst (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))
      bZeroSpToQuadChart ∧
    IsPullback bZeroSPWholePToOverlap bZeroSPPreimageP.ι
      (pullback.snd (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))
      bZeroSSToQuadChart ∧
    (IsOpenImmersion bZeroSPPreimageS.ι ∧ IsOpenImmersion bZeroSPPreimageP.ι) ∧
    -- SP2: restricted comparison charts and ALL-POINT covers
    (∀ p, Set.range (bZeroSPjS p) = Set.range (bZeroSpι (spoS p)) ∩ bZeroSPPreimageS) ∧
    (∀ p, Set.range (bZeroSPjP p) = Set.range (bZeroSSι (spoP p)) ∩ bZeroSPPreimageP) ∧
    (∀ x ∈ bZeroSPPreimageS, ∃ p, x ∈ Set.range (bZeroSPjS p)) ∧
    (∀ x ∈ bZeroSPPreimageP, ∃ p, x ∈ Set.range (bZeroSPjP p)) ∧
    (∀ y, bZeroSpι .cA y ∈ bZeroSPPreimageS → bZeroSpι .cA y ∈ Set.range (bZeroSpι .cB)) ∧
    (∀ y, bZeroSpι .m1 y ∈ bZeroSPPreimageS → bZeroSpι .m1 y ∈ Set.range (bZeroSpι .m3)) ∧
    (∀ y, bZeroSpι .m2 y ∈ bZeroSPPreimageS → bZeroSpι .m2 y ∈ Set.range (bZeroSpι .m3)) ∧
    (∀ y, bZeroSpι .m4 y ∈ bZeroSPPreimageS → bZeroSpι .m4 y ∈ Set.range (bZeroSpι .m3)) ∧
    -- SP2: the explicit chart maps respect both literal first relations; mutually inverse
    (∀ p, aeval (spoFVals p) (bZeroSSRelation (spoP p)) = 0) ∧
    (∀ p, aeval (spoGVals p) (bZeroSpRelation (spoS p)) = 0) ∧
    (∀ p, (spoE p).toAlgHom.comp (IsScalarTower.toAlgHom ℂ _ _) = spoF p) ∧
    (∀ p, (spoE p).symm.toAlgHom.comp (IsScalarTower.toAlgHom ℂ _ _) = spoG p) ∧
    (∀ p k, spoE p (spoPl p k) = spoFVals p k) ∧
    (∀ p k, (spoE p).symm (spoSl p k) = spoGVals p k) ∧
    (∀ p, algebraMap _ (SPOS p) (spoA p) * spoE p (spoPl p 4) = 1) ∧
    (∀ p, (spoF p).comp (bZeroSSFromSubst (spoP p)) = spoRawPS p) ∧
    (∀ p, (spoG p).comp (bZeroSpFromSubst (spoS p)) = spoRawSP p) ∧
    -- SP2: every original coordinate and `s` is preserved
    (∀ p (z : SPQuadP),
      spoE p (algebraMap _ (SPOP p) (bZeroSSFromQuad (spoP p) z)) = spoLamS p (spoTheta z)) ∧
    (∀ p (z : SPQuadS),
      (spoE p).symm (algebraMap _ (SPOS p) (bZeroSpFromQuad (spoS p) z)) =
        spoLamP p (spoTheta' z)) ∧
    -- SP3: the isomorphism on the comparison charts
    (∀ p, opensLift bZeroSPPreimageS (bZeroSPjS p) (bZeroSPjS_sub p) ≫ bZeroSPIso.hom =
      bZeroSPgS p) ∧
    (∀ p, opensLift bZeroSPPreimageP (bZeroSPjP p) (bZeroSPjP_sub p) ≫ bZeroSPIso.inv =
      bZeroSPgP p) ∧
    -- SP3: compatibilities
    (bZeroSPIso.hom ≫ bZeroSPWholePToOverlap = bZeroSPWholeSToOverlap) ∧
    (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSToQuadFamily =
      bZeroSPPreimageS.ι ≫ bZeroSpToQuadFamily) ∧
    (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpParameter) ∧
    (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSOriginalParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpOriginalParameter) ∧
    (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSToGlobal =
      bZeroSPPreimageS.ι ≫ bZeroSpToGlobal) ∧
    (bZeroSPPreimageS.ι ≫ bZeroSpToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpParameter ≫ bZeroIncidenceSquareParameter) ∧
    (bZeroSPPreimageP.ι ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSPPreimageP.ι ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter) ∧
    -- SP4: literal fibre and component ideals
    (∀ p, (spoE p).symm (algebraMap _ (SPOS p) (bZeroSpFiberEq (spoS p))) =
      algebraMap _ (SPOP p) (bZeroSSFiberEq (spoP p))) ∧
    (∀ p r c, bZeroSPRayLabel r = some c →
      Ideal.map (spoE p).symm
          (Ideal.span {algebraMap _ (SPOS p) (bZeroSpComponentEq (spoS p) r)}) =
        Ideal.span {algebraMap _ (SPOP p) (bZeroSSComponentEq (spoP p) c)}) ∧
    (∀ p r, bZeroSPRayLabel r = none →
      IsUnit (algebraMap _ (SPOS p) (bZeroSpComponentEq (spoS p) r))) ∧
    (∀ c, ∃ r, bZeroSPRayLabel r = some c) ∧
    -- SP4: smoothness / reduced literal fibres / SNC on the SAME models
    Smooth (bZeroSPPreimageS.ι ≫ bZeroSpStructureMap) ∧
    Smooth (bZeroSPPreimageP.ι ≫ bZeroSSStructureMap) ∧
    IsReduced (pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ)) ∧
    IsReduced (pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) ∧
    (∀ c (p : Ideal (BZeroSpChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSpLabels c) (bZeroSpComponentEq c) p) ∧
    (∀ c (p : Ideal (BZeroSSChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p) :=
  ⟨bZeroQuadSPOverlapIsoBaseChange_fst, bZeroQuadSP_range_fst, bZeroQuadSP_range_snd,
    bZeroQuadSPOverlapIsoS_fst, bZeroQuadSPOverlapIsoS_snd, bZeroQuadSPOverlapIsoP_snd,
    bZeroQuadSPOverlapIsoP_fst, ⟨spoTheta_root_eq, spoTheta'_root_eq⟩,
    bZeroSPPreimageS_eq, bZeroSPPreimageP_eq, bZeroSPWholeS_isPullback, bZeroSPWholeP_isPullback,
    bZeroSPWhole_openImmersions, range_bZeroSPjS, range_bZeroSPjP, bZeroSPPreimageS_cover,
    bZeroSPPreimageP_cover,
    fun y hy => bZeroSp_factor .cA .cB y hy spo_factor_cA,
    fun y hy => bZeroSp_factor .m1 .m3 y hy spo_factor_m1,
    fun y hy => bZeroSp_factor .m2 .m3 y hy spo_factor_m2,
    fun y hy => bZeroSp_factor .m4 .m3 y hy spo_factor_m4,
    spoF_rel, spoG_rel,
    fun p => AlgHom.ext fun x => spoE_algebraMap p x,
    fun p => AlgHom.ext fun x => spoE_symm_algebraMap p x,
    fun p k => by rw [spoE_algebraMap, spoF_X],
    spoSymm_X, bZeroSP_slopes_mul, spoF_fromSubst, spoG_fromSubst,
    bZeroSP_original_P, bZeroSP_original_S, bZeroSPIso_piece, bZeroSPIso_inv_piece,
    bZeroSPIso_overlap, bZeroSPIso_quadFamily, bZeroSPIso_parameter,
    bZeroSPIso_originalParameter, bZeroSPIso_global, bZeroSPWholeS_literal_square,
    bZeroSPWholeP_literal_square, bZeroSP_fiberEq, bZeroSP_componentIdeal, bZeroSP_unused_units,
    bZeroSPRayLabel_surjective, bZeroSPWholeS_smooth, bZeroSPWholeP_smooth,
    bZeroSPWholeSZeroFiber_isReduced, bZeroSPWholePZeroFiber_isReduced,
    fun c p _ => bZeroSp_isStrictNormalCrossingsAt c p,
    fun c p _ => bZeroSS_isStrictNormalCrossingsAt c p⟩

/-! ## SP5: typed example consumers -/

/-- Consumer (chart comparison `p1 : cD[1/a] ≃ U1[1/h]`): `b_P ↦ y4`, `a_P ↦ y2 y3`, `h ↦ 1/a`. -/
example : spoE .p1 (spoPl .p1 1) = spoSl .p1 4 ∧
    spoE .p1 (spoPl .p1 2) = spoSl .p1 2 * spoSl .p1 3 ∧ spoE .p1 (spoPl .p1 4) = spoAinv .p1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [spoE_algebraMap, spoF_X] <;> rfl

/-- Consumer (chart comparison `p3 : m3[1/a] ≃ U3[1/h]`, the central cone): the sparse
coordinates in terms of `U3`. -/
example : (spoE .p3).symm (spoSl .p3 1) = spoHinv .p3 ∧
    (spoE .p3).symm (spoSl .p3 4) = spoPl .p3 1 * spoPl .p3 4 := by
  refine ⟨?_, ?_⟩ <;> rw [spoSymm_X] <;> rfl

/-- Consumer (labels): on the comparison `p2 : cB[1/a] ≃ U2[1/h]` the strict transform `B`
corresponds to `Db`, and the exceptional `AB` (dividing `a`) is a unit. -/
example : Ideal.map (spoE .p2).symm
      (Ideal.span {algebraMap _ (SPOS .p2) (bZeroSpComponentEq (spoS .p2) .B)}) =
      Ideal.span {algebraMap _ (SPOP .p2) (bZeroSSComponentEq (spoP .p2) .Db)} ∧
    IsUnit (algebraMap _ (SPOS .p2) (bZeroSpComponentEq (spoS .p2) .AB)) :=
  ⟨bZeroSP_componentIdeal .p2 .B .Db rfl, bZeroSP_unused_units .p2 .AB rfl⟩

/-- Consumer (intersection of two comparison charts of `S'`): any cone over
`cD[1/a] → S ← m3[1/a]` (any point/family of the ACTUAL intersection) is sent to the same place
in `P`. -/
example {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of (SPOS .p1)))
    (b : Z ⟶ Spec (CommRingCat.of (SPOS .p3))) (h : a ≫ bZeroSPjS .p1 = b ≫ bZeroSPjS .p3) :
    a ≫ Spec.map (CommRingCat.ofHom (spoF .p1).toRingHom) ≫ bZeroSSι (spoP .p1) =
      b ≫ Spec.map (CommRingCat.ofHom (spoF .p3).toRingHom) ≫ bZeroSSι (spoP .p3) :=
  bZeroSP_hgS .p1 .p3 a b h

/-- Consumer (intersection of two comparison charts of `P'`). -/
example {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of (SPOP .p2)))
    (b : Z ⟶ Spec (CommRingCat.of (SPOP .p4))) (h : a ≫ bZeroSPjP .p2 = b ≫ bZeroSPjP .p4) :
    a ≫ Spec.map (CommRingCat.ofHom (spoG .p2).toRingHom) ≫ bZeroSpι (spoS .p2) =
      b ≫ Spec.map (CommRingCat.ofHom (spoG .p4).toRingHom) ≫ bZeroSpι (spoS .p4) :=
  bZeroSP_hgP .p2 .p4 a b h

/-- Consumer (whole preimage): every point of the resolved `S` over the quadratic S/P overlap
(including points on the charts `cA, m1, m2, m4`) lies on a comparison chart, and is sent by
`bZeroSPIso` into the whole preimage `P'`. -/
example (x : BZeroSparseResolved) (hx : bZeroSpToQuadChart x ∈
    Set.range (pullback.fst (bZeroChart1QuadChartι .sparse)
      (bZeroChart1QuadChartι .secondSlope))) :
    (∃ p, x ∈ Set.range (bZeroSPjS p)) ∧
      ∃ x' : BZeroSPWholeS, bZeroSPPreimageS.ι x' = x ∧
        bZeroSPPreimageP.ι (bZeroSPIso.hom x') ∈ bZeroSPPreimageP := by
  have hx' : x ∈ bZeroSPPreimageS := by
    rw [← SetLike.mem_coe, bZeroSPPreimageS_eq]; exact hx
  refine ⟨bZeroSPPreimageS_cover x hx', ?_⟩
  obtain ⟨x', rfl⟩ : x ∈ Set.range bZeroSPPreimageS.ι := by rwa [Scheme.Opens.range_ι]
  exact ⟨x', rfl, opens_ι_mem _ _⟩

/-- Consumer (parameters): the comparison commutes with the map to the fixed global pencil and
hence with the original parameter `t = s²`. -/
example : bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSToGlobal ≫
      originalPencilGlobalFamilyParameter =
    bZeroSPPreimageS.ι ≫ bZeroSpParameter ≫ bZeroIncidenceSquareParameter := by
  rw [← bZeroSPWholeS_literal_square, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc bZeroSPIso.hom, bZeroSPIso_global, Category.assoc]

/-- Consumer (literal zero fibre): the literal `s = 0` fibres of the two whole preimages are
isomorphic via the comparison, and both are reduced. -/
example : Nonempty (pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ) ≅
      pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) ∧
    IsReduced (pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ)) ∧
    IsReduced (pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) :=
  ⟨⟨bZeroSPZeroFiberIso⟩, bZeroSPWholeSZeroFiber_isReduced, bZeroSPWholePZeroFiber_isReduced⟩

end
end E11Paper1.Chart4

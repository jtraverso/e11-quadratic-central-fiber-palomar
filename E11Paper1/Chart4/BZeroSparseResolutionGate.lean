module

public import E11Paper1.Chart4.BZeroSparseResolutionBlowup

@[expose] public section

/-!
# BZERO-SPARSE-QUADRATIC-RESOLUTION, part 5 (S5): the unconditional consumer

`BZeroSparseResolutionGateStatement` bundles the S1–S4 criteria for the eight-chart resolution
`BZeroSparseResolved` of the ACTUAL sparse quadratic chart `BZeroChart1QuadChart .sparse`
(`BZeroChart1QuadChartRing .sparse = A_S[s]/(s² - t)`, identified with
`ℂ[x0,x1,x2,x3,s,k]/(x0 - B·k, k x1 x2 x3 + s²)` by `bZeroQuadSubstEquiv`), and
`bZeroSparseResolutionGate` proves it with NO hypotheses.

This is the bounded sparse gate only.  It is NOT global T1-F: the verdict stays
ROOT_T1F_OPEN (18 original roots, 3 closed, 15 pending; FULL_PAPER1_COMPLETE = false).
Neither separatedness of the glued scheme, nor a global `Proj (Rees)` identification, nor the
universal property of the blowup is claimed here.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- **The S1–S4 criteria of the gate BZERO-SPARSE-QUADRATIC-RESOLUTION**, stated on the actual
objects (no free hypotheses, no `True` placeholders). -/
structure BZeroSparseResolutionGateStatement : Prop where
  /-- S1: on every chart the relation is the LITERAL image `x0 - B(x0,b,c,d)·a` of the first
  relation `x0 - B·k`. -/
  s1_relation : ∀ c, bZeroSpRelation c = X 0 - spB (X 0) (bZeroSpSubst c 1) (bZeroSpSubst c 2)
    (bZeroSpSubst c 3) * bZeroSpSubst c 5
  /-- S1: the actual maps from the SAME sparse AdjoinRoot chart retain every original coordinate,
  with the original `t` going to `s²`. -/
  s1_coords : ∀ c (k : Fin 6), bZeroSpFromQuad c (AdjoinRoot.of _ (chartX k)) =
    Ideal.Quotient.mk _ (if k = 4 then bZeroSpSubst c 4 ^ 2 else bZeroSpSubst c k)
  /-- S1: the new parameter `s` is `y1 y2 y3 y4` on every chart. -/
  s1_root : ∀ c, bZeroSpFromQuad c (AdjoinRoot.root _) = spX 1 * spX 2 * spX 3 * spX 4
  /-- S1: on the deepest locus `k = x1 = x2 = x3 = 0` the first relation forces `x0 = 0`, `B = 1`. -/
  s1_deepest_locus : ∀ ρ : BZeroSparseSubstRing →ₐ[ℂ] ℂ, ρ (chartX 5) = 0 → ρ (chartX 1) = 0 →
    ρ (chartX 2) = 0 → ρ (chartX 3) = 0 → ρ (chartX 0) = 0 ∧
      aeval (fun k => ρ (chartX k))
        (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4 :
          BZeroIncidenceAmbient) = 1
  /-- S1: the deepest point is the image of the origin of EVERY chart. -/
  s1_deepest_covered : ∀ c, (bZeroSpOrigin c).comp (bZeroSpFromSubst c) = bZeroSparseDeepestPoint
  /-- S2: the eight whole charts are open immersions into ONE glued scheme ... -/
  s2_openImmersion : ∀ c, IsOpenImmersion (bZeroSpι c)
  /-- ... jointly covering every point. -/
  s2_cover : ∀ x : BZeroSparseResolved, ∃ c y, bZeroSpι c y = x
  /-- S2: every ordered overlap is the actual intersection. -/
  s2_overlap : ∀ i j, IsPullback (bZeroSpOverlapIncl i j)
    (bZeroSpTransition i j ≫ bZeroSpOverlapIncl j i) (bZeroSpι i) (bZeroSpι j)
  /-- S2: reciprocal transitions. -/
  s2_reciprocal : ∀ i j, bZeroSpTransition i j ≫ bZeroSpTransition j i = 𝟙 _
  /-- S2: the triple cocycle. -/
  s2_cocycle : ∀ i j k,
    bZeroSpGlueInput.t' i j k ≫ bZeroSpGlueInput.t' j k i ≫ bZeroSpGlueInput.t' k i j = 𝟙 _
  /-- S3: the resolution map restricts on each chart to `Spec` of the actual chart map. -/
  s3_chart : ∀ c, bZeroSpι c ≫ bZeroSpToQuadChart =
    Spec.map (CommRingCat.ofHom (bZeroSpFromQuad c).toRingHom)
  /-- S3: surjective onto EVERY point of the sparse quadratic chart. -/
  s3_surjective : Surjective bZeroSpToQuadChart
  /-- S3: the full original parameter is `t = s²` through the ORIGINAL global family. -/
  s3_literal_square : bZeroSpToGlobal ≫ originalPencilGlobalFamilyParameter =
    bZeroSpParameter ≫ bZeroIncidenceSquareParameter
  /-- S3: every chart is injectively embedded in `K = S[1/(k x1 x2 s)]` with image EXACTLY the
  explicit affine strict-transform algebra `S[y1, …, y4]` ... -/
  s3_blowup : ∀ c, Function.Injective (spPhi c) ∧ (spPhi c).range = bZeroSpBlowupAlgebra c
  /-- ... compatibly with the maps from `S`. -/
  s3_blowup_compat : ∀ c (y : BZeroSparseSubstRing),
    (bZeroSpBlowupEquiv c (bZeroSpFromSubst c y) : BZeroSpTorusRing) =
      algebraMap BZeroSparseSubstRing BZeroSpTorusRing y
  /-- S4: the glued scheme is smooth over `ℂ`. -/
  s4_smooth : Smooth bZeroSpStructureMap
  /-- S4: the eight chart fibres `U_c ⧸ (s)` are open in the literal fibre and cover it. -/
  s4_fiber_open : ∀ c, IsOpenImmersion (bZeroSpZeroFiberι c)
  s4_fiber_cover : ∀ z : BZeroSpZeroFiber, ∃ c y, bZeroSpZeroFiberι c y = z
  /-- S4: the literal fibre is reduced. -/
  s4_fiber_reduced : AlgebraicGeometry.IsReduced BZeroSpZeroFiber
  /-- S4: the fibre equation is the product of the four labelled components (multiplicity one) ... -/
  s4_fiber_prod : ∀ c, ∏ r ∈ bZeroSpLabels c, bZeroSpComponentEq c r = bZeroSpFiberEq c
  /-- ... and the fibre ideal is the intersection of the four component ideals. -/
  s4_fiber_inf : ∀ c, Ideal.span {(spX 1 : BZeroSpChartRing c)} ⊓ Ideal.span {spX 2} ⊓
    Ideal.span {spX 3} ⊓ Ideal.span {spX 4} = Ideal.span {bZeroSpFiberEq c}
  /-- S4: intrinsic strict normal crossings at EVERY prime of EVERY chart. -/
  s4_snc : ∀ c (p : Ideal (BZeroSpChartRing c)) [p.IsPrime],
    IsStrictNormalCrossingsAt (bZeroSpLabels c) (bZeroSpComponentEq c) p
  /-- S4: smooth strata. -/
  s4_strata_smooth : ∀ c (S : Finset BZeroSpRay), S ⊆ bZeroSpLabels c →
    Algebra.Smooth ℂ (BZeroSpChartRing c ⧸ (S.sup fun r => Ideal.span {bZeroSpComponentEq c r}))
  /-- S4: exact dimension drops. -/
  s4_dimDrop : ∀ c (S : Finset BZeroSpRay), S ⊆ bZeroSpLabels c →
    ∀ (q : Ideal (BZeroSpChartRing c)) [q.IsPrime],
      (S.sup fun r => Ideal.span {bZeroSpComponentEq c r}) ≤ q →
      @ringKrullDim _ (Ideal.Quotient.commSemiring
          ((S.sup fun r => Ideal.span {bZeroSpComponentEq c r}).map
            (algebraMap _ (Localization.AtPrime q)))) + S.card =
        ringKrullDim (Localization.AtPrime q)
  /-- S4: component ideals are transported along every overlap. -/
  s4_transport : ∀ i j r, r ∈ bZeroSpLabels i → r ∈ bZeroSpLabels j →
    (Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing j) (Localization.Away (spG j i))
      (bZeroSpComponentEq j r)))).map (bZeroSpGlueInput.tau i j) =
      Ideal.span (Set.singleton (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))
        (bZeroSpComponentEq i r)))
  /-- S4: a component absent from `j` is a unit on `U_i ∩ U_j`. -/
  s4_absent : ∀ i j r, r ∈ bZeroSpLabels i → r ∉ bZeroSpLabels j →
    IsUnit (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j)) (bZeroSpComponentEq i r))

/-- **S5: the unconditional consumer of BZERO-SPARSE-QUADRATIC-RESOLUTION.** -/
theorem bZeroSparseResolutionGate : BZeroSparseResolutionGateStatement where
  s1_relation := bZeroSpRelation_eq
  s1_coords := bZeroSpFromQuad_of
  s1_root := bZeroSpFromQuad_root
  s1_deepest_locus ρ hk h1 h2 h3 := bZeroSparse_deepest_locus ρ hk h1 h2 h3
  s1_deepest_covered := bZeroSpOrigin_over_deepest
  s2_openImmersion _ := inferInstance
  s2_cover := bZeroSp_chart_cover
  s2_overlap := bZeroSp_overlap_isPullback
  s2_reciprocal := bZeroSp_transition_reciprocal
  s2_cocycle := bZeroSp_cocycle
  s3_chart := bZeroSpι_toQuadChart
  s3_surjective := bZeroSpToQuadChart_surjective
  s3_literal_square := bZeroSp_literal_square
  s3_blowup c := ⟨spPhi_injective c, spPhi_range c⟩
  s3_blowup_compat := bZeroSpBlowupEquiv_compat
  s4_smooth := bZeroSparseResolved_smooth
  s4_fiber_open _ := inferInstance
  s4_fiber_cover := bZeroSpZeroFiber_cover
  s4_fiber_reduced := bZeroSpZeroFiber_isReduced
  s4_fiber_prod := bZeroSp_labels_prod
  s4_fiber_inf := bZeroSpFiber_inf
  s4_snc c p _ := bZeroSp_isStrictNormalCrossingsAt c p
  s4_strata_smooth := bZeroSp_stratum_smooth
  s4_dimDrop c S hS q _ hq := bZeroSp_stratum_dimDrop c S hS q hq
  s4_transport := bZeroSp_component_transport
  s4_absent := bZeroSp_component_absent

/-! ## Typed examples -/

/-- Every point of the actual sparse quadratic chart (in particular every point over the deepest
locus) has a preimage in the resolved scheme. -/
example (y : BZeroChart1QuadChart .sparse) : ∃ x : BZeroSparseResolved, bZeroSpToQuadChart x = y :=
  bZeroSpToQuadChart_surjective_points y

/-- The middle-octahedron chart `m1` is smooth and strictly SNC at every prime, including the
origin over the deepest point. -/
example (p : Ideal (BZeroSpChartRing .m1)) [p.IsPrime] :
    Algebra.Smooth ℂ (BZeroSpChartRing .m1) ∧
      IsStrictNormalCrossingsAt (bZeroSpLabels .m1) (bZeroSpComponentEq .m1) p :=
  ⟨bZeroSpChart_smooth _, bZeroSparseResolutionGate.s4_snc _ p⟩

/-- The corner chart `cA`: explicit substitution `(x0,x1,x2,x3,s,k) = (y0, y2, y3, -y4,
y1y2y3y4, y1²y2y3y4)`. -/
example : bZeroSpSubst .cA = ![X 0, X 2, X 3, -X 4, X 1 * X 2 * X 3 * X 4,
    X 1 ^ 2 * X 2 * X 3 * X 4] :=
  bZeroSpSubst_explicit.1

/-- The corner chart `cA` is the `s`-chart `S[k/s]` of the blow-up of `(k, s)`. -/
example : bZeroSpBlowupAlgebra .cA = Algebra.adjoin ℂ
    (Set.range (algebraMap BZeroSparseSubstRing BZeroSpTorusRing) ∪
      Set.range ![spFrac spSk spSs spDvd_s, spK 1, spK 2, -spK 3]) :=
  rfl

/-- The deepest point really is a point: `x0 = 0` and `B = 1` there, and it is the image of the
origin of the chart `m3`. -/
example : (bZeroSpOrigin .m3).comp (bZeroSpFromSubst .m3) = bZeroSparseDeepestPoint :=
  bZeroSparseResolutionGate.s1_deepest_covered _

/-- The cross-chart overlap between the two non-adjacent corner charts `cA` and `cD` is an actual
intersection (pullback), with no star-gluing hand check. -/
example : IsPullback (bZeroSpOverlapIncl .cA .cD)
    (bZeroSpTransition .cA .cD ≫ bZeroSpOverlapIncl .cD .cA) (bZeroSpι .cA) (bZeroSpι .cD) :=
  bZeroSparseResolutionGate.s2_overlap _ _

end
end E11Paper1.Chart4

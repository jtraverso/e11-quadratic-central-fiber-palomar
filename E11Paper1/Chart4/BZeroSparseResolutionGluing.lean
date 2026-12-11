module

public import E11Paper1.Chart4.BZeroSparseResolutionTorus

@[expose] public section

/-!
# BZERO-SPARSE-QUADRATIC-RESOLUTION, part 3 (S2, S3): ONE glued scheme, maps, all-point surjectivity

* For every ORDERED pair of the eight charts, the overlap is the principal open
  `U_i[1/g i j]`, `g i j = ∏ {y_l : ray l of i is not a ray of j}`; its image in the torus ring is
  `Λ(common rays)` (`bZeroSp_pair`), and for every triple the image of `U_i[1/(g i j g i k)]` is
  `Λ(rays common to i, j, k)` (`bZeroSp_triple`).  Hence the GENUINE `Scheme.GlueData` of the
  generic tool `KGlueInput.glueData` applies: all 64 ordered overlaps, all 512 triple pullbacks and
  the triple cocycle are part of the data (no star gluing, no hand checks).
* ONE resolved scheme `BZeroSparseResolved`, eight actual open immersions of the whole unlocalized
  charts, joint all-point cover, and every overlap is the actual intersection (pullback square).
* The morphism to the SAME actual sparse chart `BZeroChart1QuadChart .sparse`, hence to
  `BZeroChart1QuadraticFamily`, to the R54 patch and to `OriginalPencilGlobalFamily`; the new
  parameter `s = y1 y2 y3 y4`, the full original `t = s²`, the original coordinates on each chart.
* Surjectivity onto ALL scheme points of the sparse chart (including the deepest locus), by lifting
  every prime.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Overlap elements and the pair / triple image conditions -/

/-- The coordinates of chart `i` whose ray is NOT a ray of chart `j`. -/
def spOut (i j : BZeroSpChart) : Finset (Fin 4) :=
  Finset.univ.filter fun l => ∀ l', spChartRay j l' ≠ spChartRay i l

/-- **The overlap element** `g i j = ∏_{l ∈ spOut i j} y_{l+1}`: `U_i ∩ U_j = U_i[1/g i j]`. -/
def spG (i j : BZeroSpChart) : BZeroSpChartRing i := spH i (spOut i j)

theorem spOut_self (i : BZeroSpChart) : spOut i i = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun l _ h => h l rfl

theorem spG_self (i : BZeroSpChart) : spG i i = 1 := by
  rw [spG, spOut_self, spH, Finset.prod_empty]

/-- The rays common to three charts. -/
def spCommon3 (i j k : BZeroSpChart) : Set (Fin 4 → ℤ) :=
  {n | ∃ r, (∃ l, spChartRay i l = r) ∧ (∃ l, spChartRay j l = r) ∧ (∃ l, spChartRay k l = r) ∧
    spRayVec r = n}

theorem spRaysOff_out_union (i j k : BZeroSpChart) :
    spRaysOff i (spOut i j ∪ spOut i k) = spCommon3 i j k := by
  ext n
  simp only [spRaysOff, spOut, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_forall, not_not, spCommon3, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩, rfl⟩
    exact ⟨_, ⟨l, rfl⟩, ⟨l1, h1⟩, ⟨l2, h2⟩, rfl⟩
  · rintro ⟨r, ⟨l, rfl⟩, ⟨l1, h1⟩, ⟨l2, h2⟩, rfl⟩
    exact ⟨l, ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩, rfl⟩

theorem spRaysOff_out (i j : BZeroSpChart) : spRaysOff i (spOut i j) = spCommon3 i j j := by
  rw [← spRaysOff_out_union, Finset.union_self]

theorem spCommon3_perm (i j k : BZeroSpChart) : spCommon3 i j k = spCommon3 j k i := by
  ext n; simp only [spCommon3, Set.mem_setOf_eq]
  constructor <;> rintro ⟨r, h1, h2, h3, h4⟩ <;> exact ⟨r, by tauto⟩

theorem spCommon3_swap (i j : BZeroSpChart) : spCommon3 i j j = spCommon3 j i i := by
  ext n; simp only [spCommon3, Set.mem_setOf_eq]
  constructor <;> rintro ⟨r, h1, h2, h3, h4⟩ <;> exact ⟨r, h2, h1, h1, h4⟩

theorem spG_unit (i j : BZeroSpChart) : IsUnit ((spPhi i).toRingHom (spG i j)) :=
  spPhi_spH_isUnit i _

theorem spLoc_range_coe (i : BZeroSpChart) (L : Finset (Fin 4))
    (hu : IsUnit ((spPhi i).toRingHom (spH i L))) :
    ((kLoc (spPhi i).toRingHom (spH i L) hu).range : Set BZeroSpTorusRing) =
      (spLam (spRaysOff i L) : Set BZeroSpTorusRing) := by
  change Set.range _ = _
  rw [range_kLoc_eq, spSat_eq_lam]

/-- **Pair condition**: the images of `U_i[1/g i j]` and `U_j[1/g j i]` in `K` coincide (both are
`Λ(common rays)`). -/
theorem bZeroSp_pair (i j : BZeroSpChart) :
    (kLoc (spPhi i).toRingHom (spG i j) (spG_unit i j)).range =
      (kLoc (spPhi j).toRingHom (spG j i) (spG_unit j i)).range := by
  apply SetLike.coe_injective
  have h1 := spLoc_range_coe i (spOut i j) (spG_unit i j)
  have h2 := spLoc_range_coe j (spOut j i) (spG_unit j i)
  rw [spRaysOff_out] at h1 h2
  rw [spCommon3_swap] at h1
  exact h1.trans h2.symm

theorem spH_union_dvd (i : BZeroSpChart) (L L' : Finset (Fin 4)) :
    spH i (L ∪ L') ∣ spH i L * spH i L' := by
  classical
  refine ⟨spH i (L ∩ L'), ?_⟩
  rw [spH, spH, spH, spH, Finset.prod_union_inter]

theorem spH_mul_dvd (i : BZeroSpChart) (L L' : Finset (Fin 4)) :
    spH i L * spH i L' ∣ spH i (L ∪ L') ^ 2 := by
  classical
  rw [pow_two]
  exact mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)

theorem spTriple_range (i j k : BZeroSpChart) (hu : IsUnit ((spPhi i).toRingHom (spG i j * spG i k))) :
    ((kLoc (spPhi i).toRingHom (spG i j * spG i k) hu).range : Set BZeroSpTorusRing) =
      (spLam (spCommon3 i j k) : Set BZeroSpTorusRing) := by
  rw [kLoc_range_eq_of_dvd _ hu (spPhi_spH_isUnit i (spOut i j ∪ spOut i k)) 2 1
    (spH_mul_dvd i _ _) (by rw [pow_one]; exact spH_union_dvd i _ _), spLoc_range_coe,
    spRaysOff_out_union]

/-- **Triple condition**: the images of `U_i[1/(g i j g i k)]` and `U_j[1/(g j k g j i)]` in `K`
coincide (both are `Λ(rays common to i, j, k)`). -/
theorem bZeroSp_triple (i j k : BZeroSpChart) :
    (kLoc (spPhi i).toRingHom (spG i j * spG i k)
        (isUnit_mul_of_kLoc _ (spG_unit i j) (spG_unit i k))).range =
      (kLoc (spPhi j).toRingHom (spG j k * spG j i)
        (isUnit_mul_of_kLoc _ (spG_unit j k) (spG_unit j i))).range := by
  apply SetLike.coe_injective
  rw [spTriple_range, spTriple_range, spCommon3_perm]

/-! ## The glue data and the resolved scheme -/

/-- **The gluing input**: the eight actual chart algebras embedded in the torus ring. -/
def bZeroSpGlueInput : KGlueInput where
  J := BZeroSpChart
  K := BZeroSpTorusRing
  A := BZeroSpChartRing
  φ c := (spPhi c).toRingHom
  g := spG
  φ_inj c := spPhi_injective c
  g_unit := spG_unit
  g_self i := by rw [spG_self]; exact isUnit_one
  pair := bZeroSp_pair
  triple := bZeroSp_triple

/-- **The resolved sparse quadratic chart**: ONE scheme glued from the eight whole toric charts
along ALL actual pairwise overlaps, with the triple cocycle. -/
abbrev BZeroSparseResolved : Scheme := bZeroSpGlueInput.glued

/-- The chart schemes. -/
abbrev BZeroSpChartScheme (c : BZeroSpChart) : Scheme := Spec (CommRingCat.of (BZeroSpChartRing c))

/-- The eight open embeddings of the whole unlocalized charts. -/
def bZeroSpι (c : BZeroSpChart) : BZeroSpChartScheme c ⟶ BZeroSparseResolved :=
  bZeroSpGlueInput.ι c

instance bZeroSpι_isOpenImmersion (c : BZeroSpChart) : IsOpenImmersion (bZeroSpι c) :=
  bZeroSpGlueInput.ι_isOpenImmersion c

/-- **All-point cover** of the resolved scheme by its eight whole charts. -/
theorem bZeroSp_chart_cover (x : BZeroSparseResolved) : ∃ c y, bZeroSpι c y = x :=
  bZeroSpGlueInput.ι_jointly_surjective x

/-- The overlap scheme `U_i ∩ U_j = Spec (U_i[1/g i j])`. -/
abbrev BZeroSpOverlapScheme (i j : BZeroSpChart) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (spG i j)))

/-- The overlap inclusion into `U_i`. -/
def bZeroSpOverlapIncl (i j : BZeroSpChart) : BZeroSpOverlapScheme i j ⟶ BZeroSpChartScheme i :=
  bZeroSpGlueInput.f i j

/-- The reciprocal transition `U_i ∩ U_j → U_j ∩ U_i`. -/
def bZeroSpTransition (i j : BZeroSpChart) : BZeroSpOverlapScheme i j ⟶ BZeroSpOverlapScheme j i :=
  bZeroSpGlueInput.t i j

instance (i j : BZeroSpChart) : IsOpenImmersion (bZeroSpOverlapIncl i j) :=
  bZeroSpGlueInput.f_isOpenImmersion i j

/-- **Every overlap is the ACTUAL intersection** of the two chart embeddings (pullback square). -/
theorem bZeroSp_overlap_isPullback (i j : BZeroSpChart) :
    IsPullback (bZeroSpOverlapIncl i j) (bZeroSpTransition i j ≫ bZeroSpOverlapIncl j i)
      (bZeroSpι i) (bZeroSpι j) :=
  bZeroSpGlueInput.overlap_isPullback i j

/-- **The ring transitions are reciprocal isomorphisms compatible with the torus embeddings.** -/
theorem bZeroSp_transition_compat (i j : BZeroSpChart) (x : Localization.Away (spG j i)) :
    bZeroSpGlueInput.loc2 i j (bZeroSpGlueInput.tau i j x) = bZeroSpGlueInput.loc2 j i x :=
  bZeroSpGlueInput.loc2_tau i j x

theorem bZeroSp_transition_reciprocal (i j : BZeroSpChart) :
    bZeroSpTransition i j ≫ bZeroSpTransition j i = 𝟙 _ :=
  bZeroSpGlueInput.glueData.t_inv i j

/-- **The triple pullbacks are the actual triple localizations** `U_i[1/(g i j g i k)]`. -/
def bZeroSpTriplePullbackIso (i j k : BZeroSpChart) :
    pullback (bZeroSpOverlapIncl i j) (bZeroSpOverlapIncl i k) ≅
      Spec (CommRingCat.of (Localization.Away (spG i j * spG i k))) :=
  bZeroSpGlueInput.pbIso i j k

/-- **The triple cocycle.** -/
theorem bZeroSp_cocycle (i j k : BZeroSpChart) :
    bZeroSpGlueInput.t' i j k ≫ bZeroSpGlueInput.t' j k i ≫ bZeroSpGlueInput.t' k i j = 𝟙 _ :=
  bZeroSpGlueInput.t'_cocycle i j k

/-! ## The morphism to `Spec S` and to the actual sparse quadratic chart -/

/-- The morphism of the resolved scheme to `Spec S`. -/
def bZeroSpToSubst : BZeroSparseResolved ⟶ Spec (CommRingCat.of BZeroSparseSubstRing) :=
  bZeroSpGlueInput.desc (algebraMap BZeroSparseSubstRing BZeroSpTorusRing)
    (fun c => (bZeroSpFromSubst c).toRingHom) spPhi_comp_fromSubst_ringHom

theorem bZeroSpι_toSubst (c : BZeroSpChart) :
    bZeroSpι c ≫ bZeroSpToSubst = Spec.map (CommRingCat.ofHom (bZeroSpFromSubst c).toRingHom) :=
  bZeroSpGlueInput.ι_desc _ _ _ c

/-- **The resolution morphism to the SAME actual sparse quadratic chart**
`BZeroChart1QuadChart .sparse = Spec (A_S[s]/(s² - t))`. -/
def bZeroSpToQuadChart : BZeroSparseResolved ⟶ BZeroChart1QuadChart .sparse :=
  bZeroSpToSubst ≫ Spec.map (CommRingCat.ofHom bZeroSparseSubstEquiv.toRingEquiv.toRingHom)

theorem bZeroSpι_toQuadChart (c : BZeroSpChart) :
    bZeroSpι c ≫ bZeroSpToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroSpFromQuad c).toRingHom) := by
  rw [bZeroSpToQuadChart, ← Category.assoc, bZeroSpι_toSubst, spec_map_comp_ofHom]
  rfl

/-- The morphism to the actual quadratic family `BZeroChart1QuadraticFamily`. -/
def bZeroSpToQuadFamily : BZeroSparseResolved ⟶ BZeroChart1QuadraticFamily :=
  bZeroSpToQuadChart ≫ bZeroChart1QuadChartι .sparse

/-- The morphism to the fixed ORIGINAL global family. -/
def bZeroSpToGlobal : BZeroSparseResolved ⟶ OriginalPencilGlobalFamily :=
  bZeroSpToQuadFamily ≫ bZeroChart1QuadToGlobal

/-- The morphism to the R54 patch. -/
def bZeroSpToIncidence : BZeroSparseResolved ⟶ BZeroIncidenceGluedFamily :=
  bZeroSpToQuadFamily ≫ bZeroChart1QuadToIncidence

/-- The new parameter `s`. -/
def bZeroSpParameter : BZeroSparseResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroSpToQuadFamily ≫ bZeroChart1QuadParameter

/-- The full ORIGINAL parameter `t`. -/
def bZeroSpOriginalParameter : BZeroSparseResolved ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroSpToQuadFamily ≫ bZeroChart1QuadOriginalParameter

/-- **`t = s²`** on the resolved scheme. -/
theorem bZeroSp_t_eq_s_sq :
    bZeroSpOriginalParameter = bZeroSpParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSpOriginalParameter, bZeroSpParameter, bZeroChart1Quad_t_eq_s_sq, Category.assoc]

/-- **`t = s²`** through the fixed ORIGINAL global family. -/
theorem bZeroSp_literal_square :
    bZeroSpToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSpParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSpToGlobal, Category.assoc, bZeroChart1Quad_literal_square, bZeroSpParameter,
    Category.assoc]

theorem bZeroSpOriginalParameter_eq_global :
    bZeroSpOriginalParameter = bZeroSpToGlobal ≫ originalPencilGlobalFamilyParameter := by
  rw [bZeroSp_t_eq_s_sq, bZeroSp_literal_square]

/-- The new parameter on each chart: `s = y1 y2 y3 y4`. -/
theorem bZeroSpι_parameter (c : BZeroSpChart) :
    bZeroSpι c ≫ bZeroSpParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (spX 1 * spX 2 * spX 3 * spX 4 : BZeroSpChartRing c))) := by
  rw [bZeroSpParameter, bZeroSpToQuadFamily, ← Category.assoc, ← Category.assoc,
    bZeroSpι_toQuadChart, Category.assoc, bZeroChart1QuadChartι_parameter, spec_map_comp_ofHom,
    principalParameterHom_comp_algHom, bZeroSpFromQuad_root]

/-! ## The original coordinates on every chart -/

/-- The composite actual ring map from the R54 sparse incidence chart to each resolution chart. -/
def bZeroSpOriginalHom (c : BZeroSpChart) :
    BZeroIncidenceChartRing .sparse →+* BZeroSpChartRing c :=
  (bZeroSpFromQuad c).toRingHom.comp (AdjoinRoot.of _)

/-- **Original coordinates** `(x0,x1,x2,x3,t,k)` of the R54 sparse chart on each chart:
`(x0, b, c, d, s², a)` with the toric `(a,b,c,d,s)` of the chart. -/
theorem bZeroSpOriginalHom_coords (c : BZeroSpChart) (k : Fin 6) :
    bZeroSpOriginalHom c (chartX k) =
      Ideal.Quotient.mk _ (if k = 4 then bZeroSpSubst c 4 ^ 2 else bZeroSpSubst c k) :=
  bZeroSpFromQuad_of c k

/-- On each chart, the morphism to the R54 patch is `Spec` of the composite original ring map. -/
theorem bZeroSpι_toIncidence (c : BZeroSpChart) :
    bZeroSpι c ≫ bZeroSpToIncidence =
      Spec.map (CommRingCat.ofHom (bZeroSpOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .sparse := by
  calc bZeroSpι c ≫ bZeroSpToIncidence
      = (bZeroSpι c ≫ bZeroSpToQuadChart) ≫
          (bZeroChart1QuadChartι .sparse ≫ bZeroChart1QuadToModified) ≫
            bZeroChart1ToIncidence := by
        simp only [bZeroSpToIncidence, bZeroSpToQuadFamily, bZeroChart1QuadToIncidence,
          Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (bZeroSpFromQuad c).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫
            (bZeroChart1ι .sparse ≫ bZeroChart1ToIncidence) := by
        rw [bZeroSpι_toQuadChart, bZeroChart1QuadChartι_toModified, Category.assoc,
          show bZeroChart1RawChartι .sparse = bZeroChart1ι .sparse from rfl]
    _ = _ := by
        erw [bZeroChart1ι_sparse_toIncidence, ← Category.assoc, spec_map_comp_ofHom,
          bZeroSpOriginalHom] <;> rfl

/-- On each chart, the morphism to the original global family. -/
theorem bZeroSpι_toGlobal (c : BZeroSpChart) :
    bZeroSpι c ≫ bZeroSpToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroSpOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .sparse ≫
        bZeroIncidenceGluedToGlobal := by
  calc bZeroSpι c ≫ bZeroSpToGlobal
      = (bZeroSpι c ≫ bZeroSpToIncidence) ≫ bZeroIncidenceGluedToGlobal := by
        simp only [bZeroSpToGlobal, bZeroSpToIncidence, bZeroChart1QuadToGlobal_eq,
          Category.assoc]
    _ = _ := by erw [bZeroSpι_toIncidence, Category.assoc]

/-! ## Surjectivity on ALL scheme points -/

/-- Lift of a field-valued coordinate vector to a chart. -/
def spLift (c : BZeroSpChart) {T' : Type} [CommRing T'] [Algebra ℂ T'] (vals : Fin 5 → T')
    (h : aeval vals (bZeroSpRelation c) = 0) : BZeroSpChartRing c →ₐ[ℂ] T' :=
  Ideal.Quotient.liftₐ _ (aeval vals) (by
    intro a ha
    have hle : Ideal.span {bZeroSpRelation c} ≤ RingHom.ker (aeval vals).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact h
    exact hle ha)

theorem spLift_mk (c : BZeroSpChart) {T' : Type} [CommRing T'] [Algebra ℂ T']
    (vals : Fin 5 → T') (h : aeval vals (bZeroSpRelation c) = 0) (p : HypAmbient) :
    spLift c vals h (Ideal.Quotient.mk _ p) = aeval vals p := rfl

theorem spRelation_vanish_of_coords (c : BZeroSpChart) {T' : Type} [CommRing T']
    [Algebra ℂ T'] (ρ : BZeroSparseSubstRing →ₐ[ℂ] T') (vals : Fin 5 → T')
    (hv : ∀ k, aeval vals (bZeroSpSubst c k) = ρ (chartX k)) :
    aeval vals (bZeroSpRelation c) = 0 := by
  rw [bZeroSpRelation, comp_aeval_apply, show (fun k => aeval vals (bZeroSpSubst c k)) =
    fun k => ρ (chartX k) from funext hv]
  exact chart_relation_apply ρ 0

/-- Field-valued point lift: every `K`-point of `S` (any field over `ℂ`) is the image of a
`K`-point of one of the corner charts: `cA` if `k = 0` (in particular over the deepest locus),
`cB` if `x1 = 0`, `cC` if `x2 = 0`, `cD` if `x3 = 0`, and `cA` on the torus. -/
theorem bZeroSp_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (a : Fin 6 → K)
    (h1 : aeval a (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1) = 0) :
    ∃ c d, ∀ k, aeval d (bZeroSpSubst c k) = a k := by
  rw [bZeroSparseSubst_relations.2] at h1
  simp only [map_add, map_mul, map_pow, aeval_X] at h1
  obtain ⟨e1, e2, e3, e4, -, -, -, -⟩ := bZeroSpSubst_explicit
  have hs : a 5 * a 1 * a 2 * a 3 = 0 → a 4 = 0 := fun h =>
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h1 - h)
  by_cases hk : a 5 = 0
  · have h4 := hs (by rw [hk]; ring)
    refine ⟨.cA, ![a 0, 0, a 1, a 2, -a 3], ?_⟩
    intro k; fin_cases k <;> simp [e1, hk, h4]
  by_cases hb : a 1 = 0
  · have h4 := hs (by rw [hb]; ring)
    refine ⟨.cB, ![a 0, 0, a 5, a 2, -a 3], ?_⟩
    intro k; fin_cases k <;> simp [e2, hb, h4]
  by_cases hc : a 2 = 0
  · have h4 := hs (by rw [hc]; ring)
    refine ⟨.cC, ![a 0, 0, a 5, a 1, -a 3], ?_⟩
    intro k; fin_cases k <;> simp [e3, hc, h4]
  by_cases hd : a 3 = 0
  · have h4 := hs (by rw [hd]; ring)
    refine ⟨.cD, ![a 0, 0, a 5, a 1, a 2], ?_⟩
    intro k; fin_cases k <;> simp [e4, hd, h4]
  · refine ⟨.cA, ![a 0, a 4 / (a 1 * a 2 * -a 3), a 1, a 2, -a 3], ?_⟩
    intro k; fin_cases k <;> simp [e1]
    · field_simp
    · field_simp
      linear_combination (-1 : K) * h1

/-- **Prime lift**: every prime of the actual sparse quadratic chart `T` is the contraction of a
prime of one of the eight resolution charts. -/
theorem bZeroSp_prime_lift (p : PrimeSpectrum BZeroSparseQuadRing) :
    ∃ c, ∃ q : PrimeSpectrum (BZeroSpChartRing c),
      PrimeSpectrum.comap (bZeroSpFromQuad c).toRingHom q = p := by
  let K := FractionRing (BZeroSparseQuadRing ⧸ p.asIdeal)
  let π : BZeroSparseQuadRing →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (BZeroSparseQuadRing ⧸ p.asIdeal) K).comp
      (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  have hker : RingHom.ker π.toRingHom = p.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    change algebraMap (BZeroSparseQuadRing ⧸ p.asIdeal) K (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  let ρS : BZeroSparseSubstRing →ₐ[ℂ] K := π.comp bZeroSparseSubstEquiv.symm.toAlgHom
  obtain ⟨c, d, hd⟩ := bZeroSp_point_lift_field (fun k => ρS (chartX k))
    (chart_relation_apply ρS 1)
  have hrel := spRelation_vanish_of_coords c ρS d hd
  let ρ := spLift c d hrel
  have hρ : ρ.comp (bZeroSpFromSubst c) = ρS := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      show Ideal.Quotient.mk _ (X k) = (chartX k : BZeroSparseSubstRing) from rfl,
      bZeroSpFromSubst_X, spLift_mk, hd k]
    rfl
  have hρ' : ρ.comp (bZeroSpFromQuad c) = π := by
    rw [bZeroSpFromQuad, ← AlgHom.comp_assoc, hρ]
    apply AlgHom.ext; intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    change π (bZeroSparseSubstEquiv.symm (bZeroSparseSubstEquiv x)) = π x
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨c, ⟨RingHom.ker ρ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  change Ideal.comap (bZeroSpFromQuad c).toRingHom (RingHom.ker ρ.toRingHom) = _
  rw [RingHom.comap_ker]
  rw [show ρ.toRingHom.comp (bZeroSpFromQuad c).toRingHom = π.toRingHom from
    congrArg AlgHom.toRingHom hρ']
  exact hker

/-- **The resolution morphism is surjective on ALL scheme points** of the actual sparse quadratic
chart (in particular over the whole locus `a = b = c = d = s = 0`). -/
theorem bZeroSpToQuadChart_surjective_points (y : BZeroChart1QuadChart .sparse) :
    ∃ x : BZeroSparseResolved, bZeroSpToQuadChart x = y := by
  obtain ⟨c, q, hq⟩ := bZeroSp_prime_lift y
  refine ⟨bZeroSpι c q, ?_⟩
  erw [← Scheme.Hom.comp_apply, bZeroSpι_toQuadChart]
  exact hq

theorem bZeroSpToQuadChart_surjective : Surjective bZeroSpToQuadChart :=
  ⟨fun y => bZeroSpToQuadChart_surjective_points y⟩

/-- Surjectivity onto the open sparse chart inside the quadratic family. -/
theorem bZeroSpToQuadFamily_onto_chart (z : BZeroChart1QuadraticFamily)
    (hz : z ∈ Set.range (bZeroChart1QuadChartι .sparse)) :
    ∃ x : BZeroSparseResolved, bZeroSpToQuadFamily x = z := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨x, hx⟩ := bZeroSpToQuadChart_surjective_points y
  exact ⟨x, by rw [bZeroSpToQuadFamily, Scheme.Hom.comp_apply, hx]⟩

end
end E11Paper1.Chart4

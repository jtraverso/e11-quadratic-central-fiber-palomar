module

public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapTorus

@[expose] public section

/-!
# BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON, part 2: ALL ordered overlaps and the full glue datum

For every ORDERED pair `(i, j)` of the four existing actual charts the overlap element is

`g i j = ∏ {y_{l+1} : the ray (component label) of slot l of i is NOT a label of j}`

(`ssG_eq`).  Explicitly (`ssG`):

| `i \ j` | `U1`  | `U2`  | `U3` | `U4`  |
|---------|-------|-------|------|-------|
| `U1`    | `1`   | `a q` | `q`  | `b q` |
| `U2`    | `a p` | `1`   | `p`  | `p c` |
| `U3`    | `v`   | `p`   | `1`  | `r`   |
| `U4`    | `b v` | `v c` | `v`  | `1`   |

So the three expected noncentral intersections are DERIVED (not assumed):
`U1 ∩ U2 = D(a q) ⊆ U1` and `= D(a p) ⊆ U2`; `U1 ∩ U4 = D(b q) ⊆ U1` and `= D(b v) ⊆ U4`;
`U2 ∩ U4 = D(p c) ⊆ U2` and `= D(v c) ⊆ U4`.  The images in `K` of `U_i[1/g i j]` and of
`U_j[1/g j i]` are both `Λ(labels i ∩ labels j)` (`bZeroSSFull_pair`), and for every triple the images
of `U_i[1/(g i j g i k)]` are `Λ(labels i ∩ labels j ∩ labels k)` (`bZeroSSFull_triple`).  The
injectivity of the chart embeddings is PROVED (`ssPhi_injective`), so the generic tool
`KGlueInput.glueData` applies: a GENUINE four-chart `Scheme.GlueData` with all 16 ordered overlaps,
all 64 triple pullbacks and the triple cocycle.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Overlap elements -/

/-- The slots of chart `i` whose ray is NOT a component label of chart `j`. -/
def ssOut (i j : BZeroSSChart) : Finset (Fin 3) :=
  Finset.univ.filter fun l => ssChartRay i l ∉ bZeroSSLabels j

/-- **The overlap elements** (explicit table). -/
def ssG : (i j : BZeroSSChart) → BZeroSSChartRing i
  | .u1, .u1 => 1
  | .u1, .u2 => ssX 1 * ssX 3
  | .u1, .u3 => ssX 3
  | .u1, .u4 => ssX 2 * ssX 3
  | .u2, .u1 => ssX 1 * ssX 2
  | .u2, .u2 => 1
  | .u2, .u3 => ssX 2
  | .u2, .u4 => ssX 2 * ssX 3
  | .u3, .u1 => ssX 1
  | .u3, .u2 => ssX 2
  | .u3, .u3 => 1
  | .u3, .u4 => ssX 3
  | .u4, .u1 => ssX 1 * ssX 2
  | .u4, .u2 => ssX 2 * ssX 3
  | .u4, .u3 => ssX 2
  | .u4, .u4 => 1

@[simp] theorem ssI_zero : ssI 0 = 1 := rfl
@[simp] theorem ssI_one : ssI 1 = 2 := rfl
@[simp] theorem ssI_two : ssI 2 = 3 := rfl

/-- **The table is the combinatorial overlap element** `∏_{l ∈ ssOut i j} y_{l+1}`. -/
theorem ssG_eq (i j : BZeroSSChart) : ssG i j = ssH i (ssOut i j) := by
  cases i <;> cases j <;>
    simp [ssG, ssH, ssOut, Finset.prod_filter, Fin.prod_univ_three, ssChartRay, bZeroSSLabels]

theorem ssLabels_eq (c : BZeroSSChart) : bZeroSSLabels c = Finset.univ.image (ssChartRay c) := by
  cases c <;> decide

theorem ssChartRay_injective (c : BZeroSSChart) : Function.Injective (ssChartRay c) := by
  intro l l' h
  cases c <;> fin_cases l <;> fin_cases l' <;> first | rfl | exact absurd h (by decide)

theorem ssRaysOff_out_union (i j k : BZeroSSChart) :
    ssRaysOff i (ssOut i j ∪ ssOut i k) = bZeroSSLabels i ∩ bZeroSSLabels j ∩ bZeroSSLabels k := by
  ext n
  simp only [ssRaysOff, ssOut, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_not, Finset.mem_image, Finset.mem_inter, ssLabels_eq i]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨⟨l, rfl⟩, h1⟩, h2⟩
  · rintro ⟨⟨⟨l, rfl⟩, h1⟩, h2⟩
    exact ⟨l, ⟨h1, h2⟩, rfl⟩

theorem ssRaysOff_out (i j : BZeroSSChart) :
    ssRaysOff i (ssOut i j) = bZeroSSLabels i ∩ bZeroSSLabels j := by
  rw [← Finset.union_self (ssOut i j), ssRaysOff_out_union, Finset.inter_assoc, Finset.inter_self]

theorem ssG_unit (i j : BZeroSSChart) : IsUnit ((ssPhi i).toRingHom (ssG i j)) := by
  rw [ssG_eq]; exact ssPhi_ssH_isUnit i _

theorem ssLoc_range_coe (i : BZeroSSChart) (L : Finset (Fin 3))
    (hu : IsUnit ((ssPhi i).toRingHom (ssH i L))) :
    ((kLoc (ssPhi i).toRingHom (ssH i L) hu).range : Set BZeroSSTorusRing) =
      (ssLam (ssRaysOff i L) : Set BZeroSSTorusRing) := by
  change Set.range _ = _
  rw [range_kLoc_eq, ssSat_eq_lam]

/-- The image of the pair overlap `U_i[1/g i j]` in `K` is `Λ(labels i ∩ labels j)`. -/
theorem ssPair_range (i j : BZeroSSChart) :
    ((kLoc (ssPhi i).toRingHom (ssG i j) (ssG_unit i j)).range : Set BZeroSSTorusRing) =
      (ssLam (bZeroSSLabels i ∩ bZeroSSLabels j) : Set BZeroSSTorusRing) := by
  rw [kLoc_range_eq_of_dvd _ (ssG_unit i j) (ssPhi_ssH_isUnit i (ssOut i j)) 1 1
    (by rw [pow_one, ssG_eq]) (by rw [pow_one, ssG_eq]), ssLoc_range_coe, ssRaysOff_out]

/-- **Pair condition**: the images of `U_i[1/g i j]` and `U_j[1/g j i]` in `K` coincide. -/
theorem bZeroSSFull_pair (i j : BZeroSSChart) :
    (kLoc (ssPhi i).toRingHom (ssG i j) (ssG_unit i j)).range =
      (kLoc (ssPhi j).toRingHom (ssG j i) (ssG_unit j i)).range := by
  apply SetLike.coe_injective
  rw [ssPair_range, ssPair_range, Finset.inter_comm]

theorem ssH_union_dvd (i : BZeroSSChart) (L L' : Finset (Fin 3)) :
    ssH i (L ∪ L') ∣ ssH i L * ssH i L' := by
  classical
  refine ⟨ssH i (L ∩ L'), ?_⟩
  rw [ssH, ssH, ssH, ssH, Finset.prod_union_inter]

theorem ssH_mul_dvd (i : BZeroSSChart) (L L' : Finset (Fin 3)) :
    ssH i L * ssH i L' ∣ ssH i (L ∪ L') ^ 2 := by
  classical
  rw [pow_two]
  exact mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)

/-- The image of the triple overlap `U_i[1/(g i j g i k)]` in `K` is
`Λ(labels i ∩ labels j ∩ labels k)`. -/
theorem ssTriple_range (i j k : BZeroSSChart)
    (hu : IsUnit ((ssPhi i).toRingHom (ssG i j * ssG i k))) :
    ((kLoc (ssPhi i).toRingHom (ssG i j * ssG i k) hu).range : Set BZeroSSTorusRing) =
      (ssLam (bZeroSSLabels i ∩ bZeroSSLabels j ∩ bZeroSSLabels k) : Set BZeroSSTorusRing) := by
  rw [kLoc_range_eq_of_dvd _ hu (ssPhi_ssH_isUnit i (ssOut i j ∪ ssOut i k)) 2 1
    (by rw [ssG_eq, ssG_eq]; exact ssH_mul_dvd i _ _)
    (by rw [pow_one, ssG_eq, ssG_eq]; exact ssH_union_dvd i _ _), ssLoc_range_coe,
    ssRaysOff_out_union]

/-- **Triple condition.** -/
theorem bZeroSSFull_triple (i j k : BZeroSSChart) :
    (kLoc (ssPhi i).toRingHom (ssG i j * ssG i k)
        (isUnit_mul_of_kLoc _ (ssG_unit i j) (ssG_unit i k))).range =
      (kLoc (ssPhi j).toRingHom (ssG j k * ssG j i)
        (isUnit_mul_of_kLoc _ (ssG_unit j k) (ssG_unit j i))).range := by
  apply SetLike.coe_injective
  rw [ssTriple_range, ssTriple_range]
  congr 2
  ext r; simp only [Finset.mem_inter]; tauto

/-! ## The full four-chart glue datum -/

/-- **The gluing input**: the four EXISTING actual chart algebras embedded in `K`. -/
def bZeroSSGlueInput : KGlueInput where
  J := BZeroSSChart
  K := BZeroSSTorusRing
  A := BZeroSSChartRing
  φ c := (ssPhi c).toRingHom
  g := ssG
  φ_inj c := ssPhi_injective c
  g_unit := ssG_unit
  g_self i := by cases i <;> exact isUnit_one
  pair := bZeroSSFull_pair
  triple := bZeroSSFull_triple

/-- **The full four-chart `Scheme.GlueData`** (all ordered overlaps, triple cocycle). -/
abbrev bZeroSSFullGlueData : Scheme.GlueData := bZeroSSGlueInput.glueData

/-- The scheme glued from the full datum (shown isomorphic to the EXISTING
`BZeroSecondSlopeResolved` in the comparison file). -/
abbrev BZeroSSFullGlued : Scheme := bZeroSSGlueInput.glued

/-- The four chart open immersions into the fully glued scheme. -/
def bZeroSSFullι (c : BZeroSSChart) : BZeroSSChartScheme c ⟶ BZeroSSFullGlued :=
  bZeroSSGlueInput.ι c

instance bZeroSSFullι_isOpenImmersion (c : BZeroSSChart) : IsOpenImmersion (bZeroSSFullι c) :=
  bZeroSSGlueInput.ι_isOpenImmersion c

/-- The overlap scheme `U_i ∩ U_j = Spec (U_i[1/g i j])`. -/
abbrev BZeroSSFullOverlap (i j : BZeroSSChart) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (ssG i j)))

/-- The overlap inclusion into `U_i`. -/
def bZeroSSFullOverlapIncl (i j : BZeroSSChart) : BZeroSSFullOverlap i j ⟶ BZeroSSChartScheme i :=
  bZeroSSGlueInput.f i j

instance (i j : BZeroSSChart) : IsOpenImmersion (bZeroSSFullOverlapIncl i j) :=
  bZeroSSGlueInput.f_isOpenImmersion i j

/-- The reciprocal ring isomorphism `U_j[1/g j i] ≃ U_i[1/g i j]`. -/
def bZeroSSFullRingTransition (i j : BZeroSSChart) :
    Localization.Away (ssG j i) ≃+* Localization.Away (ssG i j) :=
  bZeroSSGlueInput.tau i j

/-- The scheme transition `U_i ∩ U_j → U_j ∩ U_i`. -/
def bZeroSSFullTransition (i j : BZeroSSChart) : BZeroSSFullOverlap i j ⟶ BZeroSSFullOverlap j i :=
  bZeroSSGlueInput.t i j

/-- The embedding of `U_i[1/g i j]` into `K`. -/
abbrev ssLoc2 (i j : BZeroSSChart) : Localization.Away (ssG i j) →+* BZeroSSTorusRing :=
  bZeroSSGlueInput.loc2 i j

theorem ssLoc2_injective (i j : BZeroSSChart) : Function.Injective (ssLoc2 i j) :=
  bZeroSSGlueInput.loc2_injective i j

theorem ssLoc2_algebraMap (i j : BZeroSSChart) (a : BZeroSSChartRing i) :
    ssLoc2 i j (algebraMap _ _ a) = ssPhi i a :=
  bZeroSSGlueInput.loc2_algebraMap i j a

theorem ssLoc2_transition (i j : BZeroSSChart) (x : Localization.Away (ssG j i)) :
    ssLoc2 i j (bZeroSSFullRingTransition i j x) = ssLoc2 j i x :=
  bZeroSSGlueInput.loc2_tau i j x

/-- **The ring transitions are reciprocal.** -/
theorem bZeroSSFullRingTransition_reciprocal (i j : BZeroSSChart)
    (x : Localization.Away (ssG i j)) :
    bZeroSSFullRingTransition i j (bZeroSSFullRingTransition j i x) = x := by
  apply ssLoc2_injective i j
  rw [ssLoc2_transition, ssLoc2_transition]

theorem bZeroSSFullTransition_reciprocal (i j : BZeroSSChart) :
    bZeroSSFullTransition i j ≫ bZeroSSFullTransition j i = 𝟙 _ :=
  bZeroSSGlueInput.glueData.t_inv i j

/-- **Compatibility of every ring transition with the actual chart maps from `S`.** -/
theorem bZeroSSFullRingTransition_fromSubst (i j : BZeroSSChart)
    (x : BZeroSecondSlopeSubstRing) :
    bZeroSSFullRingTransition i j (algebraMap _ _ (bZeroSSFromSubst j x)) =
      algebraMap _ _ (bZeroSSFromSubst i x) := by
  apply ssLoc2_injective i j
  rw [ssLoc2_transition, ssLoc2_algebraMap, ssLoc2_algebraMap]
  exact (RingHom.congr_fun (ssPhi_comp_fromSubst j) x).trans
    (RingHom.congr_fun (ssPhi_comp_fromSubst i) x).symm

/-- **Compatibility with the actual chart maps from the second-slope quadratic chart `T`.** -/
theorem bZeroSSFullRingTransition_fromQuad (i j : BZeroSSChart)
    (x : BZeroSecondSlopeQuadRing) :
    bZeroSSFullRingTransition i j (algebraMap _ _ (bZeroSSFromQuad j x)) =
      algebraMap _ _ (bZeroSSFromQuad i x) :=
  bZeroSSFullRingTransition_fromSubst i j _

/-- **The literal new parameter `s` agrees on every overlap.** -/
theorem bZeroSSFullRingTransition_s (i j : BZeroSSChart) :
    bZeroSSFullRingTransition i j
        (algebraMap _ _ (Ideal.Quotient.mk _ (bZeroSSToric j 3) : BZeroSSChartRing j)) =
      algebraMap _ _ (Ideal.Quotient.mk _ (bZeroSSToric i 3) : BZeroSSChartRing i) := by
  have := bZeroSSFullRingTransition_fromQuad i j (AdjoinRoot.root _)
  rwa [bZeroSSFromQuad_root, bZeroSSFromQuad_root] at this

/-- **The triple pullbacks are the actual triple localizations** `U_i[1/(g i j g i k)]`. -/
def bZeroSSFullTriplePullbackIso (i j k : BZeroSSChart) :
    pullback (bZeroSSFullOverlapIncl i j) (bZeroSSFullOverlapIncl i k) ≅
      Spec (CommRingCat.of (Localization.Away (ssG i j * ssG i k))) :=
  bZeroSSGlueInput.pbIso i j k

/-- **The triple cocycle.** -/
theorem bZeroSSFull_cocycle (i j k : BZeroSSChart) :
    bZeroSSGlueInput.t' i j k ≫ bZeroSSGlueInput.t' j k i ≫ bZeroSSGlueInput.t' k i j = 𝟙 _ :=
  bZeroSSGlueInput.t'_cocycle i j k

/-- **All-point cover** of the fully glued scheme. -/
theorem bZeroSSFull_chart_cover (x : BZeroSSFullGlued) : ∃ c y, bZeroSSFullι c y = x :=
  bZeroSSGlueInput.ι_jointly_surjective x

/-- **Every overlap is the actual intersection** in the fully glued scheme. -/
theorem bZeroSSFull_overlap_isPullback (i j : BZeroSSChart) :
    IsPullback (bZeroSSFullOverlapIncl i j) (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i)
      (bZeroSSFullι i) (bZeroSSFullι j) :=
  bZeroSSGlueInput.overlap_isPullback i j

end
end E11Paper1.Chart4

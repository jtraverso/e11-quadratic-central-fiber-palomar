module

public import E11Paper1.Chart4.PIteratedReesStep3Iso

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 5 (PRG3): `PhiP : BZeroSecondSlopeResolved ≅ PIRMod`

* `pirPhi3 : BZeroSSGlued32 ≅ PIRBlowup3`: the existing small resolution `U3 ∪ U2` of the conifold
  IS the genuine step-3 blow-up `Proj (Rees (A₂r, (a, v)))`.
* `spanIsoOfIso`: a generic isomorphism of two-piece gluings from isomorphisms of the pieces
  compatible with the overlap embeddings.
* `pirPhi321 : BZeroSSGlued321 ≅ PIRMod2` and `pirPhi : BZeroSecondSlopeResolved ≅ PIRMod`.
* Chartwise agreement with all four fixed embeddings `bZeroSSι c`, both directions; over `Spec S`
  in both directions; all 16 whole intersections of the fixed charts in `PIRMod` are the existing
  `BZeroSSFullOverlap` (actual pullback squares) with the existing transitions; the parameter maps,
  the original parameter and `t = s²` are preserved.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic: isomorphic spans have isomorphic gluings -/

section spanIso

variable {U X Y U' X' Y' : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i]
  [IsOpenImmersion j] (i' : U' ⟶ X') (j' : U' ⟶ Y') [IsOpenImmersion i'] [IsOpenImmersion j']
  (eU : U ≅ U') (eX : X ≅ X') (eY : Y ≅ Y') (hi : i ≫ eX.hom = eU.hom ≫ i')
  (hj : j ≫ eY.hom = eU.hom ≫ j')

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include hi in
theorem span_iso_hi' : i' ≫ eX.inv = eU.inv ≫ i := by
  rw [Iso.comp_inv_eq, Category.assoc, hi, Iso.inv_hom_id_assoc]

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
include hj in
theorem span_iso_hj' : j' ≫ eY.inv = eU.inv ≫ j := by
  rw [Iso.comp_inv_eq, Category.assoc, hj, Iso.inv_hom_id_assoc]

omit [IsOpenImmersion i] [IsOpenImmersion j] in
include hi hj in
theorem span_iso_compat : i ≫ eX.hom ≫ spanι₁ i' j' = j ≫ eY.hom ≫ spanι₂ i' j' := by
  rw [← Category.assoc, hi, Category.assoc, span_glue_condition, ← Category.assoc, ← hj,
    Category.assoc]

omit [IsOpenImmersion i'] [IsOpenImmersion j'] in
include hi hj in
theorem span_iso_compat' : i' ≫ eX.inv ≫ spanι₁ i j = j' ≫ eY.inv ≫ spanι₂ i j := by
  rw [← Category.assoc, span_iso_hi' i i' eU eX hi, Category.assoc, span_glue_condition,
    ← Category.assoc, ← span_iso_hj' j j' eU eY hj, Category.assoc]

/-- **Isomorphic spans of open immersions have isomorphic gluings.** -/
def spanIsoOfIso : spanGlued i j ≅ spanGlued i' j' where
  hom := spanDesc i j (eX.hom ≫ spanι₁ i' j') (eY.hom ≫ spanι₂ i' j')
    (span_iso_compat i j i' j' eU eX eY hi hj)
  inv := spanDesc i' j' (eX.inv ≫ spanι₁ i j) (eY.inv ≫ spanι₂ i j)
    (span_iso_compat' i j i' j' eU eX eY hi hj)
  hom_inv_id := by
    apply span_hom_ext i j
    · simp
    · simp
  inv_hom_id := by
    apply span_hom_ext i' j'
    · simp
    · simp

@[reassoc (attr := simp)]
theorem spanIsoOfIso_ι₁ : spanι₁ i j ≫ (spanIsoOfIso i j i' j' eU eX eY hi hj).hom =
    eX.hom ≫ spanι₁ i' j' := spanι₁_desc _ _ _ _ (span_iso_compat i j i' j' eU eX eY hi hj)

@[reassoc (attr := simp)]
theorem spanIsoOfIso_ι₂ : spanι₂ i j ≫ (spanIsoOfIso i j i' j' eU eX eY hi hj).hom =
    eY.hom ≫ spanι₂ i' j' := spanι₂_desc _ _ _ _ (span_iso_compat i j i' j' eU eX eY hi hj)

end spanIso

attribute [reassoc] pirPhi3_ι₁ pirPhi3_ι₂

/-! ## Step B: `U3 ∪ U2 ∪ U1 ≅ PIRMod2` -/

instance : IsIso (Spec.map (CommRingCat.ofHom pirOv1.toRingHom)) := isIso_spec_ringEquiv pirOv1
instance : IsIso (Spec.map (CommRingCat.ofHom pirOv4.toRingHom)) := isIso_spec_ringEquiv pirOv4
instance : IsIso (Spec.map (CommRingCat.ofHom pirEquiv1.toRingHom)) := isIso_spec_ringEquiv _
instance : IsIso (Spec.map (CommRingCat.ofHom pirEquiv2.toRingHom)) := isIso_spec_ringEquiv _
instance : IsIso (Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom)) := isIso_spec_ringEquiv _
instance : IsIso (Spec.map (CommRingCat.ofHom pirEquiv4.toRingHom)) := isIso_spec_ringEquiv _

/-- The existing overlap `U1[1/q]` is the genuine step-2 intersection `Spec A₂br`. -/
def pirOvIso1 : BZeroSSArmOverlapScheme .u1 ≅ Spec (CommRingCat.of PIR2br) :=
  asIso (Spec.map (CommRingCat.ofHom pirOv1.toRingHom))

/-- The existing overlap `U4[1/v]` is the genuine step-1 intersection `Spec A₁ₐₛ`. -/
def pirOvIso4 : BZeroSSArmOverlapScheme .u4 ≅ Spec (CommRingCat.of PIR1as) :=
  asIso (Spec.map (CommRingCat.ofHom pirOv4.toRingHom))

/-- The four fixed charts are the four final genuine Rees charts. -/
def pirChartIso1 : BZeroSSChartScheme .u1 ≅ Spec (CommRingCat.of PIR2b) :=
  asIso (Spec.map (CommRingCat.ofHom pirEquiv1.toRingHom))
def pirChartIso2 : BZeroSSChartScheme .u2 ≅ Spec (CommRingCat.of PIR3a) :=
  asIso (Spec.map (CommRingCat.ofHom pirEquiv2.toRingHom))
def pirChartIso3 : BZeroSSChartScheme .u3 ≅ Spec (CommRingCat.of PIR3v) :=
  asIso (Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom))
def pirChartIso4 : BZeroSSChartScheme .u4 ≅ Spec (CommRingCat.of PIR1s) :=
  asIso (Spec.map (CommRingCat.ofHom pirEquiv4.toRingHom))

theorem pirPhi321_hi : bZeroSSInclU3to32 ≫ pirPhi3.hom = pirOvIso1.hom ≫ pirInclB3 := by
  rw [bZeroSSInclU3to32, Category.assoc, pirPhi3_ι₁, pirChart3, pirOvIso1, asIso_hom, pirInclB3,
    ← Category.assoc, ← Category.assoc, bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom,
    pirOv1_comp_θ1]

theorem pirPhi321_hj : bZeroSSInclArm .u1 ≫ pirChartIso1.hom = pirOvIso1.hom ≫ pirInclB2 := by
  rw [bZeroSSInclArm, pirChartIso1, pirOvIso1, asIso_hom, asIso_hom, pirInclB2, spec_map_comp_ofHom,
    spec_map_comp_ofHom, pirOv1_comp_L]

/-- `BZeroSSGlued321 ≅ PIRMod2`. -/
def pirPhi321 : BZeroSSGlued321 ≅ PIRMod2 :=
  spanIsoOfIso bZeroSSInclU3to32 (bZeroSSInclArm .u1) pirInclB3 pirInclB2 pirOvIso1 pirPhi3
    pirChartIso1 pirPhi321_hi pirPhi321_hj

/-! ## Step C: `PhiP : BZeroSecondSlopeResolved ≅ PIRMod` -/

theorem pirPhi_hi : bZeroSSInclU3to321 ≫ pirPhi321.hom = pirOvIso4.hom ≫ pirInclS3 := by
  rw [bZeroSSInclU3to321, Category.assoc, Category.assoc, pirPhi321, spanIsoOfIso_ι₁,
    ← Category.assoc (spanι₁ _ _), pirPhi3_ι₁, pirChart3, pirOvIso4, asIso_hom, pirInclS3]
  simp only [← Category.assoc]
  congr 2
  rw [bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, pirOv4_comp_θ4]

theorem pirPhi_hj : bZeroSSInclArm .u4 ≫ pirChartIso4.hom = pirOvIso4.hom ≫ pirInclS1 := by
  rw [bZeroSSInclArm, pirChartIso4, pirOvIso4, asIso_hom, asIso_hom, pirInclS1, spec_map_comp_ofHom,
    spec_map_comp_ofHom, pirOv4_comp_R]

/-- **PRG3: the concrete isomorphism `PhiP : BZeroSecondSlopeResolved ≅ PIRMod`** onto the
independently constructed iterated Rees modification. -/
def pirPhi : BZeroSecondSlopeResolved ≅ PIRMod :=
  spanIsoOfIso bZeroSSInclU3to321 (bZeroSSInclArm .u4) pirInclS3 pirInclS1 pirOvIso4 pirPhi321
    pirChartIso4 pirPhi_hi pirPhi_hj

/-! ## Chartwise agreement with the four fixed embeddings -/

/-- The four fixed charts `U_c`, embedded in `PIRMod` through the final genuine Rees charts. -/
def pirModChart : (c : BZeroSSChart) → (BZeroSSChartScheme c ⟶ PIRMod)
  | .u1 => pirChartIso1.hom ≫ pirModι1
  | .u2 => pirChartIso2.hom ≫ pirModι2
  | .u3 => pirChartIso3.hom ≫ pirModι3
  | .u4 => pirChartIso4.hom ≫ pirModι4

instance pirModChart_isOpenImmersion (c : BZeroSSChart) : IsOpenImmersion (pirModChart c) := by
  cases c <;> (unfold pirModChart; infer_instance)

/-- **Chartwise agreement**: `bZeroSSι c ≫ PhiP = pirModChart c` for all four charts. -/
theorem pirPhi_ι (c : BZeroSSChart) : bZeroSSι c ≫ pirPhi.hom = pirModChart c := by
  cases c
  · simp only [bZeroSSι, pirPhi, pirPhi321, pirModChart, pirModι1, Category.assoc,
      spanIsoOfIso_ι₁, spanIsoOfIso_ι₂_assoc]
  · simp only [bZeroSSι, pirPhi, pirPhi321, pirModChart, pirModι2, Category.assoc,
      spanIsoOfIso_ι₁, spanIsoOfIso_ι₁_assoc, pirPhi3_ι₂_assoc, pirChart2, pirChartIso2, asIso_hom]
  · simp only [bZeroSSι, pirPhi, pirPhi321, pirModChart, pirModι3, Category.assoc,
      spanIsoOfIso_ι₁, spanIsoOfIso_ι₁_assoc, pirPhi3_ι₁_assoc, pirChart3, pirChartIso3, asIso_hom]
  · simp only [bZeroSSι, pirPhi, pirModChart, pirModι4, spanIsoOfIso_ι₂]

/-- **Chartwise agreement in the inverse direction**. -/
theorem pirPhi_inv_ι (c : BZeroSSChart) : pirModChart c ≫ pirPhi.inv = bZeroSSι c := by
  rw [← pirPhi_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- In terms of the genuine Rees charts: `Spec A_c ≅ U_c → Resolved`. -/
theorem pirPhi_inv_reesCharts :
    pirModι1 ≫ pirPhi.inv = pirChartIso1.inv ≫ bZeroSSι .u1 ∧
    pirModι2 ≫ pirPhi.inv = pirChartIso2.inv ≫ bZeroSSι .u2 ∧
    pirModι3 ≫ pirPhi.inv = pirChartIso3.inv ≫ bZeroSSι .u3 ∧
    pirModι4 ≫ pirPhi.inv = pirChartIso4.inv ≫ bZeroSSι .u4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Iso.eq_inv_comp, ← pirPhi_inv_ι]
    rfl

/-! ## Over `Spec S` in both directions -/

theorem pirEquiv1_base_comp :
    pirEquiv1.toRingHom.comp (pirBase2b.comp pirBase1a) = (bZeroSSFromSubst .u1).toRingHom :=
  RingHom.ext pirEquiv1_base

theorem pirEquiv2_base_comp :
    pirEquiv2.toRingHom.comp (pirBase3a.comp (pirBase2r.comp pirBase1a)) = (bZeroSSFromSubst .u2).toRingHom :=
  RingHom.ext pirEquiv2_base

theorem pirEquiv3_base_comp :
    pirEquiv3.toRingHom.comp (pirBase3v.comp (pirBase2r.comp pirBase1a)) = (bZeroSSFromSubst .u3).toRingHom :=
  RingHom.ext pirEquiv3_base

theorem pirEquiv4_base_comp :
    pirEquiv4.toRingHom.comp (pirBase1s) = (bZeroSSFromSubst .u4).toRingHom :=
  RingHom.ext pirEquiv4_base

theorem pirModChart_over (c : BZeroSSChart) :
    pirModChart c ≫ pirModToSubst =
      Spec.map (CommRingCat.ofHom (bZeroSSFromSubst c).toRingHom) := by
  cases c
  · rw [pirModChart, Category.assoc, pirModι1_over, pirChartIso1, asIso_hom, spec_map_comp_ofHom,
      pirEquiv1_base_comp]
  · rw [pirModChart, Category.assoc, pirModι2_over, pirChartIso2, asIso_hom, spec_map_comp_ofHom,
      pirEquiv2_base_comp]
  · rw [pirModChart, Category.assoc, pirModι3_over, pirChartIso3, asIso_hom, spec_map_comp_ofHom,
      pirEquiv3_base_comp]
  · rw [pirModChart, Category.assoc, pirModι4_over, pirChartIso4, asIso_hom, spec_map_comp_ofHom,
      pirEquiv4_base_comp]

/-- **`PhiP` is over `Spec S`.** -/
theorem pirPhi_over : pirPhi.hom ≫ pirModToSubst = bZeroSSToSubst := by
  apply bZeroSSResolved_hom_ext
  intro c
  rw [← Category.assoc, pirPhi_ι, pirModChart_over, bZeroSSι_toSubst]

/-- **`PhiP⁻¹` is over `Spec S`.** -/
theorem pirPhi_inv_over : pirPhi.inv ≫ bZeroSSToSubst = pirModToSubst := by
  rw [← pirPhi_over, Iso.inv_hom_id_assoc]

/-! ## All whole intersections of the fixed charts inside `PIRMod` -/

/-- **PRG3**: for EVERY ordered pair (including the non-star pairs among `U1`, `U2`, `U4`) the
whole intersection of the two fixed charts inside the iterated Rees modification is the existing
`BZeroSSFullOverlap i j`, with the existing inclusion and transition (actual pullback square). -/
theorem pirMod_overlap_isPullback (i j : BZeroSSChart) :
    IsPullback (bZeroSSFullOverlapIncl i j) (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i)
      (pirModChart i) (pirModChart j) := by
  rw [← pirPhi_ι i, ← pirPhi_ι j]
  exact (bZeroSSResolved_overlap_isPullback i j).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    pirPhi (by simp) (by simp) (by simp) (by simp)

/-- The overlap condition in `PIRMod` for every ordered pair. -/
theorem pirMod_overlap_condition (i j : BZeroSSChart) :
    bZeroSSFullOverlapIncl i j ≫ pirModChart i =
      (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i) ≫ pirModChart j :=
  (pirMod_overlap_isPullback i j).w

/-- The same intersections in terms of the genuine final Rees charts. -/
theorem pirMod_overlap_isPullback_rees :
    IsPullback (bZeroSSFullOverlapIncl .u1 .u2 ≫ pirChartIso1.hom)
      ((bZeroSSFullTransition .u1 .u2 ≫ bZeroSSFullOverlapIncl .u2 .u1) ≫ pirChartIso2.hom)
      pirModι1 pirModι2 ∧
    IsPullback (bZeroSSFullOverlapIncl .u1 .u4 ≫ pirChartIso1.hom)
      ((bZeroSSFullTransition .u1 .u4 ≫ bZeroSSFullOverlapIncl .u4 .u1) ≫ pirChartIso4.hom)
      pirModι1 pirModι4 ∧
    IsPullback (bZeroSSFullOverlapIncl .u2 .u4 ≫ pirChartIso2.hom)
      ((bZeroSSFullTransition .u2 .u4 ≫ bZeroSSFullOverlapIncl .u4 .u2) ≫ pirChartIso4.hom)
      pirModι2 pirModι4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (pirMod_overlap_isPullback .u1 .u2).of_iso (Iso.refl _) pirChartIso1 pirChartIso2
      (Iso.refl _) (by simp) (by simp) (by simp [pirModChart]) (by simp [pirModChart])
  · exact (pirMod_overlap_isPullback .u1 .u4).of_iso (Iso.refl _) pirChartIso1 pirChartIso4
      (Iso.refl _) (by simp) (by simp) (by simp [pirModChart]) (by simp [pirModChart])
  · exact (pirMod_overlap_isPullback .u2 .u4).of_iso (Iso.refl _) pirChartIso2 pirChartIso4
      (Iso.refl _) (by simp) (by simp) (by simp [pirModChart]) (by simp [pirModChart])

/-! ## The original parameter maps -/

def pirModToQuadChart : PIRMod ⟶ BZeroChart1QuadChart .secondSlope :=
  pirModToSubst ≫ Spec.map (CommRingCat.ofHom bZeroSecondSlopeSubstEquiv.toRingEquiv.toRingHom)

def pirModToQuadFamily : PIRMod ⟶ BZeroChart1QuadraticFamily :=
  pirModToQuadChart ≫ bZeroChart1QuadChartι .secondSlope

def pirModToGlobal : PIRMod ⟶ OriginalPencilGlobalFamily :=
  pirModToQuadFamily ≫ bZeroChart1QuadToGlobal

/-- The new parameter `s` on the iterated Rees modification. -/
def pirModParameter : PIRMod ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pirModToQuadFamily ≫ bZeroChart1QuadParameter

/-- The full ORIGINAL parameter `t` on the iterated Rees modification. -/
def pirModOriginalParameter : PIRMod ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pirModToQuadFamily ≫ bZeroChart1QuadOriginalParameter

theorem pirPhi_toQuadChart : pirPhi.hom ≫ pirModToQuadChart = bZeroSSToQuadChart := by
  rw [pirModToQuadChart, ← Category.assoc, pirPhi_over]; rfl

theorem pirPhi_toQuadFamily : pirPhi.hom ≫ pirModToQuadFamily = bZeroSSToQuadFamily := by
  rw [pirModToQuadFamily, ← Category.assoc, pirPhi_toQuadChart]; rfl

theorem pirPhi_toGlobal : pirPhi.hom ≫ pirModToGlobal = bZeroSSToGlobal := by
  rw [pirModToGlobal, ← Category.assoc, pirPhi_toQuadFamily]; rfl

theorem pirPhi_parameter : pirPhi.hom ≫ pirModParameter = bZeroSSParameter := by
  rw [pirModParameter, ← Category.assoc, pirPhi_toQuadFamily]; rfl

theorem pirPhi_originalParameter :
    pirPhi.hom ≫ pirModOriginalParameter = bZeroSSOriginalParameter := by
  rw [pirModOriginalParameter, ← Category.assoc, pirPhi_toQuadFamily]; rfl

theorem pirPhi_inv_toQuadChart : pirPhi.inv ≫ bZeroSSToQuadChart = pirModToQuadChart := by
  rw [← pirPhi_toQuadChart, Iso.inv_hom_id_assoc]

theorem pirPhi_inv_toQuadFamily : pirPhi.inv ≫ bZeroSSToQuadFamily = pirModToQuadFamily := by
  rw [← pirPhi_toQuadFamily, Iso.inv_hom_id_assoc]

theorem pirPhi_inv_toGlobal : pirPhi.inv ≫ bZeroSSToGlobal = pirModToGlobal := by
  rw [← pirPhi_toGlobal, Iso.inv_hom_id_assoc]

theorem pirPhi_inv_parameter : pirPhi.inv ≫ bZeroSSParameter = pirModParameter := by
  rw [← pirPhi_parameter, Iso.inv_hom_id_assoc]

theorem pirPhi_inv_originalParameter :
    pirPhi.inv ≫ bZeroSSOriginalParameter = pirModOriginalParameter := by
  rw [← pirPhi_originalParameter, Iso.inv_hom_id_assoc]

/-- **`t = s²` on the iterated Rees modification.** -/
theorem pirMod_t_eq_s_sq :
    pirModOriginalParameter = pirModParameter ≫ bZeroIncidenceSquareParameter := by
  rw [pirModOriginalParameter, pirModParameter, bZeroChart1Quad_t_eq_s_sq, Category.assoc]

/-- **`t = s²` through the fixed ORIGINAL global family.** -/
theorem pirMod_literal_square :
    pirModToGlobal ≫ originalPencilGlobalFamilyParameter =
      pirModParameter ≫ bZeroIncidenceSquareParameter := by
  rw [pirModToGlobal, Category.assoc, bZeroChart1Quad_literal_square, pirModParameter,
    Category.assoc]

end
end E11Paper1.Chart4

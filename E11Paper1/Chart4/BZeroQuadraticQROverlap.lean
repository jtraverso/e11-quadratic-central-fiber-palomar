module

public import E11Paper1.Chart4.BZeroThirdSlopeWOpenPullback
public import E11Paper1.Chart4.BZeroThirdX2CentralFibre

@[expose] public section

/-! The ACTUAL quadratic Q/R intersection and its transport to the R resolution.
The overlap is identified with the whole inverse image of D(w), not just a chosen chart.
This module does not assemble the secondSlope/sparse charts or the global family. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem schemePullback_range_snd {P X Y Z : Scheme} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  rw [← h.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective _).range_eq, Set.image_univ, Scheme.Pullback.range_snd]

def bZeroQuadChartToRaw (c : BZeroChart1Chart) :
    BZeroChart1QuadChart c ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c))) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of _))

theorem bZeroQuadChartToRaw_toModified (c : BZeroChart1Chart) :
    bZeroQuadChartToRaw c ≫ bZeroChart1RawChartι c =
      bZeroChart1QuadChartι c ≫ bZeroChart1QuadToModified :=
  (bZeroChart1QuadChartι_toModified c).symm

/-- The actual intersection of the two quadratic whole charts in the SAME quadratic family. -/
abbrev BZeroQuadraticQROverlap : Scheme :=
  pullback (bZeroChart1QuadChartι .thirdX2) (bZeroChart1QuadChartι .thirdSlope)

abbrev bZeroQuadQRInclQ : BZeroQuadraticQROverlap ⟶ BZeroChart1QuadChart .thirdX2 :=
  pullback.fst _ _

abbrev bZeroQuadQRInclR : BZeroQuadraticQROverlap ⟶ BZeroChart1QuadChart .thirdSlope :=
  pullback.snd _ _

/-- Comparison with the EXISTING base-changed pre-quadratic intersection, not a new abstract one. -/
def bZeroExistingQuadraticQROverlapIso :
    pullback (bZeroQRInclQ ≫ bZeroChart1RawChartι .thirdX2) bZeroChart1QuadToModified ≅
      BZeroQuadraticQROverlap :=
  bZeroChart1Quad_pullback_QR.isoPullback

theorem bZeroExistingQuadraticQROverlapIso_toQ :
    bZeroExistingQuadraticQROverlapIso.hom ≫ bZeroQuadQRInclQ =
      bZeroChart1QuadOverlapFst (c := .thirdX2) bZeroQRInclQ :=
  bZeroChart1Quad_pullback_QR.isoPullback_hom_fst

theorem bZeroExistingQuadraticQROverlapIso_toR :
    bZeroExistingQuadraticQROverlapIso.hom ≫ bZeroQuadQRInclR =
      bZeroChart1QuadOverlapSnd (c := .thirdX2) (c' := .thirdSlope)
        bZeroQRInclQ bZeroQRInclR bZeroChart1Raw_pullback_QR.w :=
  bZeroChart1Quad_pullback_QR.isoPullback_hom_snd

theorem bZeroRawQR_range_iff (p : BZeroThirdChartScheme .slope) :
    p ∈ Set.range bZeroQRInclR ↔ bZeroRw ∉ p.asIdeal := by
  unfold bZeroQRInclR
  haveI := isIso_spec_ringEquiv bZeroQREquiv.symm
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective _).range_eq, Set.image_univ]
  exact specAway_range_iff bZeroRw p

theorem bZeroQuadQR_range_raw (p : BZeroChart1QuadChart .thirdSlope) :
    p ∈ Set.range bZeroQuadQRInclR ↔
      bZeroQuadChartToRaw .thirdSlope p ∈ Set.range bZeroQRInclR := by
  rw [Scheme.Pullback.range_snd]
  constructor
  · rintro ⟨q, hq⟩
    have he : bZeroChart1RawChartι .thirdX2 (bZeroQuadChartToRaw .thirdX2 q) =
        bZeroChart1RawChartι .thirdSlope (bZeroQuadChartToRaw .thirdSlope p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        bZeroQuadChartToRaw_toModified, bZeroQuadChartToRaw_toModified,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq]
    rw [schemePullback_range_snd bZeroChart1Raw_pullback_QR]
    exact ⟨_, he⟩
  · rintro ⟨o, ho⟩
    have he : bZeroChart1RawChartι .thirdX2 (bZeroQRInclQ o) =
        bZeroChart1QuadToModified (bZeroChart1QuadChartι .thirdSlope p) := by
      calc
        _ = bZeroChart1RawChartι .thirdSlope (bZeroQRInclR o) := by
          exact congrArg (fun f => f o) bZeroChart1Raw_pullback_QR.w
        _ = bZeroChart1RawChartι .thirdSlope (bZeroQuadChartToRaw .thirdSlope p) :=
          congrArg (bZeroChart1RawChartι .thirdSlope) ho
        _ = _ := by
          simpa only [Scheme.Hom.comp_apply] using
            congrArg (fun f => f p) (bZeroQuadChartToRaw_toModified .thirdSlope)
    exact quadChartι_cover _ _ _ _ (bZeroChart1QuadChartι .thirdSlope p) (bZeroQRInclQ o) he

/-- The genuine Q/R intersection on R is EXACTLY the original quadratic w-open. -/
theorem bZeroQuadQR_range_iff (p : BZeroChart1QuadChart .thirdSlope) :
    p ∈ Set.range bZeroQuadQRInclR ↔ bZeroThirdSlopeQuadW ∉ p.asIdeal := by
  erw [bZeroQuadQR_range_raw, bZeroRawQR_range_iff]
  rfl

theorem bZeroQuadQR_range_eq_wOpen :
    Set.range bZeroQuadQRInclR = Set.range bZeroQuadWOpenι := by
  ext p
  rw [bZeroQuadQR_range_iff, bZeroQuadWOpen_range_iff]

/-- An actual scheme isomorphism of the Q/R intersection with D(w) on the original R chart. -/
def bZeroQuadQROverlapWOpenIso :
    BZeroQuadraticQROverlap ≅ Spec (CommRingCat.of BZeroQuadWOpenRing) :=
  IsOpenImmersion.isoOfRangeEq bZeroQuadQRInclR bZeroQuadWOpenι bZeroQuadQR_range_eq_wOpen

theorem bZeroQuadQROverlapWOpenIso_toR :
    bZeroQuadQROverlapWOpenIso.hom ≫ bZeroQuadWOpenι = bZeroQuadQRInclR :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The SAME genuine Q/R overlap, transported into the actual glued R resolution. -/
def bZeroQuadQRInclResolvedR : BZeroQuadraticQROverlap ⟶ BZeroThirdSlopeResolved :=
  bZeroQuadQROverlapWOpenIso.hom ≫ bZeroQuadWOpenResolutionIso.inv ≫ bZeroResolvedWOpenι

instance bZeroQuadQRInclResolvedR_isOpenImmersion :
    IsOpenImmersion bZeroQuadQRInclResolvedR := by
  unfold bZeroQuadQRInclResolvedR
  infer_instance

theorem bZeroQuadQRInclResolvedR_toR :
    bZeroQuadQRInclResolvedR ≫ bZeroResToQuadChart = bZeroQuadQRInclR := by
  simp only [bZeroQuadQRInclResolvedR, Category.assoc]
  rw [← bZeroQuadWOpenResolutionIso_toQuad, Iso.inv_hom_id_assoc,
    bZeroQuadQROverlapWOpenIso_toR]

/-- The transported intersection accounts for ALL resolution points mapping into Q. -/
theorem bZeroQuadQRResolved_preimage :
    bZeroResToQuadChart ⁻¹ᵁ bZeroQuadQRInclR.opensRange =
      bZeroQuadQRInclResolvedR.opensRange := by
  rw [show bZeroQuadQRInclR.opensRange = bZeroQuadWOpenι.opensRange from
    TopologicalSpace.Opens.ext bZeroQuadQR_range_eq_wOpen, bZeroResWOpen_preimage]
  apply TopologicalSpace.Opens.ext
  unfold bZeroQuadQRInclResolvedR
  change Set.range bZeroResolvedWOpenι =
    Set.range (bZeroQuadQROverlapWOpenIso.hom ≫
      bZeroQuadWOpenResolutionIso.inv ≫ bZeroResolvedWOpenι)
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective bZeroQuadQROverlapWOpenIso.hom).range_eq, Set.image_univ,
    Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective bZeroQuadWOpenResolutionIso.inv).range_eq, Set.image_univ]

theorem bZeroQuadQRResolved_isPullback :
    IsPullback (𝟙 BZeroQuadraticQROverlap) bZeroQuadQRInclResolvedR
      bZeroQuadQRInclR bZeroResToQuadChart :=
  IsOpenImmersion.isPullback _ _ _ _ (by simp [bZeroQuadQRInclResolvedR_toR])
    bZeroQuadQRResolved_preimage

/-- ONE family obtained by gluing the actual Q chart with the actual resolved R scheme. -/
abbrev BZeroResolvedQRFamily : Scheme :=
  spanGlued bZeroQuadQRInclQ bZeroQuadQRInclResolvedR

abbrev bZeroResolvedQRInclQ : BZeroChart1QuadChart .thirdX2 ⟶ BZeroResolvedQRFamily :=
  spanι₁ bZeroQuadQRInclQ bZeroQuadQRInclResolvedR

abbrev bZeroResolvedQRInclR : BZeroThirdSlopeResolved ⟶ BZeroResolvedQRFamily :=
  spanι₂ bZeroQuadQRInclQ bZeroQuadQRInclResolvedR

theorem bZeroResolvedQR_overlap_isPullback :
    IsPullback bZeroQuadQRInclQ bZeroQuadQRInclResolvedR
      bZeroResolvedQRInclQ bZeroResolvedQRInclR :=
  span_isPullback _ _

theorem bZeroResolvedQR_maps_compatible :
    bZeroQuadQRInclQ ≫ bZeroChart1QuadChartι .thirdX2 =
      bZeroQuadQRInclResolvedR ≫ bZeroResToQuadFamily := by
  rw [bZeroResToQuadFamily, ← Category.assoc, bZeroQuadQRInclResolvedR_toR]
  exact pullback.condition

def bZeroResolvedQRToQuadFamily : BZeroResolvedQRFamily ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ (bZeroChart1QuadChartι .thirdX2) bZeroResToQuadFamily
    bZeroResolvedQR_maps_compatible

theorem bZeroResolvedQRInclQ_toQuad :
    bZeroResolvedQRInclQ ≫ bZeroResolvedQRToQuadFamily = bZeroChart1QuadChartι .thirdX2 :=
  spanι₁_desc _ _ _ _ _

theorem bZeroResolvedQRInclR_toQuad :
    bZeroResolvedQRInclR ≫ bZeroResolvedQRToQuadFamily = bZeroResToQuadFamily :=
  spanι₂_desc _ _ _ _ _

theorem bZeroResolvedQR_cover (x : BZeroResolvedQRFamily) :
    (∃ q, bZeroResolvedQRInclQ q = x) ∨
      (∃ side p, bZeroResolvedQRInclR (bZeroResι side p) = x) := by
  rcases span_jointly_surjective bZeroQuadQRInclQ bZeroQuadQRInclResolvedR x with h | ⟨r, hr⟩
  · exact Or.inl h
  · obtain ⟨side, p, hp⟩ := bZeroRes_chart_cover r
    exact Or.inr ⟨side, p, by rw [hp, hr]⟩

/-- Every point of the ORIGINAL quadratic Q/R union is lifted, not just closed points. -/
theorem bZeroResolvedQR_surjective_on_union (z : BZeroChart1QuadraticFamily)
    (hz : z ∈ Set.range (bZeroChart1QuadChartι .thirdX2) ∪
      Set.range (bZeroChart1QuadChartι .thirdSlope)) :
    ∃ x : BZeroResolvedQRFamily, bZeroResolvedQRToQuadFamily x = z := by
  rcases hz with ⟨q, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨bZeroResolvedQRInclQ q, congrArg (fun f => f q) bZeroResolvedQRInclQ_toQuad⟩
  · obtain ⟨x, hx⟩ := bZeroResToQuadChart_surjective_points r
    refine ⟨bZeroResolvedQRInclR x, ?_⟩
    rw [← Scheme.Hom.comp_apply, bZeroResolvedQRInclR_toQuad]
    change bZeroChart1QuadChartι .thirdSlope (bZeroResToQuadChart x) = _
    rw [hx]

def bZeroResolvedQRParameter :
    BZeroResolvedQRFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroResolvedQRToQuadFamily ≫ bZeroChart1QuadParameter

def bZeroResolvedQRToGlobal : BZeroResolvedQRFamily ⟶ OriginalPencilGlobalFamily :=
  bZeroResolvedQRToQuadFamily ≫ bZeroChart1QuadToGlobal

theorem bZeroResolvedQR_literal_square :
    bZeroResolvedQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedQRParameter ≫ bZeroIncidenceSquareParameter := by
  simp only [bZeroResolvedQRToGlobal, bZeroResolvedQRParameter,
    Category.assoc, bZeroChart1Quad_literal_square]

def bZeroResolvedQRStructureMap : BZeroResolvedQRFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroResolvedQRToQuadFamily ≫ bZeroChart1QuadStructureMap

set_option backward.isDefEq.respectTransparency false in
theorem bZeroResolvedQRFamily_smooth : Smooth bZeroResolvedQRStructureMap := by
  refine span_of_pieces bZeroQuadQRInclQ bZeroQuadQRInclResolvedR @Smooth _ ?_ ?_
  · change Smooth (bZeroResolvedQRInclQ ≫ bZeroResolvedQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedQRInclQ_toQuad]
    exact bZeroChart1QuadChart_thirdX2_smooth
  · change Smooth (bZeroResolvedQRInclR ≫ bZeroResolvedQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedQRInclR_toQuad]
    simpa only [bZeroChart1QuadStructureMap, bZeroResStructureMap,
      bZeroResParameter, Category.assoc] using bZeroThirdSlopeResolved_smooth

end
end E11Paper1.Chart4

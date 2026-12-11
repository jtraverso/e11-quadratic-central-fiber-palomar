module

public import E11Paper1.Chart4.BZeroPROverlapGate
public import E11Paper1.Chart4.BZeroQRComponentTransport

@[expose] public section

/-!
ONE coherent P/Q/R family: glue the EXISTING P resolution to the EXISTING Q/R
family along the WHOLE P/R preimage and its certified comparison. The two-stage
scheme gluing supplies the actual intersections; no comparison is assumed.
This excludes sparse and does not identify the global normalization/refinement.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroPQRGlueToQR : BZeroPRWholeP ⟶ BZeroResolvedQRFamily :=
  bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResolvedQRInclR

instance : IsOpenImmersion bZeroPQRGlueToQR := by
  unfold bZeroPQRGlueToQR
  infer_instance

abbrev BZeroResolvedPQRFamily : Scheme :=
  spanGlued bZeroPRPreimageP.ι bZeroPQRGlueToQR

abbrev bZeroResolvedPQRInclP : BZeroSecondSlopeResolved ⟶ BZeroResolvedPQRFamily :=
  spanι₁ bZeroPRPreimageP.ι bZeroPQRGlueToQR

abbrev bZeroResolvedPQRInclQR : BZeroResolvedQRFamily ⟶ BZeroResolvedPQRFamily :=
  spanι₂ bZeroPRPreimageP.ι bZeroPQRGlueToQR

theorem bZeroResolvedPQR_overlap_isPullback :
    IsPullback bZeroPRPreimageP.ι bZeroPQRGlueToQR
      bZeroResolvedPQRInclP bZeroResolvedPQRInclQR := span_isPullback _ _

abbrev bZeroResolvedPQRInclR : BZeroThirdSlopeResolved ⟶ BZeroResolvedPQRFamily :=
  bZeroResolvedQRInclR ≫ bZeroResolvedPQRInclQR

abbrev bZeroResolvedPQRInclQ : BZeroChart1QuadChart .thirdX2 ⟶ BZeroResolvedPQRFamily :=
  bZeroResolvedQRInclQ ≫ bZeroResolvedPQRInclQR

/-- The WHOLE certified P/R comparison is still the actual intersection in P/Q/R. -/
theorem bZeroResolvedPQR_PR_isPullback :
    IsPullback bZeroPRPreimageP.ι (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι)
      bZeroResolvedPQRInclP bZeroResolvedPQRInclR := by
  have h := bZeroResolvedPQR_overlap_isPullback
  have hw : bZeroPRPreimageP.ι ≫ bZeroResolvedPQRInclP =
      (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι) ≫ bZeroResolvedPQRInclR := by
    simpa only [bZeroPQRGlueToQR, bZeroResolvedPQRInclR, Category.assoc] using h.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => h.lift s.fst (s.snd ≫ bZeroResolvedQRInclR)
      (by simpa only [bZeroResolvedPQRInclR, Category.assoc] using s.condition)) ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    apply (cancel_mono bZeroResolvedQRInclR).mp
    simpa only [bZeroPQRGlueToQR, Category.assoc] using
      h.lift_snd s.fst (s.snd ≫ bZeroResolvedQRInclR) _
  · intro s m hm _
    apply (cancel_mono bZeroPRPreimageP.ι).mp
    exact hm.trans (h.lift_fst _ _ _).symm

/-- The existing complete Q/R intersection is preserved inside the SAME final family. -/
theorem bZeroResolvedPQR_QR_isPullback :
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedPQRInclQ bZeroResolvedPQRInclR := by
  have h := bZeroQRResolvedOverlap_isPullback
  have hw : bZeroQRWToQ ≫ bZeroResolvedPQRInclQ =
      bZeroResolvedWOpenι ≫ bZeroResolvedPQRInclR := by
    simpa only [bZeroResolvedPQRInclQ, bZeroResolvedPQRInclR, Category.assoc] using
      congrArg (fun f => f ≫ bZeroResolvedPQRInclQR) h.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => h.lift s.fst s.snd
      ((cancel_mono bZeroResolvedPQRInclQR).mp (by
        simpa only [bZeroResolvedPQRInclQ, bZeroResolvedPQRInclR, Category.assoc]
          using s.condition))) ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    exact h.lift_snd _ _ _
  · intro s m hm _
    apply (cancel_mono bZeroQRWToQ).mp
    exact hm.trans (h.lift_fst _ _ _).symm

/-- The ACTUAL entire P/Q intersection, not a selected dense open. -/
abbrev BZeroResolvedPQOverlap : Scheme :=
  pullback bZeroResolvedPQRInclP bZeroResolvedPQRInclQ

def bZeroResolvedPQToPR : BZeroResolvedPQOverlap ⟶ BZeroPRWholeP :=
  bZeroResolvedPQR_overlap_isPullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ bZeroResolvedQRInclQ)
    (by simpa only [bZeroResolvedPQRInclQ, Category.assoc] using pullback.condition)

theorem bZeroResolvedPQToPR_toP :
    bZeroResolvedPQToPR ≫ bZeroPRPreimageP.ι =
      pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ :=
  bZeroResolvedPQR_overlap_isPullback.lift_fst _ _ _

theorem bZeroResolvedPQToPR_toQR :
    bZeroResolvedPQToPR ≫ bZeroPQRGlueToQR =
      pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedQRInclQ :=
  bZeroResolvedPQR_overlap_isPullback.lift_snd _ _ _

def bZeroResolvedPQToR : BZeroResolvedPQOverlap ⟶ BZeroThirdSlopeResolved :=
  bZeroResolvedPQToPR ≫ bZeroPRIso.hom ≫ bZeroPRPreimageR.ι

/-- ALL of P/Q factors through R, so all three routes commute on the actual
triple locus of this SAME iterated gluing. No point or component is discarded. -/
theorem bZeroResolvedPQ_triple_compatible :
    bZeroResolvedPQToR ≫ bZeroResolvedPQRInclR =
      pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedPQRInclP ∧
    bZeroResolvedPQToR ≫ bZeroResolvedPQRInclR =
      pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedPQRInclQ := by
  have h : bZeroResolvedPQToR ≫ bZeroResolvedPQRInclR =
      pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedPQRInclQ := by
    simpa only [bZeroResolvedPQToR, bZeroResolvedPQRInclR, bZeroResolvedPQRInclQ,
      bZeroPQRGlueToQR, Category.assoc] using
      congrArg (fun f => f ≫ bZeroResolvedPQRInclQR) bZeroResolvedPQToPR_toQR
  exact ⟨h.trans pullback.condition.symm, h⟩

theorem bZeroResolvedPQR_maps_compatible :
    bZeroPRPreimageP.ι ≫ bZeroSSToQuadFamily =
      bZeroPQRGlueToQR ≫ bZeroResolvedQRToQuadFamily := by
  rw [bZeroPQRGlueToQR, Category.assoc, Category.assoc,
    bZeroResolvedQRInclR_toQuad, bZeroPRIso_quadFamily]

def bZeroResolvedPQRToQuadFamily : BZeroResolvedPQRFamily ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ bZeroSSToQuadFamily bZeroResolvedQRToQuadFamily
    bZeroResolvedPQR_maps_compatible

theorem bZeroResolvedPQRInclP_toQuad :
    bZeroResolvedPQRInclP ≫ bZeroResolvedPQRToQuadFamily = bZeroSSToQuadFamily :=
  spanι₁_desc _ _ _ _ _

theorem bZeroResolvedPQRInclQR_toQuad :
    bZeroResolvedPQRInclQR ≫ bZeroResolvedPQRToQuadFamily = bZeroResolvedQRToQuadFamily :=
  spanι₂_desc _ _ _ _ _

abbrev BZeroPQRChart := BZeroSSChart ⊕ BZeroQRChart

def BZeroPQRChartRing : BZeroPQRChart → Type
  | .inl c => BZeroSSChartRing c
  | .inr c => BZeroQRChartRing c

instance (c : BZeroPQRChart) : CommRing (BZeroPQRChartRing c) := by
  cases c <;> dsimp [BZeroPQRChartRing] <;> infer_instance

instance (c : BZeroPQRChart) : Algebra ℂ (BZeroPQRChartRing c) := by
  cases c <;> dsimp [BZeroPQRChartRing] <;> infer_instance

def bZeroPQRChartι : (c : BZeroPQRChart) →
    Spec (CommRingCat.of (BZeroPQRChartRing c)) ⟶ BZeroResolvedPQRFamily
  | .inl c => bZeroSSι c ≫ bZeroResolvedPQRInclP
  | .inr c => bZeroQRChartι c ≫ bZeroResolvedPQRInclQR

set_option backward.isDefEq.respectTransparency false in
instance (c : BZeroPQRChart) : IsOpenImmersion (bZeroPQRChartι c) := by
  cases c <;> dsimp [bZeroPQRChartι] <;> infer_instance

theorem bZeroPQRChart_cover (x : BZeroResolvedPQRFamily) :
    ∃ c y, bZeroPQRChartι c y = x := by
  rcases span_jointly_surjective bZeroPRPreimageP.ι bZeroPQRGlueToQR x with ⟨p, hp⟩ | ⟨q, hq⟩
  · obtain ⟨c, y, hy⟩ := bZeroSS_chart_cover p
    exact ⟨.inl c, y, by change bZeroResolvedPQRInclP (bZeroSSι c y) = x; rw [hy, hp]⟩
  · obtain ⟨c, y, hy⟩ := bZeroQRChart_cover q
    exact ⟨.inr c, y, by change bZeroResolvedPQRInclQR (bZeroQRChartι c y) = x; rw [hy, hq]⟩

theorem bZeroResolvedPQR_surjective_on_union (z : BZeroChart1QuadraticFamily)
    (hz : z ∈ Set.range (bZeroChart1QuadChartι .secondSlope) ∪
      (Set.range (bZeroChart1QuadChartι .thirdX2) ∪
        Set.range (bZeroChart1QuadChartι .thirdSlope))) :
    ∃ x : BZeroResolvedPQRFamily, bZeroResolvedPQRToQuadFamily x = z := by
  rcases hz with ⟨p, rfl⟩ | hqr
  · obtain ⟨x, hx⟩ := bZeroSSToQuadChart_surjective_points p
    refine ⟨bZeroResolvedPQRInclP x, ?_⟩
    rw [← Scheme.Hom.comp_apply, bZeroResolvedPQRInclP_toQuad]
    change bZeroChart1QuadChartι .secondSlope (bZeroSSToQuadChart x) = _
    rw [hx]
  · obtain ⟨x, hx⟩ := bZeroResolvedQR_surjective_on_union z hqr
    exact ⟨bZeroResolvedPQRInclQR x, by
      rw [← Scheme.Hom.comp_apply, bZeroResolvedPQRInclQR_toQuad]; exact hx⟩

def bZeroResolvedPQRParameter :
    BZeroResolvedPQRFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroResolvedPQRToQuadFamily ≫ bZeroChart1QuadParameter

def bZeroResolvedPQRToGlobal : BZeroResolvedPQRFamily ⟶ OriginalPencilGlobalFamily :=
  bZeroResolvedPQRToQuadFamily ≫ bZeroChart1QuadToGlobal

theorem bZeroResolvedPQR_literal_square :
    bZeroResolvedPQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedPQRParameter ≫ bZeroIncidenceSquareParameter := by
  simp only [bZeroResolvedPQRToGlobal, bZeroResolvedPQRParameter,
    Category.assoc, bZeroChart1Quad_literal_square]

def bZeroResolvedPQRStructureMap : BZeroResolvedPQRFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroResolvedPQRToQuadFamily ≫ bZeroChart1QuadStructureMap

set_option backward.isDefEq.respectTransparency false in
theorem bZeroResolvedPQRFamily_smooth : Smooth bZeroResolvedPQRStructureMap := by
  refine span_of_pieces bZeroPRPreimageP.ι bZeroPQRGlueToQR @Smooth _ ?_ ?_
  · change Smooth (bZeroResolvedPQRInclP ≫ bZeroResolvedPQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedPQRInclP_toQuad]
    simpa only [bZeroSSStructureMap, bZeroSSParameter, bZeroChart1QuadStructureMap,
      Category.assoc] using bZeroSecondSlopeResolved_smooth
  · change Smooth (bZeroResolvedPQRInclQR ≫ bZeroResolvedPQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedPQRInclQR_toQuad]
    exact bZeroResolvedQRFamily_smooth

def bZeroPQRFiberEq : (c : BZeroPQRChart) → BZeroPQRChartRing c
  | .inl c => bZeroSSFiberEq c
  | .inr c => bZeroQRFiberEq c

theorem bZeroPQRChartι_parameter (c : BZeroPQRChart) :
    bZeroPQRChartι c ≫ bZeroResolvedPQRParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroPQRFiberEq c))) := by
  cases c with
  | inl c =>
    change (bZeroSSι c ≫ bZeroResolvedPQRInclP) ≫
      (bZeroResolvedPQRToQuadFamily ≫ bZeroChart1QuadParameter) = _
    rw [Category.assoc, ← Category.assoc bZeroResolvedPQRInclP,
      bZeroResolvedPQRInclP_toQuad]
    exact bZeroSSι_parameter c
  | inr c =>
    change (bZeroQRChartι c ≫ bZeroResolvedPQRInclQR) ≫
      (bZeroResolvedPQRToQuadFamily ≫ bZeroChart1QuadParameter) = _
    rw [Category.assoc, ← Category.assoc bZeroResolvedPQRInclQR,
      bZeroResolvedPQRInclQR_toQuad]
    exact bZeroQRChartι_parameter c

abbrev BZeroResolvedPQRZeroFiber : Scheme :=
  pullback bZeroResolvedPQRParameter (polynomialZeroLocusι ℂ)

def bZeroPQRZeroFiberι (c : BZeroPQRChart) :
    Spec (CommRingCat.of (BZeroPQRChartRing c ⧸ Ideal.span {bZeroPQRFiberEq c})) ⟶
      BZeroResolvedPQRZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroPQRChartι c) (bZeroPQRChartι_parameter c)

instance (c : BZeroPQRChart) : IsOpenImmersion (bZeroPQRZeroFiberι c) := by
  unfold bZeroPQRZeroFiberι
  infer_instance

theorem bZeroPQRZeroFiberι_toFamily (c : BZeroPQRChart) :
    bZeroPQRZeroFiberι c ≫ pullback.fst bZeroResolvedPQRParameter (polynomialZeroLocusι ℂ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroPQRFiberEq c}))) ≫
        bZeroPQRChartι c := principalChartZeroFiberι_comp _ _ _ _

theorem bZeroPQRZeroFiber_cover (z : BZeroResolvedPQRZeroFiber) :
    ∃ c y, bZeroPQRZeroFiberι c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroPQRChart_cover
    (pullback.fst bZeroResolvedPQRParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

theorem bZeroPQRFiberChart_isReduced (c : BZeroPQRChart) :
    _root_.IsReduced (BZeroPQRChartRing c ⧸ Ideal.span {bZeroPQRFiberEq c}) := by
  cases c with
  | inl c => exact bZeroSSFiberChart_isReduced c
  | inr c => exact bZeroQRFiberChart_isReduced c

theorem bZeroResolvedPQRZeroFiber_isReduced : AlgebraicGeometry.IsReduced BZeroResolvedPQRZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroPQRChartRing c ⧸ Ideal.span {bZeroPQRFiberEq c}) :=
    bZeroPQRFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ bZeroPQRZeroFiberι bZeroPQRZeroFiber_cover

def BZeroPQRComponent : BZeroPQRChart → Type
  | .inl _ => BZeroSSComponent
  | .inr _ => BZeroResComponent

instance (c : BZeroPQRChart) : DecidableEq (BZeroPQRComponent c) := by
  cases c <;> dsimp [BZeroPQRComponent] <;> infer_instance

def bZeroPQRLabels : (c : BZeroPQRChart) → Finset (BZeroPQRComponent c)
  | .inl c => bZeroSSLabels c
  | .inr c => bZeroQRCommonLabels c

def bZeroPQRComponentEq : (c : BZeroPQRChart) → BZeroPQRComponent c → BZeroPQRChartRing c
  | .inl c => bZeroSSComponentEq c
  | .inr c => bZeroQRCommonEq c

theorem bZeroPQRFiberEq_span (c : BZeroPQRChart) :
    Ideal.span {bZeroPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroPQRLabels c, bZeroPQRComponentEq c r} := by
  cases c with
  | inl c => exact (bZeroSSFiberEq_span c).1
  | inr c => exact bZeroQRCommonFiber_span c

set_option backward.isDefEq.respectTransparency false in
theorem bZeroPQR_isStrictNormalCrossingsAt (c : BZeroPQRChart)
    (p : Ideal (BZeroPQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroPQRLabels c) (bZeroPQRComponentEq c) p := by
  cases c with
  | inl c => exact bZeroSS_isStrictNormalCrossingsAt c p
  | inr c => exact bZeroQRCommon_isStrictNormalCrossingsAt c p

theorem bZeroResolvedPQRFamily_complete :
    IsPullback bZeroPRPreimageP.ι bZeroPQRGlueToQR
      bZeroResolvedPQRInclP bZeroResolvedPQRInclQR ∧
    IsPullback bZeroPRPreimageP.ι (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι)
      bZeroResolvedPQRInclP bZeroResolvedPQRInclR ∧
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedPQRInclQ bZeroResolvedPQRInclR ∧
    (bZeroResolvedPQToR ≫ bZeroResolvedPQRInclR =
      pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedPQRInclP ∧
    bZeroResolvedPQToR ≫ bZeroResolvedPQRInclR =
      pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedPQRInclQ) ∧
    Smooth bZeroResolvedPQRStructureMap ∧
    AlgebraicGeometry.IsReduced BZeroResolvedPQRZeroFiber ∧
    (∀ x : BZeroResolvedPQRFamily, ∃ c y, bZeroPQRChartι c y = x) ∧
    (∀ z : BZeroResolvedPQRZeroFiber, ∃ c y, bZeroPQRZeroFiberι c y = z) ∧
    (∀ c, Ideal.span {bZeroPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroPQRLabels c, bZeroPQRComponentEq c r}) ∧
    (∀ c (p : Ideal (BZeroPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroPQRLabels c) (bZeroPQRComponentEq c) p) ∧
    (bZeroResolvedPQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedPQRParameter ≫ bZeroIncidenceSquareParameter) :=
  ⟨bZeroResolvedPQR_overlap_isPullback, bZeroResolvedPQR_PR_isPullback,
    bZeroResolvedPQR_QR_isPullback, bZeroResolvedPQ_triple_compatible,
    bZeroResolvedPQRFamily_smooth,
    bZeroResolvedPQRZeroFiber_isReduced, bZeroPQRChart_cover, bZeroPQRZeroFiber_cover,
    bZeroPQRFiberEq_span, fun c p _ => bZeroPQR_isStrictNormalCrossingsAt c p,
    bZeroResolvedPQR_literal_square⟩

end
end E11Paper1.Chart4

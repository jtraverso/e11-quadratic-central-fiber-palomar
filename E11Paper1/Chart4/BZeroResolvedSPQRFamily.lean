module

public import E11Paper1.Chart4.BZeroSPOverlapGate
public import E11Paper1.Chart4.BZeroResolvedPQRFamily

@[expose] public section

/-! One S/P/Q/R family, using the certified WHOLE S/P preimages.
The target is the existing local quadratic family, not the global normalization.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroSPQRGlueToPQR : BZeroSPWholeS ⟶ BZeroResolvedPQRFamily :=
  bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroResolvedPQRInclP

instance : IsOpenImmersion bZeroSPQRGlueToPQR := by
  unfold bZeroSPQRGlueToPQR
  infer_instance

abbrev BZeroResolvedSPQRFamily : Scheme :=
  spanGlued bZeroSPPreimageS.ι bZeroSPQRGlueToPQR

abbrev bZeroResolvedSPQRInclS : BZeroSparseResolved ⟶ BZeroResolvedSPQRFamily :=
  spanι₁ bZeroSPPreimageS.ι bZeroSPQRGlueToPQR

abbrev bZeroResolvedSPQRInclPQR : BZeroResolvedPQRFamily ⟶ BZeroResolvedSPQRFamily :=
  spanι₂ bZeroSPPreimageS.ι bZeroSPQRGlueToPQR

abbrev bZeroResolvedSPQRInclP : BZeroSecondSlopeResolved ⟶ BZeroResolvedSPQRFamily :=
  bZeroResolvedPQRInclP ≫ bZeroResolvedSPQRInclPQR

abbrev bZeroResolvedSPQRInclR : BZeroThirdSlopeResolved ⟶ BZeroResolvedSPQRFamily :=
  bZeroResolvedPQRInclR ≫ bZeroResolvedSPQRInclPQR

abbrev bZeroResolvedSPQRInclQ : BZeroChart1QuadChart .thirdX2 ⟶ BZeroResolvedSPQRFamily :=
  bZeroResolvedPQRInclQ ≫ bZeroResolvedSPQRInclPQR

theorem bZeroResolvedSPQR_overlap_isPullback :
    IsPullback bZeroSPPreimageS.ι bZeroSPQRGlueToPQR
      bZeroResolvedSPQRInclS bZeroResolvedSPQRInclPQR := span_isPullback _ _

theorem bZeroResolvedSPQR_SP_isPullback :
    IsPullback bZeroSPPreimageS.ι (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι)
      bZeroResolvedSPQRInclS bZeroResolvedSPQRInclP := by
  have h := bZeroResolvedSPQR_overlap_isPullback
  have hw : bZeroSPPreimageS.ι ≫ bZeroResolvedSPQRInclS =
      (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι) ≫ bZeroResolvedSPQRInclP := by
    simpa only [bZeroSPQRGlueToPQR, bZeroResolvedSPQRInclP, Category.assoc] using h.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => h.lift s.fst (s.snd ≫ bZeroResolvedPQRInclP)
      (by simpa only [bZeroResolvedSPQRInclP, Category.assoc] using s.condition)) ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    apply (cancel_mono bZeroResolvedPQRInclP).mp
    simpa only [bZeroSPQRGlueToPQR, Category.assoc] using
      h.lift_snd s.fst (s.snd ≫ bZeroResolvedPQRInclP) _
  · intro s m hm _
    apply (cancel_mono bZeroSPPreimageS.ι).mp
    exact hm.trans (h.lift_fst _ _ _).symm

/-- A monic open embedding of the ambient family preserves actual intersections. -/
private theorem spqr_postcompose_pullback {W X Y Z T : Scheme}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (m : Z ⟶ T) [Mono m] :
    IsPullback a b (f ≫ m) (g ≫ m) := by
  have hw : a ≫ (f ≫ m) = b ≫ (g ≫ m) := by
    simpa only [Category.assoc] using congrArg (fun k => k ≫ m) h.w
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => h.lift s.fst s.snd ((cancel_mono m).mp (by
      simpa only [Category.assoc] using s.condition))) ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    exact h.lift_snd _ _ _
  · intro s k hk₁ hk₂
    exact h.hom_ext (hk₁.trans (h.lift_fst _ _ _).symm)
      (hk₂.trans (h.lift_snd _ _ _).symm)

theorem bZeroResolvedSPQR_PR_isPullback :
    IsPullback bZeroPRPreimageP.ι (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι)
      bZeroResolvedSPQRInclP bZeroResolvedSPQRInclR :=
  spqr_postcompose_pullback bZeroResolvedPQR_PR_isPullback bZeroResolvedSPQRInclPQR

theorem bZeroResolvedSPQR_QR_isPullback :
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedSPQRInclQ bZeroResolvedSPQRInclR :=
  spqr_postcompose_pullback bZeroResolvedPQR_QR_isPullback bZeroResolvedSPQRInclPQR

theorem bZeroResolvedSPQR_PQ_isPullback :
    IsPullback (pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ)
      (pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ)
      bZeroResolvedSPQRInclP bZeroResolvedSPQRInclQ :=
  spqr_postcompose_pullback (IsPullback.of_hasPullback _ _) bZeroResolvedSPQRInclPQR

theorem bZeroResolvedSPQR_PQ_triple_compatible :
    bZeroResolvedPQToR ≫ bZeroResolvedSPQRInclR =
      pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedSPQRInclP ∧
    bZeroResolvedPQToR ≫ bZeroResolvedSPQRInclR =
      pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ ≫ bZeroResolvedSPQRInclQ := by
  constructor
  · simpa only [bZeroResolvedSPQRInclR, bZeroResolvedSPQRInclP, Category.assoc] using
      congrArg (fun f => f ≫ bZeroResolvedSPQRInclPQR) bZeroResolvedPQ_triple_compatible.1
  · simpa only [bZeroResolvedSPQRInclR, bZeroResolvedSPQRInclQ, Category.assoc] using
      congrArg (fun f => f ≫ bZeroResolvedSPQRInclPQR) bZeroResolvedPQ_triple_compatible.2

/-- Every S/Q or S/R intersection is the entire canonical pullback, not a dense subset. -/
abbrev BZeroResolvedSXOverlap {X : Scheme} (i : X ⟶ BZeroResolvedPQRFamily) : Scheme :=
  pullback bZeroResolvedSPQRInclS (i ≫ bZeroResolvedSPQRInclPQR)

def bZeroResolvedSXToSP {X : Scheme} (i : X ⟶ BZeroResolvedPQRFamily) :
    BZeroResolvedSXOverlap i ⟶ BZeroSPWholeS :=
  bZeroResolvedSPQR_overlap_isPullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ i)
    (by simpa only [Category.assoc] using pullback.condition)

def bZeroResolvedSXToP {X : Scheme} (i : X ⟶ BZeroResolvedPQRFamily) :
    BZeroResolvedSXOverlap i ⟶ BZeroSecondSlopeResolved :=
  bZeroResolvedSXToSP i ≫ bZeroSPIso.hom ≫ bZeroSPPreimageP.ι

set_option backward.isDefEq.respectTransparency false in
theorem bZeroResolvedSX_triple_compatible {X : Scheme}
    (i : X ⟶ BZeroResolvedPQRFamily) :
    bZeroResolvedSXToP i ≫ bZeroResolvedSPQRInclP =
      pullback.fst bZeroResolvedSPQRInclS (i ≫ bZeroResolvedSPQRInclPQR) ≫
        bZeroResolvedSPQRInclS ∧
    bZeroResolvedSXToP i ≫ bZeroResolvedSPQRInclP =
      pullback.snd bZeroResolvedSPQRInclS (i ≫ bZeroResolvedSPQRInclPQR) ≫
        (i ≫ bZeroResolvedSPQRInclPQR) := by
  have h : bZeroResolvedSXToP i ≫ bZeroResolvedSPQRInclP =
      pullback.snd bZeroResolvedSPQRInclS (i ≫ bZeroResolvedSPQRInclPQR) ≫
        (i ≫ bZeroResolvedSPQRInclPQR) := by
    have hs : bZeroResolvedSXToSP i ≫ bZeroSPQRGlueToPQR =
        pullback.snd bZeroResolvedSPQRInclS (i ≫ bZeroResolvedSPQRInclPQR) ≫ i :=
      bZeroResolvedSPQR_overlap_isPullback.lift_snd
        (pullback.fst _ _) (pullback.snd _ _ ≫ i) _
    have hs' := congrArg (fun f => f ≫ bZeroResolvedSPQRInclPQR) hs
    simp only [bZeroSPQRGlueToPQR, Category.assoc] at hs'
    unfold bZeroResolvedSXToP
    simp only [bZeroResolvedSPQRInclP, Category.assoc]
    exact hs'
  exact ⟨h.trans pullback.condition.symm, h⟩

theorem bZeroResolvedSPQR_maps_compatible :
    bZeroSPPreimageS.ι ≫ bZeroSpToQuadFamily =
      bZeroSPQRGlueToPQR ≫ bZeroResolvedPQRToQuadFamily := by
  rw [bZeroSPQRGlueToPQR, Category.assoc, Category.assoc,
    bZeroResolvedPQRInclP_toQuad, bZeroSPIso_quadFamily]

def bZeroResolvedSPQRToQuadFamily : BZeroResolvedSPQRFamily ⟶ BZeroChart1QuadraticFamily :=
  spanDesc _ _ bZeroSpToQuadFamily bZeroResolvedPQRToQuadFamily
    bZeroResolvedSPQR_maps_compatible

theorem bZeroResolvedSPQRInclS_toQuad :
    bZeroResolvedSPQRInclS ≫ bZeroResolvedSPQRToQuadFamily = bZeroSpToQuadFamily :=
  spanι₁_desc _ _ _ _ _

theorem bZeroResolvedSPQRInclPQR_toQuad :
    bZeroResolvedSPQRInclPQR ≫ bZeroResolvedSPQRToQuadFamily = bZeroResolvedPQRToQuadFamily :=
  spanι₂_desc _ _ _ _ _

theorem bZeroResolvedSPQR_surjective_points (z : BZeroChart1QuadraticFamily) :
    ∃ x : BZeroResolvedSPQRFamily, bZeroResolvedSPQRToQuadFamily x = z := by
  obtain ⟨c, y, hy⟩ := bZeroChart1QuadChart_cover z
  have hs (hz : z ∈ Set.range (bZeroChart1QuadChartι .sparse)) :=
    bZeroSpToQuadFamily_onto_chart z hz
  have hp (hz : z ∈ Set.range (bZeroChart1QuadChartι .secondSlope) ∪
      (Set.range (bZeroChart1QuadChartι .thirdX2) ∪
        Set.range (bZeroChart1QuadChartι .thirdSlope))) :=
    bZeroResolvedPQR_surjective_on_union z hz
  have ls (h : ∃ x, bZeroSpToQuadFamily x = z) :
      ∃ x, bZeroResolvedSPQRToQuadFamily x = z := by
    obtain ⟨x, hx⟩ := h
    exact ⟨bZeroResolvedSPQRInclS x, by
      rw [← Scheme.Hom.comp_apply, bZeroResolvedSPQRInclS_toQuad]; exact hx⟩
  have lp (h : ∃ x, bZeroResolvedPQRToQuadFamily x = z) :
      ∃ x, bZeroResolvedSPQRToQuadFamily x = z := by
    obtain ⟨x, hx⟩ := h
    exact ⟨bZeroResolvedSPQRInclPQR x, by
      rw [← Scheme.Hom.comp_apply, bZeroResolvedSPQRInclPQR_toQuad]; exact hx⟩
  cases c with
  | sparse => exact ls (hs ⟨y, hy⟩)
  | secondSlope => exact lp (hp (Or.inl ⟨y, hy⟩))
  | thirdX2 => exact lp (hp (Or.inr (Or.inl ⟨y, hy⟩)))
  | thirdSlope => exact lp (hp (Or.inr (Or.inr ⟨y, hy⟩)))

def bZeroResolvedSPQRParameter :
    BZeroResolvedSPQRFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroResolvedSPQRToQuadFamily ≫ bZeroChart1QuadParameter

def bZeroResolvedSPQRToGlobal : BZeroResolvedSPQRFamily ⟶ OriginalPencilGlobalFamily :=
  bZeroResolvedSPQRToQuadFamily ≫ bZeroChart1QuadToGlobal

theorem bZeroResolvedSPQR_literal_square :
    bZeroResolvedSPQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedSPQRParameter ≫ bZeroIncidenceSquareParameter := by
  simp only [bZeroResolvedSPQRToGlobal, bZeroResolvedSPQRParameter,
    Category.assoc, bZeroChart1Quad_literal_square]

def bZeroResolvedSPQRStructureMap : BZeroResolvedSPQRFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroResolvedSPQRToQuadFamily ≫ bZeroChart1QuadStructureMap

set_option backward.isDefEq.respectTransparency false in
theorem bZeroResolvedSPQRFamily_smooth : Smooth bZeroResolvedSPQRStructureMap := by
  refine span_of_pieces bZeroSPPreimageS.ι bZeroSPQRGlueToPQR @Smooth _ ?_ ?_
  · change Smooth (bZeroResolvedSPQRInclS ≫ bZeroResolvedSPQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedSPQRInclS_toQuad]
    simpa only [bZeroSpStructureMap, bZeroSpParameter, bZeroChart1QuadStructureMap,
      Category.assoc] using bZeroSparseResolved_smooth
  · change Smooth (bZeroResolvedSPQRInclPQR ≫ bZeroResolvedSPQRToQuadFamily ≫
      bZeroChart1QuadStructureMap)
    rw [← Category.assoc, bZeroResolvedSPQRInclPQR_toQuad]
    exact bZeroResolvedPQRFamily_smooth

abbrev BZeroSPQRChart := BZeroSpChart ⊕ BZeroPQRChart

instance : Fintype BZeroSPQRChart where
  elems := (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    {.inr (.inl .u1), .inr (.inl .u2), .inr (.inl .u3), .inr (.inl .u4),
      .inr (.inr none), .inr (.inr (some .w)), .inr (.inr (some .s))}
  complete c := by
    rcases c with s | p
    · simp
    · rcases p with p | q
      · cases p <;> simp
      · cases q with
        | none => simp
        | some r => cases r <;> simp

theorem bZeroSPQRChart_card : Fintype.card BZeroSPQRChart = 15 := by decide

def BZeroSPQRChartRing : BZeroSPQRChart → Type
  | .inl c => BZeroSpChartRing c
  | .inr c => BZeroPQRChartRing c

instance (c : BZeroSPQRChart) : CommRing (BZeroSPQRChartRing c) := by
  cases c <;> dsimp [BZeroSPQRChartRing] <;> infer_instance

instance (c : BZeroSPQRChart) : Algebra ℂ (BZeroSPQRChartRing c) := by
  cases c <;> dsimp [BZeroSPQRChartRing] <;> infer_instance

def bZeroSPQRChartι : (c : BZeroSPQRChart) →
    Spec (CommRingCat.of (BZeroSPQRChartRing c)) ⟶ BZeroResolvedSPQRFamily
  | .inl c => bZeroSpι c ≫ bZeroResolvedSPQRInclS
  | .inr c => bZeroPQRChartι c ≫ bZeroResolvedSPQRInclPQR

set_option backward.isDefEq.respectTransparency false in
instance (c : BZeroSPQRChart) : IsOpenImmersion (bZeroSPQRChartι c) := by
  cases c <;> dsimp [bZeroSPQRChartι] <;> infer_instance

theorem bZeroSPQRChart_cover (x : BZeroResolvedSPQRFamily) :
    ∃ c y, bZeroSPQRChartι c y = x := by
  rcases span_jointly_surjective bZeroSPPreimageS.ι bZeroSPQRGlueToPQR x with ⟨s, hs⟩ | ⟨p, hp⟩
  · obtain ⟨c, y, hy⟩ := bZeroSp_chart_cover s
    exact ⟨.inl c, y, by change bZeroResolvedSPQRInclS (bZeroSpι c y) = x; rw [hy, hs]⟩
  · obtain ⟨c, y, hy⟩ := bZeroPQRChart_cover p
    exact ⟨.inr c, y, by change bZeroResolvedSPQRInclPQR (bZeroPQRChartι c y) = x; rw [hy, hp]⟩

def bZeroSPQRFiberEq : (c : BZeroSPQRChart) → BZeroSPQRChartRing c
  | .inl c => bZeroSpFiberEq c
  | .inr c => bZeroPQRFiberEq c

theorem bZeroSPQRChartι_parameter (c : BZeroSPQRChart) :
    bZeroSPQRChartι c ≫ bZeroResolvedSPQRParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroSPQRFiberEq c))) := by
  cases c with
  | inl c =>
    change (bZeroSpι c ≫ bZeroResolvedSPQRInclS) ≫
      (bZeroResolvedSPQRToQuadFamily ≫ bZeroChart1QuadParameter) = _
    rw [Category.assoc, ← Category.assoc bZeroResolvedSPQRInclS,
      bZeroResolvedSPQRInclS_toQuad]
    exact bZeroSpι_parameter c
  | inr c =>
    change (bZeroPQRChartι c ≫ bZeroResolvedSPQRInclPQR) ≫
      (bZeroResolvedSPQRToQuadFamily ≫ bZeroChart1QuadParameter) = _
    rw [Category.assoc, ← Category.assoc bZeroResolvedSPQRInclPQR,
      bZeroResolvedSPQRInclPQR_toQuad]
    exact bZeroPQRChartι_parameter c

abbrev BZeroResolvedSPQRZeroFiber : Scheme :=
  pullback bZeroResolvedSPQRParameter (polynomialZeroLocusι ℂ)

def bZeroSPQRZeroFiberι (c : BZeroSPQRChart) :
    Spec (CommRingCat.of (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRFiberEq c})) ⟶
      BZeroResolvedSPQRZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroSPQRChartι c) (bZeroSPQRChartι_parameter c)

instance (c : BZeroSPQRChart) : IsOpenImmersion (bZeroSPQRZeroFiberι c) := by
  unfold bZeroSPQRZeroFiberι
  infer_instance

theorem bZeroSPQRZeroFiber_cover (z : BZeroResolvedSPQRZeroFiber) :
    ∃ c y, bZeroSPQRZeroFiberι c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroSPQRChart_cover
    (pullback.fst bZeroResolvedSPQRParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

theorem bZeroSPQRFiberChart_isReduced (c : BZeroSPQRChart) :
    _root_.IsReduced (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRFiberEq c}) := by
  cases c with
  | inl c => exact bZeroSpFiberChart_isReduced c
  | inr c => exact bZeroPQRFiberChart_isReduced c

theorem bZeroResolvedSPQRZeroFiber_isReduced :
    AlgebraicGeometry.IsReduced BZeroResolvedSPQRZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroSPQRChartRing c ⧸ Ideal.span {bZeroSPQRFiberEq c}) :=
    bZeroSPQRFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ bZeroSPQRZeroFiberι bZeroSPQRZeroFiber_cover

def BZeroSPQRComponent : BZeroSPQRChart → Type
  | .inl _ => BZeroSpRay
  | .inr c => BZeroPQRComponent c

instance (c : BZeroSPQRChart) : DecidableEq (BZeroSPQRComponent c) := by
  cases c <;> dsimp [BZeroSPQRComponent] <;> infer_instance

def bZeroSPQRLabels : (c : BZeroSPQRChart) → Finset (BZeroSPQRComponent c)
  | .inl c => bZeroSpLabels c
  | .inr c => bZeroPQRLabels c

def bZeroSPQRComponentEq : (c : BZeroSPQRChart) →
    BZeroSPQRComponent c → BZeroSPQRChartRing c
  | .inl c => bZeroSpComponentEq c
  | .inr c => bZeroPQRComponentEq c

theorem bZeroSPQRFiberEq_span (c : BZeroSPQRChart) :
    Ideal.span {bZeroSPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroSPQRLabels c, bZeroSPQRComponentEq c r} := by
  cases c with
  | inl c => exact bZeroSpFiberEq_span c
  | inr c => exact bZeroPQRFiberEq_span c

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSPQR_isStrictNormalCrossingsAt (c : BZeroSPQRChart)
    (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p := by
  cases c with
  | inl c => exact bZeroSp_isStrictNormalCrossingsAt c p
  | inr c => exact bZeroPQR_isStrictNormalCrossingsAt c p

/-- A closed local consumer: no gluing, coverage, smoothness or SNC hypotheses.
It makes no normalization or global-sector identification claim. -/
theorem bZeroResolvedSPQRFamily_complete :
    IsPullback bZeroSPPreimageS.ι bZeroSPQRGlueToPQR
      bZeroResolvedSPQRInclS bZeroResolvedSPQRInclPQR ∧
    IsPullback bZeroSPPreimageS.ι (bZeroSPIso.hom ≫ bZeroSPPreimageP.ι)
      bZeroResolvedSPQRInclS bZeroResolvedSPQRInclP ∧
    IsPullback bZeroPRPreimageP.ι (bZeroPRIso.hom ≫ bZeroPRPreimageR.ι)
      bZeroResolvedSPQRInclP bZeroResolvedSPQRInclR ∧
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedSPQRInclQ bZeroResolvedSPQRInclR ∧
    IsPullback (pullback.fst bZeroResolvedPQRInclP bZeroResolvedPQRInclQ)
      (pullback.snd bZeroResolvedPQRInclP bZeroResolvedPQRInclQ)
      bZeroResolvedSPQRInclP bZeroResolvedSPQRInclQ ∧
    Smooth bZeroResolvedSPQRStructureMap ∧
    AlgebraicGeometry.IsReduced BZeroResolvedSPQRZeroFiber ∧
    (∀ z : BZeroChart1QuadraticFamily,
      ∃ x : BZeroResolvedSPQRFamily, bZeroResolvedSPQRToQuadFamily x = z) ∧
    (∀ x : BZeroResolvedSPQRFamily, ∃ c y, bZeroSPQRChartι c y = x) ∧
    (∀ z : BZeroResolvedSPQRZeroFiber, ∃ c y, bZeroSPQRZeroFiberι c y = z) ∧
    (∀ c, Ideal.span {bZeroSPQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroSPQRLabels c, bZeroSPQRComponentEq c r}) ∧
    (∀ c (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p) ∧
    (bZeroResolvedSPQRToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroResolvedSPQRParameter ≫ bZeroIncidenceSquareParameter) :=
  ⟨bZeroResolvedSPQR_overlap_isPullback, bZeroResolvedSPQR_SP_isPullback,
    bZeroResolvedSPQR_PR_isPullback, bZeroResolvedSPQR_QR_isPullback,
    bZeroResolvedSPQR_PQ_isPullback, bZeroResolvedSPQRFamily_smooth,
    bZeroResolvedSPQRZeroFiber_isReduced, bZeroResolvedSPQR_surjective_points,
    bZeroSPQRChart_cover, bZeroSPQRZeroFiber_cover, bZeroSPQRFiberEq_span,
    fun c p _ => bZeroSPQR_isStrictNormalCrossingsAt c p,
    bZeroResolvedSPQR_literal_square⟩

end
end E11Paper1.Chart4

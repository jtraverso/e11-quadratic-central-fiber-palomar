module

public import E11Paper1.Chart4.BZeroResolvedQRFibre

@[expose] public section

/-!
Common component labels on the SAME glued Q/R family. The complete actual Q/R
intersection is Spec of the resolved W chart localized at w, not a chosen dense open.
Component ideals are compared there and on the existing W/S gluing edge.
No global four-type family or descended global ideal sheaf is constructed here.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroQRResolvedOverlapIso :
    Spec (CommRingCat.of BZeroResolvedWOpenRing) ≅ BZeroQuadraticQROverlap :=
  bZeroQuadWOpenResolutionIso ≪≫ bZeroQuadQROverlapWOpenIso.symm

def bZeroQRWToQ : Spec (CommRingCat.of BZeroResolvedWOpenRing) ⟶
    BZeroChart1QuadChart .thirdX2 :=
  bZeroQRResolvedOverlapIso.hom ≫ bZeroQuadQRInclQ

theorem bZeroQRResolvedOverlapIso_toR :
    bZeroQRResolvedOverlapIso.hom ≫ bZeroQuadQRInclResolvedR = bZeroResolvedWOpenι := by
  simp only [bZeroQRResolvedOverlapIso, Iso.trans_hom, Iso.symm_hom,
    bZeroQuadQRInclResolvedR, Category.assoc]
  rw [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

theorem bZeroQRWToQ_toFamily :
    bZeroQRWToQ ≫ bZeroResolvedQRInclQ =
      bZeroResolvedWOpenι ≫ bZeroResolvedQRInclR := by
  rw [bZeroQRWToQ, Category.assoc, bZeroResolvedQR_overlap_isPullback.w,
    ← Category.assoc, bZeroQRResolvedOverlapIso_toR]

/-- This is the WHOLE Q/R intersection in the existing glued family. -/
theorem bZeroQRResolvedOverlap_isPullback :
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedQRInclQ bZeroResolvedQRInclR := by
  exact bZeroResolvedQR_overlap_isPullback.of_iso'
    bZeroQRResolvedOverlapIso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [bZeroQRWToQ]) (by simpa using bZeroQRResolvedOverlapIso_toR)
    (by simp) (by simp)

instance : IsOpenImmersion bZeroQRWToQ := by
  unfold bZeroQRWToQ
  infer_instance

/-- The ring map is extracted from the ACTUAL overlap morphism via full faithfulness
of Spec, not chosen from an assumed coordinate comparison. -/
def bZeroQRQToW : BZeroChart1QuadChartRing .thirdX2 →+* BZeroResolvedWOpenRing :=
  (Spec.preimage bZeroQRWToQ).hom

theorem bZeroQRQToW_spec :
    Spec.map (CommRingCat.ofHom bZeroQRQToW) = bZeroQRWToQ := by
  rw [bZeroQRQToW, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem bZeroQRWToQ_parameter :
    bZeroQRWToQ ≫ Spec.map (CommRingCat.ofHom
      (principalParameterHom (R := ℂ) (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2))) =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroResFiberEq .w))) := by
  change bZeroQRWToQ ≫ Spec.map (CommRingCat.ofHom
    (principalParameterHom (R := ℂ) (bZeroQRFiberEq none))) = _
  erw [← bZeroQRChartι_parameter none]
  change bZeroQRWToQ ≫ bZeroResolvedQRInclQ ≫ bZeroResolvedQRParameter = _
  rw [← Category.assoc, bZeroQRWToQ_toFamily, Category.assoc]
  change (Spec.map (CommRingCat.ofHom
    (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ≫ bZeroResι .w) ≫
    bZeroResolvedQRInclR ≫ bZeroResolvedQRParameter = _
  rw [Category.assoc]
  change Spec.map (CommRingCat.ofHom
    (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ≫
    bZeroQRChartι (some .w) ≫ bZeroResolvedQRParameter = _
  erw [bZeroQRChartι_parameter]
  rfl

theorem bZeroQRQToW_root :
    bZeroQRQToW (AdjoinRoot.root _) =
      algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing (resX 2 * resX 3) := by
  have h := bZeroQRWToQ_parameter
  rw [← bZeroQRQToW_spec, spec_map_comp_ofHom, spec_map_comp_ofHom] at h
  have hh := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hx := RingHom.congr_fun hh Polynomial.X
  simpa [RingHom.comp_apply, principalParameterHom, bZeroResFiberEq] using hx

def bZeroQRCommonLabels : BZeroQRChart → Finset BZeroResComponent
  | none => {.rStrict}
  | some side => bZeroResLabels side

def bZeroQRCommonEq : (c : BZeroQRChart) → BZeroResComponent → BZeroQRChartRing c
  | none, .rStrict => AdjoinRoot.root _
  | none, .exceptional => 1
  | none, .vStrict => 1
  | some side, r => bZeroResComponentEq side r

def bZeroQRLocalLabel : (c : BZeroQRChart) → BZeroQRComponent c → BZeroResComponent
  | none => fun _ => .rStrict
  | some _ => id

theorem bZeroQRLocalLabel_injective (c : BZeroQRChart) :
    Function.Injective (bZeroQRLocalLabel c) := by
  cases c with
  | none =>
    change Function.Injective (fun _ : Fin 1 => BZeroResComponent.rStrict)
    exact fun _ _ _ => Subsingleton.elim _ _
  | some side => exact Function.injective_id

theorem bZeroQRCommonLabels_eq (c : BZeroQRChart) :
    (bZeroQRLabels c).image (bZeroQRLocalLabel c) = bZeroQRCommonLabels c := by
  cases c with
  | none =>
    change (Finset.univ : Finset (Fin 1)).image (fun _ => BZeroResComponent.rStrict) = _
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl]
    exact Finset.image_singleton _ _
  | some side => exact Finset.image_id

theorem bZeroQRCommonEq_local (c : BZeroQRChart) (r : BZeroQRComponent c) :
    bZeroQRCommonEq c (bZeroQRLocalLabel c r) = bZeroQRComponentEq c r := by
  cases c <;> rfl

theorem bZeroQRCommonFiber_span (c : BZeroQRChart) :
    Ideal.span {bZeroQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroQRCommonLabels c, bZeroQRCommonEq c r} := by
  cases c with
  | none => simp [bZeroQRFiberEq, bZeroQRCommonLabels, bZeroQRCommonEq]
  | some side => exact (bZeroResFiberEq_span side).1

theorem bZeroQRW_w_isUnit :
    IsUnit (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing (resX 2)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- EVERY common label agrees on the WHOLE actual Q/R intersection.
E is absent on Q and becomes a unit; Q's central component is D_r, not E. -/
theorem bZeroQR_componentIdeals (r : BZeroResComponent) :
    (Ideal.span {bZeroQRCommonEq none r}).map bZeroQRQToW =
      (Ideal.span {bZeroResComponentEq .w r}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing) := by
  erw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  cases r with
  | exceptional =>
    simp only [bZeroQRCommonEq, bZeroResComponentEq]
    erw [map_one bZeroQRQToW, Ideal.span_singleton_one]
    exact (Ideal.span_singleton_eq_top.mpr bZeroQRW_w_isUnit).symm
  | rStrict =>
    simp only [bZeroQRCommonEq, bZeroResComponentEq]
    exact (congrArg (fun x : BZeroResolvedWOpenRing => Ideal.span {x})
      bZeroQRQToW_root).trans (by
        rw [map_mul]
        exact Ideal.span_singleton_mul_left_unit bZeroQRW_w_isUnit _)
  | vStrict =>
    simp only [bZeroQRCommonEq, bZeroResComponentEq]
    erw [map_one bZeroQRQToW, map_one (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)]

theorem bZeroQR_fiberIdeals :
    (Ideal.span {bZeroQRFiberEq none}).map bZeroQRQToW =
      (Ideal.span {bZeroResFiberEq .w}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing) := by
  erw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  exact congrArg (fun x : BZeroResolvedWOpenRing => Ideal.span {x}) bZeroQRQToW_root

/-- All labels also agree on the other EXISTING gluing edge, W/S. -/
theorem bZeroQR_R_componentIdeals (r : BZeroResComponent) :
    (Ideal.span {algebraMap _ (BZeroResOverlap .w) (bZeroResComponentEq .w r)}).map
        bZeroResOverlapEquiv =
      Ideal.span {algebraMap _ (BZeroResOverlap .s) (bZeroResComponentEq .s r)} := by
  cases r with
  | exceptional => exact bZeroResOverlap_componentIdeals.1
  | rStrict =>
    rw [Ideal.span_singleton_eq_top.mpr bZeroResOverlap_componentIdeals.2.1,
      Ideal.map_top]
    simp [bZeroResComponentEq]
  | vStrict =>
    simp only [bZeroResComponentEq, map_one, Ideal.span_singleton_one, Ideal.map_top]
    exact (Ideal.span_singleton_eq_top.mpr bZeroResOverlap_componentIdeals.2.2.1).symm

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic strict SNC at EVERY prime with the SAME labels used in the
actual overlap comparisons. Q has only D_r; the absent labels are not counted. -/
theorem bZeroQRCommon_isStrictNormalCrossingsAt (c : BZeroQRChart)
    (p : Ideal (BZeroQRChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroQRCommonLabels c) (bZeroQRCommonEq c) p := by
  classical
  cases c with
  | some side => exact bZeroRes_isStrictNormalCrossingsAt side p
  | none =>
    dsimp only [BZeroQRChartRing] at p
    haveI := bZeroChart1QuadChart_thirdX2_algebraSmooth
    haveI : IsNoetherianRing (BZeroChart1QuadChartRing .thirdX2) :=
      Algebra.FiniteType.isNoetherianRing ℂ _
    change IsStrictNormalCrossingsAt ({.rStrict} : Finset BZeroResComponent)
      (bZeroQRCommonEq none) p
    refine isStrictNormalCrossingsAt_of_smooth (algebraMap ℂ _)
      (RingHom.smooth_algebraMap.mpr inferInstance) _ _ ?_ ?_ p
    · intro S hS q _ _
      rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
      · change ((Ideal.Quotient.mk (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))).comp
          (algebraMap ℂ (BZeroChart1QuadChartRing .thirdX2))).Smooth
        haveI : Algebra.Smooth ℂ (BZeroChart1QuadChartRing .thirdX2 ⧸
            (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2))) :=
          Algebra.Smooth.of_equiv (AlgEquiv.quotientBot ℂ _).symm
        exact RingHom.smooth_algebraMap.mpr inferInstance
      · rw [Finset.sup_singleton]
        change ((Ideal.Quotient.mk (Ideal.span
          {(AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2)})).comp
          (algebraMap ℂ (BZeroChart1QuadChartRing .thirdX2))).Smooth
        haveI := bZeroThirdX2Central_smooth
        exact RingHom.smooth_algebraMap.mpr inferInstance
    · intro S hS q _ hq
      rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
      · have h := dimDrop_of_weaklyRegular
          ([] : List (BZeroChart1QuadChartRing .thirdX2))
          (RingTheory.Sequence.IsWeaklyRegular.nil _ _) q (by simp)
        rw [Ideal.ofList_nil, List.length_nil, Nat.cast_zero, add_zero] at h
        change ringKrullDim (Localization.AtPrime q ⧸
          (⊥ : Ideal (BZeroChart1QuadChartRing .thirdX2)).map
            (algebraMap _ (Localization.AtPrime q))) + 0 = _
        simpa only [add_zero] using h
      · rw [Finset.sup_singleton] at hq ⊢
        rw [Finset.card_singleton, Nat.cast_one]
        exact bZeroThirdX2Central_dimension_drop q (hq (Ideal.mem_span_singleton_self _))

theorem bZeroQRCommonComponents_complete :
    IsPullback bZeroQRWToQ bZeroResolvedWOpenι
      bZeroResolvedQRInclQ bZeroResolvedQRInclR ∧
    (∀ r, (Ideal.span {bZeroQRCommonEq none r}).map bZeroQRQToW =
      (Ideal.span {bZeroResComponentEq .w r}).map
        (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)) ∧
    (∀ r, (Ideal.span (Set.singleton (algebraMap _ (BZeroResOverlap .w)
      (bZeroResComponentEq .w r)))).map bZeroResOverlapEquiv =
      Ideal.span (Set.singleton (algebraMap _ (BZeroResOverlap .s)
        (bZeroResComponentEq .s r)))) ∧
    (∀ c, (bZeroQRLabels c).image (bZeroQRLocalLabel c) = bZeroQRCommonLabels c) ∧
    (∀ c, Function.Injective (bZeroQRLocalLabel c)) ∧
    (∀ c, Ideal.span {bZeroQRFiberEq c} =
      Ideal.span {∏ r ∈ bZeroQRCommonLabels c, bZeroQRCommonEq c r}) ∧
    (∀ c (p : Ideal (BZeroQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroQRCommonLabels c) (bZeroQRCommonEq c) p) ∧
    AlgebraicGeometry.IsReduced BZeroResolvedQRZeroFiber :=
  ⟨bZeroQRResolvedOverlap_isPullback, bZeroQR_componentIdeals, bZeroQR_R_componentIdeals,
    bZeroQRCommonLabels_eq, bZeroQRLocalLabel_injective, bZeroQRCommonFiber_span,
    fun c p _ => bZeroQRCommon_isStrictNormalCrossingsAt c p,
    bZeroResolvedQRZeroFiber_isReduced⟩

end
end E11Paper1.Chart4

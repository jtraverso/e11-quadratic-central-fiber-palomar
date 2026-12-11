module

public import E11Paper1.Chart4.BZeroPGlobalComponents
public import E11Paper1.Chart4.BZeroSPQRLiteralFiberIdeal

@[expose] public section

/-! Effective individual-component descent on the EXISTING R and Q/R schemes.
The binary descent helper is also used by the existing PQR and SPQR gluings.
This makes no normalization or toroidal-refinement identification claim. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

section spanIdeals
variable {X Y U : Scheme} (i : U ⟶ X) (j : U ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion j]

def spanComponentIdeals (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    ∀ b : Bool, (spanGluePiece X Y b).IdealSheafData
  | false => I
  | true => J

theorem spanComponentIdeals_compatible (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (h : I.comap i = J.comap j) (a b : Bool) :
    (spanComponentIdeals I J a).comap ((spanGlueData i j).f a b) =
      (spanComponentIdeals I J b).comap
        ((spanGlueData i j).t a b ≫ (spanGlueData i j).f b a) := by
  cases a <;> cases b <;>
    simp [spanGlueData, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
      spanCategoryGlueData', spanGlueInclusion, spanComponentIdeals, h]

def spanComponentIdeal (I : X.IdealSheafData) (J : Y.IdealSheafData) :
    (spanGlued i j).IdealSheafData :=
  ⨅ b : Bool, (spanComponentIdeals I J b).map ((spanGlueData i j).ι b)

theorem spanComponentIdeal_restrict (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (h : I.comap i = J.comap j)
    (hqc : ∀ b : Bool, QuasiCompact ((spanGlueData i j).ι b)) (b : Bool) :
    (spanComponentIdeal i j I J).comap ((spanGlueData i j).ι b) =
      spanComponentIdeals I J b := by
  haveI : Finite (spanGlueData i j).J := inferInstanceAs (Finite Bool)
  exact (idealSheaf_finiteDescent_chart_eq (spanGlueData i j) (spanComponentIdeals I J)
    (spanComponentIdeals_compatible i j I J h) hqc b).symm
end spanIdeals

def bZeroRLocalComponentIdeal (r : BZeroResComponent) (c : BZeroResSide) :
    (BZeroResChartScheme c).IdealSheafData :=
  specIdealSheafOfIdeal (Ideal.span {bZeroResComponentEq c r})

theorem bZeroRLocalComponentIdeal_overlap (r : BZeroResComponent) :
    (bZeroRLocalComponentIdeal r .w).comap bZeroResInclW =
      (bZeroRLocalComponentIdeal r .s).comap bZeroResInclS := by
  rw [bZeroRLocalComponentIdeal, bZeroRLocalComponentIdeal, bZeroResInclW,
    bZeroResInclS, Scheme.IdealSheafData.comap_comp,
    specIdealSheafOfIdeal_comap_specMap_any,
    specIdealSheafOfIdeal_comap_specMap_any,
    specIdealSheafOfIdeal_comap_specMap_any]
  congr 1
  have h := congrArg (fun K => K.map bZeroResOverlapEquiv.symm)
    (bZeroQR_R_componentIdeals r)
  simp only [Ideal.map_span, Set.image_singleton, Ideal.map_map,
    RingEquiv.symm_comp, RingEquiv.symm_apply_apply, Ideal.map_id] at h ⊢
  exact h

theorem bZeroR_span_quasiCompact (b : Bool) :
    QuasiCompact ((spanGlueData bZeroResInclW bZeroResInclS).ι b) := by
  apply schemeGlueData_ι_quasiCompact_of_affine_overlaps
  · intro c; cases c <;> exact inferInstanceAs (IsAffine (Spec _))
  · intro c d
    cases c <;> cases d <;>
      simp only [spanGlueData, CategoryTheory.GlueData.ofGlueData',
        spanCategoryGlueData', Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceDIte, spanGluePiece, cond_false, cond_true] <;> infer_instance

def bZeroRGlobalComponentIdeal (r : BZeroResComponent) :
    BZeroThirdSlopeResolved.IdealSheafData :=
  spanComponentIdeal bZeroResInclW bZeroResInclS
    (bZeroRLocalComponentIdeal r .w) (bZeroRLocalComponentIdeal r .s)

theorem bZeroRGlobalComponentIdeal_chart (r : BZeroResComponent) (c : BZeroResSide) :
    (bZeroRGlobalComponentIdeal r).comap (bZeroResι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroResComponentEq c r}) := by
  cases c
  · exact spanComponentIdeal_restrict _ _ _ _
      (bZeroRLocalComponentIdeal_overlap r) bZeroR_span_quasiCompact false
  · exact spanComponentIdeal_restrict _ _ _ _
      (bZeroRLocalComponentIdeal_overlap r) bZeroR_span_quasiCompact true

def bZeroQRAffineOpenCover : BZeroResolvedQRFamily.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroQRChart
    (fun c => Spec (CommRingCat.of (BZeroQRChartRing c))) bZeroQRChartι bZeroQRChart_cover

theorem bZeroQR_locallyNoetherian : IsLocallyNoetherian BZeroResolvedQRFamily := by
  haveI := bZeroResolvedQRFamily_smooth
  exact LocallyOfFiniteType.isLocallyNoetherian bZeroResolvedQRStructureMap

def bZeroQComponentIdeal (r : BZeroResComponent) :
    (BZeroChart1QuadChart .thirdX2).IdealSheafData :=
  specIdealSheafOfIdeal (Ideal.span {bZeroQRCommonEq none r})

theorem bZeroQRComponentIdeal_overlap_resolved (r : BZeroResComponent) :
    (bZeroQComponentIdeal r).comap bZeroQRWToQ =
      (bZeroRGlobalComponentIdeal r).comap bZeroResolvedWOpenι := by
  rw [bZeroQComponentIdeal, ← bZeroQRQToW_spec]
  change _ = (bZeroRGlobalComponentIdeal r).comap
    (Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w)
      BZeroResolvedWOpenRing)) ≫ bZeroResι .w)
  rw [Scheme.IdealSheafData.comap_comp, bZeroRGlobalComponentIdeal_chart,
    specIdealSheafOfIdeal_comap_specMap_any, specIdealSheafOfIdeal_comap_specMap_any]
  exact congrArg specIdealSheafOfIdeal (bZeroQR_componentIdeals r)

theorem bZeroQRComponentIdeal_overlap (r : BZeroResComponent) :
    (bZeroQComponentIdeal r).comap bZeroQuadQRInclQ =
      (bZeroRGlobalComponentIdeal r).comap bZeroQuadQRInclResolvedR := by
  have h := bZeroQRComponentIdeal_overlap_resolved r
  rw [bZeroQRWToQ, ← bZeroQRResolvedOverlapIso_toR,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at h
  have hh := congrArg (fun K => K.comap bZeroQRResolvedOverlapIso.inv) h
  simpa only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp, Scheme.IdealSheafData.comap_id] using hh

set_option backward.isDefEq.respectTransparency false in
theorem bZeroQR_span_quasiCompact (b : Bool) :
    QuasiCompact ((spanGlueData bZeroQuadQRInclQ bZeroQuadQRInclResolvedR).ι b) := by
  haveI := bZeroQR_locallyNoetherian
  infer_instance

def bZeroQRGlobalComponentIdeal (r : BZeroResComponent) :
    BZeroResolvedQRFamily.IdealSheafData :=
  spanComponentIdeal bZeroQuadQRInclQ bZeroQuadQRInclResolvedR
    (bZeroQComponentIdeal r) (bZeroRGlobalComponentIdeal r)

theorem bZeroQRGlobalComponentIdeal_Q (r : BZeroResComponent) :
    (bZeroQRGlobalComponentIdeal r).comap bZeroResolvedQRInclQ = bZeroQComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroQRComponentIdeal_overlap r)
    bZeroQR_span_quasiCompact false

theorem bZeroQRGlobalComponentIdeal_R (r : BZeroResComponent) :
    (bZeroQRGlobalComponentIdeal r).comap bZeroResolvedQRInclR = bZeroRGlobalComponentIdeal r :=
  spanComponentIdeal_restrict _ _ _ _ (bZeroQRComponentIdeal_overlap r)
    bZeroQR_span_quasiCompact true

theorem bZeroQRGlobalComponentIdeal_chart (r : BZeroResComponent) (c : BZeroQRChart) :
    (bZeroQRGlobalComponentIdeal r).comap (bZeroQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroQRCommonEq c r}) := by
  cases c with
  | none => exact bZeroQRGlobalComponentIdeal_Q r
  | some c =>
    erw [bZeroQRChartι, Scheme.IdealSheafData.comap_comp,
      bZeroQRGlobalComponentIdeal_R, bZeroRGlobalComponentIdeal_chart] <;> rfl

end
end E11Paper1.Chart4

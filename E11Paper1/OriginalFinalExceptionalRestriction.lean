module

public import E11Paper1.OriginalFinalTargetRestrictions
public import E11Paper1.OriginalCrossedWholeCoverage

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

namespace OriginalFinalExceptionalRestriction
open OriginalFinalGlobalGlue (ι toGlobalQuadratic toOriginal)
open OriginalExceptionalNeighborReduction (original_overlap_neighbor)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalCrossedForwardGlue (forward)
open OriginalCrossedWholeGlue (wholeIso smoothUnion)
open OriginalCrossedWholeTriangles (chartCoefficient chartCoefficient_graph right_coefficient graph_glued)
open OriginalCrossedOriginalOpenDescent (baseMap)
open OriginalExceptionalTransitionExtension
open OriginalCrossedSmoothGraphBranches (i)

private theorem coefficient (j : Fin 10) :
    OriginalSectorGlued.toOriginal j ≫ chartCoefficient j.succ =
      OriginalSmoothCommonFourCover.modelBase j ≫
        Spec.map (CommRingCat.ofHom (originalPencilSmoothCoefficientEquiv j).toRingHom) := by
  change (OriginalSectorGlued.toRawOriginal j ≫
    Spec.map (CommRingCat.ofHom (originalPencilSmoothChartEquiv j).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp Polynomial.C)) =
    (OriginalSectorGlued.toRawOriginal j ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothCommonFourCover.rawCoefficient j))) ≫ _
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [show (originalPencilSmoothChartEquiv j).toRingHom.comp
    ((Ideal.Quotient.mk _).comp Polynomial.C) =
    (OriginalSmoothCommonFourCover.rawCoefficient j).comp (originalPencilSmoothCoefficientEquiv j).toRingHom
    from RingHom.ext (originalPencilSmoothChartEquiv_coefficient j)]

private theorem neighbor_graph_point
    (p : Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0))) (j : Fin 10)
    (y : OriginalPencilSchemeChart j.succ)
    (h : originalPencilGlobalGraphOpen 0 p = originalPencilGlobalFamilyChart j.succ y) :
    ∃ a, p ∈ Set.range (OriginalExceptionalCommonPrincipalOpen.toBase a) := by
  have hg : originalPencilGlobalFamilyChart 0 (originalPencilOpenGraphSpec 0 p) =
      originalPencilGlobalFamilyChart j.succ y := h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
    (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 j.succ) _ _ hg
  obtain ⟨a, ha⟩ := original_overlap_neighbor j _ ⟨w, hw⟩
  refine ⟨a, ?_⟩
  rw [OriginalExceptionalCommonPrincipalOpen.base_range]
  rw [originalPencilSchemeLeft_range, originalExceptionalNeighbor_face] at ha
  have hk := ha a (by simp)
  change originalPencilOpenGraphHom 0 (originalPencilChartCoordinate 0 a) ∉ p.asIdeal at hk
  rw [originalPencilChartCoordinate, originalPencilOpenGraphHom_coefficient] at hk
  exact hk

private theorem neighbor_mem (a : Fin 4) (e : (commonOpen a).toScheme) :
    (commonOpen a).ι e ∈ excOpen (i a) := by
  change (commonOpen a).ι e ∈ OriginalExceptionalNeighborReduction.smoothOpen (originalExceptionalNeighbor a)
  rw [← OriginalExceptionalNeighborWholeFaceCover.commonOpen_eq_neighbor a]
  exact e.property

private theorem on_neighbor (a : Fin 4) (e : (commonOpen a).toScheme) :
    toSmooth (i a) ⟨(commonOpen a).ι e,
      neighbor_mem a e⟩ = forward a e := by
  let x : (patch (i a) a).toScheme :=
    ⟨(commonOpen a).ι e, neighbor_mem a e,
      e.property⟩
  let q := opensLift (excOpen (i a)) (patch (i a) a).ι (patch_range (i a) a)
  have hq : q x = ⟨(commonOpen a).ι e,
      neighbor_mem a e⟩ := by
    apply (excOpen (i a)).ι.isOpenEmbedding.injective
    change (q ≫ (excOpen (i a)).ι) x = _
    rw [show q ≫ (excOpen (i a)).ι = (patch (i a) a).ι from opensLift_ι _ _ _]
    rfl
  have he : toNeighbor (i a) a x = e := by
    apply (commonOpen a).ι.isOpenEmbedding.injective
    change (toNeighbor (i a) a ≫ (commonOpen a).ι) x = _
    rw [toNeighbor_ι]
    rfl
  rw [← hq, ← Scheme.Hom.comp_apply, show q ≫ toSmooth (i a) = comparison (i a) a from toSmooth_patch _ _]
  unfold comparison
  rw [OriginalSectorSmoothCocycle.diagonal, Category.id_comp]
  rw [show firstTo (i a) a ≫ (OriginalSectorWholeGraph.originalW (i a) (i a)).ι =
    toNeighbor (i a) a ≫ forward a from opensLift_ι _ _ _, Scheme.Hom.comp_apply, he]

private theorem neighbor_in_exceptional_range (a : Fin 4)
    (b : Spec (CommRingCat.of (OriginalExceptionalCommonRoot.Coefficients a)))
    (x : OriginalFinalSectors.Model (some (i a)))
    (h : OriginalFinalSectors.toOriginal (some (i a)) x =
      originalPencilGlobalGraphOpen 0 (OriginalExceptionalCommonPrincipalOpen.toBase a b)) :
    ι (some (i a)) x ∈ Set.range (ι none) := by
  let m := (OriginalFinalSectorGraphTransport.modelIso (i a)).hom
  let g := Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRoot.rightHom a))
  have hs : OriginalSectorGlued.toOriginal (i a) (m x) =
      originalPencilOpenGraphSpec (i a).succ (g b) := by
    apply (originalPencilGlobalFamilyChart (i a).succ).isOpenEmbedding.injective
    have ht := congrArg (fun f => f b) (graph_glued a)
    have hm := congrArg (fun f => f x) (OriginalFinalSectorGraphTransport.modelIso_quadratic (i a))
    simp only [Scheme.Hom.comp_apply] at ht hm
    have hp := congrArg (fun f => f (m x)) (OriginalSectorOriginalBase.toGlobalQuadratic_projection (i a))
    simp only [Scheme.Hom.comp_apply] at hp
    exact hp.symm.trans ((congrArg originalPencilGlobalQuadraticProjection hm).trans (h.trans ht))
  have hb : OriginalSmoothCommonFourCover.modelBase (i a) (m x) = baseMap a b := by
    let c := Spec.map (CommRingCat.ofHom (originalPencilSmoothCoefficientEquiv (i a)).toRingHom)
    have h₁ := congrArg (fun f => f (m x)) (coefficient (i a))
    have h₂ := congrArg (fun f => f b) (right_coefficient a)
    have h₃ := congrArg (fun f => f (g b)) (chartCoefficient_graph (i a).succ)
    simp only [Scheme.Hom.comp_apply] at h₁ h₂ h₃
    haveI : IsIso c := inferInstanceAs (IsIso (Scheme.Spec.mapIso
      (originalPencilSmoothCoefficientEquiv (i a)).toRingEquiv.toCommRingCatIso.op).hom)
    apply c.isOpenEmbedding.injective
    exact h₁.symm.trans ((congrArg (chartCoefficient (i a).succ) hs).trans (h₃.trans h₂.symm))
  have hx : m x ∈ smoothUnion a := by
    change m x ∈ (smoothUnion a : Set _)
    rw [OriginalCrossedWholeCoverage.smoothUnion_range]
    exact ⟨b, hb.symm⟩
  let y : (smoothUnion a).toScheme := ⟨m x, hx⟩
  let e := (wholeIso a).inv y
  have hf : forward a e = m x := by
    have hw : (wholeIso a).hom ≫ (smoothUnion a).ι = forward a :=
      opensLift_ι (smoothUnion a) (forward a) (OriginalCrossedWholeGlue.forward_range a)
    rw [← hw, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    rfl
  let u : OriginalFinalGluePairs.Overlap none (some (i a)) :=
    ⟨(commonOpen a).ι e, neighbor_mem a e⟩
  let v := OriginalFinalGluePairs.leg (some (i a)) none
    ((OriginalFinalGluePairs.pair none (some (i a))).hom u)
  have hv : v = x := by
    apply m.isOpenEmbedding.injective
    have hleg := OriginalExceptionalOverlapCocycles.finalPair_leg_assoc (i a) m
    change (OriginalExceptionalOverlapCocycles.finalPair (i a)).hom ≫
      ((m ⁻¹ᵁ (toSmooth (i a)).opensRange).ι) ≫ m =
      toSmooth (i a) ≫ (OriginalFinalSectorGraphTransport.modelIso (i a)).inv ≫ m at hleg
    rw [show (OriginalFinalSectorGraphTransport.modelIso (i a)).inv ≫ m = 𝟙 _ from
      (OriginalFinalSectorGraphTransport.modelIso (i a)).inv_hom_id, Category.comp_id] at hleg
    have hh := congrArg (fun f => f u) hleg
    exact hh.trans ((on_neighbor a e).trans hf)
  refine ⟨(commonOpen a).ι e, ?_⟩
  have hh := congrArg (fun f => f u) (OriginalFinalGlobalGlue.glueData.glue_condition none (some (i a)))
  exact hh.symm.trans (congrArg (ι (some (i a))) hv)

private theorem exceptional_range :
    Set.range (ι none) = toGlobalQuadratic ⁻¹' Set.range (originalReducedQuadraticChartι none) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(OriginalFinalSectors.member none).toTarget x, ?_⟩
    exact congrArg (fun f => f x) (OriginalFinalGlobalGlue.ι_toGlobalQuadratic none).symm
  · rw [OriginalFinalTargetRestrictions.reduced_range]
    change toOriginal z ∈ Set.range (originalPencilGlobalGraphOpen 0) → _
    rintro ⟨p, hp⟩
    obtain ⟨j, x, rfl⟩ := OriginalFinalGlobalGlue.cover z
    cases j with
    | none => exact ⟨x, rfl⟩
    | some j =>
      obtain ⟨a, b, hb⟩ := neighbor_graph_point p j
        (pullback.fst (originalReducedCoverι (some j)) originalPencilGlobalQuadraticProjection
          ((OriginalFinalSectors.member (some j)).toTarget x)) (by
          rw [hp]
          exact (congrArg (fun f => f x) (OriginalFinalGlobalGlue.ι_toOriginal (some j))).trans
            ((congrArg (fun f => f ((OriginalFinalSectors.member (some j)).toTarget x))
              (pullback.condition (f := originalReducedCoverι (some j))
                (g := originalPencilGlobalQuadraticProjection))).symm))
      have hs : ι (some j) x ∈ Set.range (ι (some (i a))) := by
        rw [OriginalFinalTargetRestrictions.smooth_chart_range]
        change toGlobalQuadratic (ι (some j) x) ∈ Set.range (originalReducedQuadraticChartι (some (i a)))
        rw [OriginalFinalTargetRestrictions.reduced_range]
        change toOriginal (ι (some j) x) ∈ Set.range (originalPencilGlobalFamilyChart (i a).succ)
        refine ⟨originalPencilOpenGraphSpec (i a).succ
          (Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRoot.rightHom a)) b), ?_⟩
        have h := congrArg (fun f => f b) (graph_glued a)
        exact h.symm.trans ((congrArg (originalPencilGlobalGraphOpen 0) hb).trans hp)
      obtain ⟨y,hy⟩ := hs
      rw [← hy]
      apply neighbor_in_exceptional_range a b y
      rw [hb, hp, ← hy, ← Scheme.Hom.comp_apply, OriginalFinalGlobalGlue.ι_toOriginal]

/-- The exceptional sector is the full restriction over the original coefficient open. -/
theorem exceptional_chart_isPullback :
    IsPullback (ι none) (OriginalFinalSectors.member none).toTarget
      toGlobalQuadratic (originalReducedQuadraticChartι none) := by
  let f := toGlobalQuadratic
  let g := originalReducedQuadraticChartι none
  have hr : Set.range (ι none) = Set.range (pullback.fst f g) :=
    exceptional_range.trans (IsOpenImmersion.range_pullbackFst g f).symm
  let e := IsOpenImmersion.isoOfRangeEq (ι none) (pullback.fst f g) hr
  have he : e.hom ≫ pullback.fst f g = ι none :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine IsPullback.of_iso_pullback ⟨OriginalFinalGlobalGlue.ι_toGlobalQuadratic none⟩ e he ?_
  apply (cancel_mono g).mp
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, he]
  exact OriginalFinalGlobalGlue.ι_toGlobalQuadratic none

theorem chart_isPullback (j : OriginalReducedCoverIndex) :
    IsPullback (ι j) (OriginalFinalSectors.member j).toTarget
      toGlobalQuadratic (originalReducedQuadraticChartι j) := by
  cases j with
  | none => exact exceptional_chart_isPullback
  | some j => exact OriginalFinalTargetRestrictions.smooth_chart_isPullback j

end OriginalFinalExceptionalRestriction
end
end E11Paper1

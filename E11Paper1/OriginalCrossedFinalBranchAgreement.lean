module

public import E11Paper1.OriginalCrossedSmoothGraphBranches
public import E11Paper1.OriginalCrossedSmoothPairSwap

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedFinalBranchAgreement
open OriginalCrossedSmoothAmbientBranches OriginalCrossedSmoothGraphBranches
open OriginalCrossedSmoothPairSpecialization OriginalCrossedSmoothPairSwap
open OriginalCrossedCoveredSpanIdentification OriginalCrossedCoveredIntersectionComparison
open OriginalCrossedActualIntersectionDescent OriginalCrossedGeneratorEquivariance
open OriginalCrossedFinalOpenInterfaces OriginalCrossedOriginalOpenDescent
open OriginalCrossedIntersectionUnitNormalization (normalizedIdeal normalizedRestriction)

theorem identified_projection (a : Fin 10) (c : Fin 15) (b : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = b) :
    identifiedChart a c b h ≫ OriginalSectorGlued.projection a =
    Spec.map (CommRingCat.ofHom
      ((((OriginalSectorGraph.ringIso a c).toRingEquiv.trans
        (OriginalSectorGraph.hypCongr (congrArg (OriginalSectorCharts.relation a) h)).toRingEquiv).toRingHom).comp
          (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation a c})))) ≫ UniversalSectorFan.chart c := by
  subst b
  rw [identifiedChart, OriginalSectorFinal.chart, Category.assoc, OriginalSectorGlued.chart_projection]
  have he : (OriginalSectorGraph.hypCongr (congrArg (OriginalSectorCharts.relation a)
    (rfl : OriginalSectorGraph.oldIndex c = OriginalSectorGraph.oldIndex c))).toRingEquiv =
      RingEquiv.refl _ := by
    apply RingEquiv.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact OriginalSectorGraph.hypCongr_mk (rfl : OriginalSectorCharts.relation a (OriginalSectorGraph.oldIndex c) = _) p
  rw [he]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGraph.ringIso a c).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation a c}))) ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem smooth_chart_ambient (k f : Fin 4) :
    (OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f).hom ≫
      forgetCover k f ≫ downToFinal k f ≫ OriginalSectorGlued.projection (i k) =
    Spec.map (CommRingCat.ofHom (graphHom k f)) ≫ UniversalSectorFan.chart (selected f) := by
  unfold downToFinal
  simp only [Category.assoc, forgetCover_original_assoc]
  rw [← originalHom_spec_assoc, identified_projection]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem first_projected (k f g : Fin 4) :
    toIntrinsic k f g ≫ toExceptionalFace k f g ≫ coveredSmoothMap k f ≫ OriginalSectorGlued.projection (i k) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (normalizedIdeal k f g)).comp (branch k f g))) ≫
        UniversalSectorFan.chart (selected f) := by
  unfold coveredSmoothMap
  simp only [Category.assoc]
  rw [← Category.assoc (toExceptionalFace k f g), actual_face_square]
  simp only [toIntrinsic, toActualSmoothFace, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((pairIso k f g).hom), pairIso_face, smooth_chart_ambient]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, branch_ring]

theorem second_projected (k f g : Fin 4) :
    toIntrinsic k f g ≫ toSecondFace k f g ≫ coveredSmoothMap k g ≫ OriginalSectorGlued.projection (i k) =
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (normalizedIdeal k f g)).comp (otherBranch k f g))) ≫
        UniversalSectorFan.chart (selected g) := by
  calc
    _ = flipPair k f g ≫ (toIntrinsic k g f ≫ toExceptionalFace k g f ≫ coveredSmoothMap k g ≫
        OriginalSectorGlued.projection (i k)) := by
      simpa only [Category.assoc] using congrArg
        (fun m => m ≫ coveredSmoothMap k g ≫ OriginalSectorGlued.projection (i k))
        (swap_face k f g).symm
    _ = _ := by
      rw [first_projected, ← Category.assoc, flipPair, ← Spec.map_comp, ← CommRingCat.ofHom_comp, swapped_branch]

theorem intrinsic_agreement (k f g : Fin 4) :
    toExceptionalFace k f g ≫ coveredSmoothMap k f = toSecondFace k f g ≫ coveredSmoothMap k g := by
  haveI : IsIso (toIntrinsic k f g) := by unfold toIntrinsic; infer_instance
  apply (cancel_epi (toIntrinsic k f g)).mp
  apply (cancel_mono (OriginalSectorGlued.projection (i k))).mp
  simpa only [Category.assoc, first_projected, second_projected] using specialized_ambient_agreement k f g

theorem final_agreement (k f g : Fin 4) :
    pullback.fst (OriginalExceptionalActualDescent.descendedToFinal k f)
      (OriginalExceptionalActualDescent.descendedToFinal k g) ≫ exceptionalToSmoothFinal k f =
    pullback.snd (OriginalExceptionalActualDescent.descendedToFinal k f)
      (OriginalExceptionalActualDescent.descendedToFinal k g) ≫ exceptionalToSmoothFinal k g := by
  apply (final_agreement_iff k f g).mpr
  apply (cancel_epi (coveredSpanIso k f g).hom).mp
  rw [← Category.assoc, ← Category.assoc, coveredSpanIso_first, coveredSpanIso_second]
  exact intrinsic_agreement k f g

end OriginalCrossedFinalBranchAgreement
end
end E11Paper1

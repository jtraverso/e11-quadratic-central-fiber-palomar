module

public import E11Paper1.OriginalCrossedWholeGlue

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedWholeCoverage
open OriginalCrossedWholeGlue OriginalCrossedFinalOpenInterfaces
open OriginalCrossedOriginalOpenDescent OriginalCrossedSmoothGraphBranches
open OriginalCrossedSmoothAmbientBranches

theorem finalChart_raw (a : Fin 10) (c : Fin 15) :
    OriginalSectorFinal.chart a c ≫ OriginalSectorGlued.toRawOriginal a =
      Spec.map (CommRingCat.ofHom (OriginalSectorCharts.rawPencilHom a (OriginalSectorGraph.oldIndex c))) := by
  rw [OriginalSectorFinal.chart, Category.assoc, OriginalSectorGlued.chart_toRawOriginal]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGraph.ringIso a c).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom a c)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, OriginalSectorGraph.ringIso_pencil]

theorem identified_base (a : Fin 10) (c : Fin 15) (b : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = b) :
    identifiedChart a c b h ≫ OriginalSmoothCommonFourCover.modelBase a =
      Spec.map (CommRingCat.ofHom ((OriginalSectorCharts.rawPencilHom a b).comp
        (OriginalSmoothCommonFourCover.rawCoefficient a))) := by
  subst b
  rw [identifiedChart, OriginalSmoothCommonFourCover.modelBase, ← Category.assoc, finalChart_raw,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem selected_base (k f : Fin 4) :
    identifiedChart (i k) (selected f) (OriginalSmoothActualFacePresentation.selectedChart f) (selected_index f) ≫
        OriginalSmoothCommonFourCover.modelBase (i k) =
      Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)) :=
  identified_base _ _ _ _

theorem identified_range (a : Fin 10) (c : Fin 15) (b : OriginalSectorCharts.Index)
    (h : OriginalSectorGraph.oldIndex c = b) :
    Set.range (OriginalSectorGlued.chart a c) = Set.range (identifiedChart a c b h) := by
  subst b
  exact (OriginalCrossedRawIntersectionPullback.range_iso_comp (OriginalSectorFinal.chartIso a c)
    (OriginalSectorGlued.chart a c)).symm

theorem smoothUnion_range (k : Fin 4) :
    (smoothUnion k : Set (OriginalSectorFinal.Model (i k))) =
      OriginalSmoothCommonFourCover.modelBase (i k) ⁻¹' Set.range (baseMap k) := by
  ext x
  constructor
  · intro hx
    obtain ⟨f,y,hy⟩ := smooth_cover k x hx
    rw [← hy]
    change OriginalSmoothCommonFourCover.modelBase (i k)
      ((pullback.fst _ _ ≫ identifiedChart (i k) (selected f)
        (OriginalSmoothActualFacePresentation.selectedChart f) (selected_index f))
        ((actualDescendedComparison k f).hom y)) ∈ Set.range (baseMap k)
    let v := (actualDescendedComparison k f).hom y
    refine ⟨pullback.snd
      (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k) v, ?_⟩
    have hh : (pullback.fst
          (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k) ≫
        identifiedChart (i k) (selected f)
          (OriginalSmoothActualFacePresentation.selectedChart f) (selected_index f)) ≫
          OriginalSmoothCommonFourCover.modelBase (i k) =
        pullback.snd (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
          (baseMap k) ≫ baseMap k := by
      rw [Category.assoc, selected_base, pullback.condition]
    exact (congrArg (fun m => m v) hh).symm
  · rintro ⟨b,hb⟩
    letI := quadraticUnitCoverMap_surjective_general (OriginalExceptionalCommonRoot.leftUnit k)
    obtain ⟨r,hr⟩ := (quadraticUnitCoverMap (OriginalExceptionalCommonRoot.leftUnit k)).surjective b
    have hbase : OriginalSmoothCommonFourCover.modelBase (i k) x =
        Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom) r := by
      rw [← cover_base, Scheme.Hom.comp_apply, hr, hb]
    obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback (OriginalSmoothCommonFourCover.modelBase (i k))
        (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom))) x r hbase
    obtain ⟨f,hf⟩ := OriginalSmoothCommonFourCover.whole_cover k z
    rw [show OriginalSmoothCommonFourCover.projection k z = x from hz, identified_range _ _ _ (selected_index f)] at hf
    obtain ⟨a,ha⟩ := hf
    have hea : Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)) a = baseMap k b := by
      rw [← selected_base, Scheme.Hom.comp_apply, ha, hb]
    obtain ⟨w,hwa,-⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback
        (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k)) a b hea
    have hw : downToFinal k f w = x := by
      rw [downToFinal, Scheme.Hom.comp_apply, hwa, ha]
    apply smooth_range k f
    refine ⟨(actualDescendedComparison k f).inv w, ?_⟩
    rw [← hw, exceptionalToSmoothFinal, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

end OriginalCrossedWholeCoverage
end
end E11Paper1

module

public import E11Paper1.OriginalExceptionalLaurentInjective

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 100000

namespace OriginalExceptionalLaurentTarget

open OriginalSectorGraphEmbeddings (Common)
open OriginalExceptionalFractionModel (commonTarget inclusion toCommonTarget)
open OriginalExceptionalLaurentComparison (torusToExceptional sectionsToLaurent)
open OriginalFinalNormalizationCharts (chart ChartRing)
open OriginalSmoothTargetDenominator (denominator)
open OriginalSmoothTargetLocalization (localMap)
open OriginalSmoothLaurentReverse (toQuotient fromLocal_on_target)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)

abbrev neigh (k : Fin 4) := originalExceptionalNeighbor k

private def smoothIso (j : Fin 10) :=
  Scheme.Spec.mapIso (OriginalSmoothLaurentIso.equiv j).toCommRingCatIso.op

private theorem smoothIso_fac (j : Fin 10) :
    (smoothIso j).hom ≫ localizationAwaySpecι (ChartRing (some j)) (denominator j) =
      Spec.map (CommRingCat.ofHom (toQuotient j)) := by
  change Spec.map (CommRingCat.ofHom (OriginalSmoothLaurentIso.equiv j).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (localMap j)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fromLocal_on_target j)

/-- The actual projection from the neighboring Laurent torus to the original
smooth quadratic chart is the basic open of the regular smooth denominator. -/
theorem smooth_range (j : Fin 10) :
    Set.range (Spec.map (CommRingCat.ofHom (toQuotient j))) =
      (PrimeSpectrum.basicOpen (denominator j) : Set (PrimeSpectrum (ChartRing (some j)))) := by
  rw [← smoothIso_fac, OriginalCrossedRawIntersectionPullback.range_iso_comp]
  exact range_localizationAwaySpecι (denominator j)

private instance smooth_open (j : Fin 10) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (toQuotient j))) := by
  rw [← smoothIso_fac]
  letI : IsOpenImmersion (localizationAwaySpecι (ChartRing (some j)) (denominator j)) :=
    localizationAwaySpecι_isOpenImmersion _ _
  infer_instance

/-- The projection induced by the descended comparison on the actual
exceptional quadratic overlap. -/
def projection (k : Fin 4) : Spec (CommRingCat.of Common) ⟶ commonTarget k :=
  torusToExceptional k ≫ toCommonTarget k

@[reassoc]
theorem projection_over_pencil (k : Fin 4) :
    projection k ≫ inclusion k ≫ chart none =
      Spec.map (CommRingCat.ofHom (toQuotient (neigh k))) ≫ chart (some (neigh k)) := by
  let t := torusToExceptional k
  let a := toCommonTarget k
  let b := inclusion k
  let c := chart (none : OriginalReducedCoverIndex)
  let w := (commonOpen k).ι
  let j := OriginalFinalGlobalGlue.ι (none : OriginalReducedCoverIndex)
  let g := OriginalFinalGlobalGlue.toGlobalQuadratic
  have hs : j ≫ g = OriginalExceptionalFinal.toGlobalQuadratic :=
    OriginalFinalGlobalGlue.ι_toGlobalQuadratic none
  calc
    _ = t ≫ a ≫ (b ≫ c) := Category.assoc t a (b ≫ c)
    _ = t ≫ (w ≫ j) ≫ g :=
      congrArg (fun m => t ≫ m) (OriginalExceptionalFractionModel.global_isPullback k).w
    _ = t ≫ w ≫ OriginalExceptionalFinal.toGlobalQuadratic :=
      congrArg (fun m => t ≫ m)
        ((Category.assoc w j g).trans (congrArg (fun m => w ≫ m) hs))
    _ = _ := OriginalExceptionalLaurentComparison.torusToExceptional_over_pencil k

instance projection_open (k : Fin 4) : IsOpenImmersion (projection k) := by
  letI : IsLocalization.Away (OriginalExceptionalFractionOpen.denominator k)
      (OriginalExceptionalFractionOpen.Common k) := OriginalExceptionalFractionOpen.isLocalization k
  have hInclusion : IsOpenImmersion (inclusion k) :=
    IsOpenImmersion.of_isLocalization (OriginalExceptionalFractionOpen.denominator k)
  have hProjection : IsOpenImmersion (projection k ≫ inclusion k ≫ chart none) := by
    rw [projection_over_pencil]
    infer_instance
  have hChart : IsOpenImmersion (chart (none : OriginalReducedCoverIndex)) := by
    unfold OriginalFinalNormalizationCharts.chart
    infer_instance
  exact @IsOpenImmersion.of_comp _ _ _ (projection k) (inclusion k ≫ chart none)
    (@IsOpenImmersion.comp _ _ _ (inclusion k) (chart none) hInclusion hChart) hProjection

/-- Affine ring map induced by the actual projection, with the same
exceptional source and Laurent target as the section comparison. -/
def overlapToLaurent (k : Fin 4) : OriginalExceptionalFractionOpen.Common k →+* Common :=
  (Spec.preimage (projection k)).hom

theorem projection_eq_Spec_map (k : Fin 4) :
    Spec.map (CommRingCat.ofHom (overlapToLaurent k)) = projection k :=
  Spec.map_preimage (projection k)

theorem sectionsToLaurent_over_overlap (k : Fin 4) :
    (OriginalFinalNormalizationCharts.targetSections none).hom ≫
        OriginalFinalGlobalGlue.toGlobalQuadratic.app
          (OriginalFinalNormalizationCharts.targetOpen none) ≫ sectionsToLaurent k =
      CommRingCat.ofHom ((overlapToLaurent k).comp (OriginalExceptionalFractionOpen.toCommon k)) := by
  let u := Scheme.ΓSpecIso (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))
  let finish := (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  let f := CommRingCat.ofHom (overlapToLaurent k)
  let g := CommRingCat.ofHom (OriginalExceptionalFractionOpen.toCommon k)
  have h : u.inv ≫ (projection k).appTop ≫ finish = f :=
    (congrArg (fun m : Spec (CommRingCat.of Common) ⟶ commonTarget k => u.inv ≫ m.appTop ≫ finish)
      (projection_eq_Spec_map k).symm).trans
      ((congrArg (fun m => u.inv ≫ m) (Scheme.ΓSpecIso_naturality f)).trans (u.inv_hom_id_assoc f))
  have hcomp : (toCommonTarget k).appTop ≫ (torusToExceptional k).appTop ≫ finish =
      (projection k).appTop ≫ finish :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ finish) (Scheme.Hom.comp_appTop (torusToExceptional k) (toCommonTarget k)).symm)
  rw [OriginalExceptionalLaurentComparison.sectionsToLaurent_over_target]
  exact (congrArg (fun m => g ≫ u.inv ≫ m) hcomp).trans
    ((congrArg (fun m => g ≫ m) h).trans
      (CommRingCat.ofHom_comp (OriginalExceptionalFractionOpen.toCommon k) (overlapToLaurent k)).symm)

end OriginalExceptionalLaurentTarget
end
end E11Paper1

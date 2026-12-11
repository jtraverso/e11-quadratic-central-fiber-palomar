module

public import E11Paper1.OriginalFinalAtlasCoverage
public import E11Paper1.OriginalSectorGraphSmoothness

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace OriginalFinalGlobalSmoothness
open OriginalFinalGlobalGlue (Model ι parameter)
open OriginalSectorGraphSmoothness (equation polynomial_quotient_smooth)

abbrev ground : Spec (CommRingCat.of (ℂ[X])) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* ℂ[X]))

/-- The ground-field map of the same globally glued modified model. -/
def structureMap : Model ⟶ Spec (CommRingCat.of ℂ) := parameter ≫ ground

def memberGround {i : OriginalReducedCoverIndex} (m : OriginalFinalSectors.SectorModel i) :
    m.source ⟶ Spec (CommRingCat.of ℂ) :=
  m.toTarget ≫ originalReducedQuadraticChartι i ≫ originalPencilGlobalQuadraticParameter ≫ ground

@[reassoc] theorem ι_structureMap (i : OriginalReducedCoverIndex) :
    ι i ≫ structureMap = memberGround (OriginalFinalSectors.member i) := by
  rw [structureMap, OriginalFinalGlobalGlue.ι_parameter_assoc]
  simp only [OriginalFinalSectors.parameter, OriginalFinalSectors.toGlobalQuadratic, memberGround,
    Category.assoc]

/-- Smoothness transported back to the semigroup chart actually used in
the generic-sector gluing. -/
theorem graph_ring_smooth (i : Fin 10) (c : Fin 15) :
    Algebra.Smooth ℂ (OriginalSectorGlued.ChartRing i c) := by
  letI := polynomial_quotient_smooth i c
  let f := UniversalSectorFan.positiveCoefficientEquiv c
  let e : OriginalSectorGlued.ChartRing i c ≃ₐ[ℂ] HypChartRing (equation i c) :=
    Ideal.quotientEquivAlg (Ideal.span {OriginalSectorGlued.graphEquation i c})
      (Ideal.span {equation i c}) f (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact Algebra.Smooth.of_equiv e.symm

private theorem generic_smooth (i : Fin 10) :
    Smooth (memberGround (OriginalFinalSectors.generic i)) := by
  have hg : memberGround (OriginalFinalSectors.generic i) = OriginalSectorGlued.parameter i ≫ ground := by
    let f := (OriginalFinalSectors.generic i).toTarget
    let j := originalReducedQuadraticChartι (some i)
    let p := originalPencilGlobalQuadraticParameter
    change f ≫ j ≫ p ≫ ground = _
    exact (congrArg (fun m => f ≫ m) (Category.assoc j p ground).symm).trans
      ((Category.assoc f (j ≫ p) ground).symm.trans
        (congrArg (fun m => m ≫ ground) (OriginalFinalSectors.generic_parameter i)))
  rw [hg]
  let f := OriginalSectorGlued.parameter i ≫ ground
  let cover := OriginalSectorGlued.cover i
  letI (c : cover.I₀) : IsAffine (cover.X c) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i (show Fin 15 from c)))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) (f := f) cover
  intro c
  let n : Fin 15 := c
  letI := graph_ring_smooth i n
  have h := OriginalSectorGlued.chart_parameter_assoc i n ground
  have hs : Smooth (Spec.map (CommRingCat.ofHom
      (principalParameterHom (OriginalSectorGlued.root i n))) ≫ ground) :=
    smooth_of_principalParameter _
  have hc : Smooth (cover.f c ≫ f) := h.symm ▸ hs
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth) (f := cover.f c ≫ f)).mp hc

private theorem exceptional_smooth :
    Smooth (memberGround (OriginalFinalSectors.member none)) := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have h : memberGround (OriginalFinalSectors.member none) =
      OriginalExceptionalFinal.parameter ≫ ground := by
    let f := (OriginalFinalSectors.member none).toTarget
    let j := originalReducedQuadraticChartι none
    let p := originalPencilGlobalQuadraticParameter
    change f ≫ j ≫ p ≫ ground = _
    have h : (f ≫ j) ≫ p = _ := OriginalFinalSectors.exceptional_parameter
    exact (Category.assoc f j (p ≫ ground)).symm.trans
      ((Category.assoc (f ≫ j) p ground).symm.trans (congrArg (fun m => m ≫ ground) h))
  rw [h, OriginalExceptionalFinal.parameter, e11UnitDescendedExceptionalParameterMap_over_ground]
  exact e11UnitDescendedExceptionalModel_smooth ℂ OriginalExceptionalFinal.unit
    OriginalExceptionalFinal.coefficientHom

private theorem first_smooth : Smooth (memberGround (OriginalFinalSectors.member (some 0))) := by
  have h : memberGround (OriginalFinalSectors.member (some 0)) = SPQRRees.parameter ≫ ground := by
    let f := (OriginalFinalSectors.member (some 0)).toTarget
    let j := originalReducedQuadraticChartι (some 0)
    let p := originalPencilGlobalQuadraticParameter
    change f ≫ j ≫ p ≫ ground = _
    have h : (f ≫ j) ≫ p = _ := OriginalFinalSectors.first_parameter
    exact (Category.assoc f j (p ≫ ground)).symm.trans
      ((Category.assoc (f ≫ j) p ground).symm.trans (congrArg (fun m => m ≫ ground) h))
  rw [h]
  exact SPQRRees.smooth

private theorem fourth_smooth : Smooth (memberGround (OriginalFinalSectors.member (some 3))) := by
  have h : memberGround (OriginalFinalSectors.member (some 3)) = Chart4.SPQRRees.parameter ≫ ground := by
    let f := (OriginalFinalSectors.member (some 3)).toTarget
    let j := originalReducedQuadraticChartι (some 3)
    let p := originalPencilGlobalQuadraticParameter
    change f ≫ j ≫ p ≫ ground = _
    have h : (f ≫ j) ≫ p = _ := OriginalFinalSectors.fourth_parameter
    exact (Category.assoc f j (p ≫ ground)).symm.trans
      ((Category.assoc (f ≫ j) p ground).symm.trans (congrArg (fun m => m ≫ ground) h))
  rw [h]
  exact Chart4.SPQRRees.smooth

/-- Smoothness on every actual sector of the final atlas, including the
descended exceptional sector and the two retained Rees modifications. -/
theorem sector_smooth (i : OriginalReducedCoverIndex) : Smooth (ι i ≫ structureMap) := by
  rw [ι_structureMap]
  cases i with
  | none => exact exceptional_smooth
  | some j =>
    obtain h | h | ⟨k, rfl⟩ := OriginalSectorFinal.additionalSector_exhaustive j
    · subst j
      exact first_smooth
    · subst j
      exact fourth_smooth
    · have h : OriginalFinalSectors.member (some (OriginalSectorFinal.additionalSector k)) =
          OriginalFinalSectors.generic (OriginalSectorFinal.additionalSector k) := by
        fin_cases k <;> rfl
      exact (congrArg (fun m : OriginalFinalSectors.SectorModel (some (OriginalSectorFinal.additionalSector k)) =>
        Smooth (memberGround m)) h).mpr (generic_smooth _)

/-- The total space of the globally glued modification is smooth over ℂ. -/
theorem smooth : Smooth structureMap :=
  smooth_of_smooth_chart_restrictions OriginalFinalGlobalGlue.glueData structureMap sector_smooth

theorem affine_chart_smooth (a : OriginalFinalAtlas.Index) :
    Smooth (OriginalFinalAtlas.inclusion a ≫ structureMap) := by
  letI := smooth
  infer_instance

end OriginalFinalGlobalSmoothness
end
end E11Paper1

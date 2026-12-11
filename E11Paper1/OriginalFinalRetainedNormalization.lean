module

public import E11Paper1.OriginalFinalTargetRestrictions
public import E11Paper1.BZeroSPQRAbsoluteNormalization
public import E11Paper1.Chart4.BZeroSPQRAbsoluteNormalization

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace OriginalFinalRetainedNormalization
open OriginalFinalGlobalGlue (ι)

def firstRefinement : OriginalFinalSectors.Model (some 0) ⟶ NormalizedQuadraticFamily :=
  SPQRRees.phi.inv ≫ bZeroResolvedSPQRToNormalized

def fourthRefinement : OriginalFinalSectors.Model (some 3) ⟶ Chart4.NormalizedQuadraticFamily :=
  Chart4.SPQRRees.phi.inv ≫ Chart4.bZeroResolvedSPQRToNormalized

def firstBase : NormalizedQuadraticFamily ⟶ OriginalPencilGlobalQuadraticFamily :=
  pullback.lift normalizedQuadraticFamilyToGlobal normalizedQuadraticFamilyParameter
    normalizedQuadraticFamily_literal_square

def fourthBase : Chart4.NormalizedQuadraticFamily ⟶ OriginalPencilGlobalQuadraticFamily :=
  pullback.lift Chart4.normalizedQuadraticFamilyToGlobal Chart4.normalizedQuadraticFamilyParameter
    Chart4.normalizedQuadraticFamily_literal_square

private theorem firstBase_projection :
    firstBase ≫ originalPencilGlobalQuadraticProjection = normalizedQuadraticFamilyToGlobal :=
  pullback.lift_fst _ _ _

private theorem firstBase_parameter :
    firstBase ≫ originalPencilGlobalQuadraticParameter = normalizedQuadraticFamilyParameter :=
  pullback.lift_snd _ _ _

private theorem fourthBase_projection :
    fourthBase ≫ originalPencilGlobalQuadraticProjection = Chart4.normalizedQuadraticFamilyToGlobal :=
  pullback.lift_fst _ _ _

private theorem fourthBase_parameter :
    fourthBase ≫ originalPencilGlobalQuadraticParameter = Chart4.normalizedQuadraticFamilyParameter :=
  pullback.lift_snd _ _ _

theorem first_factor :
    firstRefinement ≫ firstBase = ι (some 0) ≫ OriginalFinalGlobalGlue.toGlobalQuadratic := by
  have h : firstRefinement ≫ normalizedQuadraticFamilyToQuad = SPQRRees.toQuad := by
    exact (Category.assoc SPQRRees.phi.inv bZeroResolvedSPQRToNormalized normalizedQuadraticFamilyToQuad).trans
      ((congrArg (fun m => SPQRRees.phi.inv ≫ m) bZeroResolvedSPQRToNormalized_factorization).trans SPQRRees.phi_inv_toQuad)
  rw [OriginalFinalGlobalGlue.ι_toGlobalQuadratic]
  change firstRefinement ≫ firstBase =
    (SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 0).inv) ≫
      originalReducedQuadraticChartι (some 0)
  rw [Category.assoc, OriginalFinalSectors.smoothTarget_inv_chart]
  apply pullback.hom_ext
  · change _ ≫ originalPencilGlobalQuadraticProjection = _ ≫ originalPencilGlobalQuadraticProjection
    have hl : (firstRefinement ≫ firstBase) ≫ originalPencilGlobalQuadraticProjection = SPQRRees.toGlobal :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => firstRefinement ≫ m) firstBase_projection).trans
        ((Category.assoc firstRefinement normalizedQuadraticFamilyToQuad bZeroChart1QuadToGlobal).symm.trans
          (congrArg (fun m => m ≫ bZeroChart1QuadToGlobal) h)))
    have hr : (SPQRRees.toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (0 : Fin 10).succ) ≫
        originalPencilGlobalQuadraticProjection = SPQRRees.toGlobal :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun m => SPQRRees.toOriginalQuadraticChart ≫ m)
          (originalPencilGlobalQuadraticChartι_projection (0 : Fin 10).succ)).trans
            SPQRRees.toOriginalQuadraticChart_global)
    exact hl.trans hr.symm
  · change _ ≫ originalPencilGlobalQuadraticParameter = _ ≫ originalPencilGlobalQuadraticParameter
    have hl : (firstRefinement ≫ firstBase) ≫ originalPencilGlobalQuadraticParameter = SPQRRees.parameter :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => firstRefinement ≫ m) firstBase_parameter).trans
        ((Category.assoc firstRefinement normalizedQuadraticFamilyToQuad bZeroChart1QuadParameter).symm.trans
          (congrArg (fun m => m ≫ bZeroChart1QuadParameter) h)))
    have hr : (SPQRRees.toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (0 : Fin 10).succ) ≫
        originalPencilGlobalQuadraticParameter = SPQRRees.parameter :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun m => SPQRRees.toOriginalQuadraticChart ≫ m)
          (originalPencilGlobalQuadraticChartι_parameter (0 : Fin 10).succ)).trans
            SPQRRees.toOriginalQuadraticChart_parameter)
    exact hl.trans hr.symm

theorem fourth_factor :
    fourthRefinement ≫ fourthBase = ι (some 3) ≫ OriginalFinalGlobalGlue.toGlobalQuadratic := by
  have h : fourthRefinement ≫ Chart4.normalizedQuadraticFamilyToQuad = Chart4.SPQRRees.toQuad := by
    exact (Category.assoc Chart4.SPQRRees.phi.inv Chart4.bZeroResolvedSPQRToNormalized
      Chart4.normalizedQuadraticFamilyToQuad).trans
      ((congrArg (fun m => Chart4.SPQRRees.phi.inv ≫ m)
        Chart4.bZeroResolvedSPQRToNormalized_factorization).trans Chart4.SPQRRees.phi_inv_toQuad)
  rw [OriginalFinalGlobalGlue.ι_toGlobalQuadratic]
  change fourthRefinement ≫ fourthBase =
    (Chart4.SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 3).inv) ≫
      originalReducedQuadraticChartι (some 3)
  have he := (Category.assoc Chart4.SPQRRees.toOriginalQuadraticChart
    (originalReducedQuadraticSmoothIso 3).inv (originalReducedQuadraticChartι (some 3))).trans
    (congrArg (fun m => Chart4.SPQRRees.toOriginalQuadraticChart ≫ m) (OriginalFinalSectors.smoothTarget_inv_chart 3))
  refine (pullback.hom_ext ?_ ?_).trans he.symm
  · change (fourthRefinement ≫ fourthBase) ≫ originalPencilGlobalQuadraticProjection =
      (Chart4.SPQRRees.toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (3 : Fin 10).succ) ≫
        originalPencilGlobalQuadraticProjection
    have hl : (fourthRefinement ≫ fourthBase) ≫ originalPencilGlobalQuadraticProjection = Chart4.SPQRRees.toGlobal :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => fourthRefinement ≫ m) fourthBase_projection).trans
        ((Category.assoc fourthRefinement Chart4.normalizedQuadraticFamilyToQuad Chart4.bZeroChart1QuadToGlobal).symm.trans
          (congrArg (fun m => m ≫ Chart4.bZeroChart1QuadToGlobal) h)))
    have hr : (Chart4.SPQRRees.toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (3 : Fin 10).succ) ≫
        originalPencilGlobalQuadraticProjection = Chart4.SPQRRees.toGlobal :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun m => Chart4.SPQRRees.toOriginalQuadraticChart ≫ m)
          (originalPencilGlobalQuadraticChartι_projection (3 : Fin 10).succ)).trans
            Chart4.SPQRRees.toOriginalQuadraticChart_global)
    exact hl.trans hr.symm
  · change _ ≫ originalPencilGlobalQuadraticParameter = _ ≫ originalPencilGlobalQuadraticParameter
    have hl : (fourthRefinement ≫ fourthBase) ≫ originalPencilGlobalQuadraticParameter = Chart4.SPQRRees.parameter :=
      (Category.assoc _ _ _).trans ((congrArg (fun m => fourthRefinement ≫ m) fourthBase_parameter).trans
        ((Category.assoc fourthRefinement Chart4.normalizedQuadraticFamilyToQuad Chart4.bZeroChart1QuadParameter).symm.trans
          (congrArg (fun m => m ≫ Chart4.bZeroChart1QuadParameter) h)))
    have hr : (Chart4.SPQRRees.toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (3 : Fin 10).succ) ≫
        originalPencilGlobalQuadraticParameter = Chart4.SPQRRees.parameter :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun m => Chart4.SPQRRees.toOriginalQuadraticChart ≫ m)
          (originalPencilGlobalQuadraticChartι_parameter (3 : Fin 10).succ)).trans
            Chart4.SPQRRees.toOriginalQuadraticChart_parameter)
    exact hl.trans hr.symm

end OriginalFinalRetainedNormalization
end
end E11Paper1

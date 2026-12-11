module

public import E11Paper1.OriginalExceptionalIntegralLift
public import E11Paper1.OriginalFinalRetainedNormalization

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000

namespace OriginalFinalReesNormalizationComparison

open OriginalFinalGlobalGlue (ι toGlobalQuadratic)
open OriginalFinalRelativeNormalization (Normalization refinement refinement_factor toQuadratic parameter)
open OriginalFinalRetainedNormalization (firstRefinement fourthRefinement firstBase fourthBase)

def compare {X Y S N : Scheme} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (b : Y ⟶ S) (p : N ⟶ S) [IsIntegralHom p] (g : X ⟶ N) (h : f ≫ b = g ≫ p) :
    f.normalization ⟶ N :=
  f.normalizationDesc (pullback.lift g f h.symm) (pullback.snd p b)
    (pullback.lift_snd _ _ _).symm ≫ pullback.fst p b

@[reassoc] private theorem compare_on_source {X Y S N : Scheme}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (b : Y ⟶ S) (p : N ⟶ S) [IsIntegralHom p] (g : X ⟶ N) (h : f ≫ b = g ≫ p) :
    f.toNormalization ≫ compare f b p g h = g := by
  rw [compare, ← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_fst]

@[reassoc] private theorem compare_over_base {X Y S N : Scheme}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (b : Y ⟶ S) (p : N ⟶ S) [IsIntegralHom p] (g : X ⟶ N) (h : f ≫ b = g ≫ p) :
    compare f b p g h ≫ p = f.fromNormalization ≫ b := by
  rw [compare, Category.assoc, pullback.condition, ← Category.assoc,
    Scheme.Hom.normalizationDesc_comp]

def firstIntermediate : BZeroChart1QuadraticFamily ⟶ OriginalPencilGlobalQuadraticFamily :=
  pullback.lift bZeroChart1QuadToGlobal bZeroChart1QuadParameter bZeroChart1Quad_literal_square

def fourthIntermediate : Chart4.BZeroChart1QuadraticFamily ⟶ OriginalPencilGlobalQuadraticFamily :=
  pullback.lift Chart4.bZeroChart1QuadToGlobal Chart4.bZeroChart1QuadParameter
    Chart4.bZeroChart1Quad_literal_square

private theorem first_base : normalizedQuadraticFamilyToQuad ≫ firstIntermediate = firstBase := by
  apply pullback.hom_ext
  · simp only [Category.assoc, firstIntermediate, firstBase, pullback.lift_fst,
      normalizedQuadraticFamilyToGlobal]
  · simp only [Category.assoc, firstIntermediate, firstBase, pullback.lift_snd,
      normalizedQuadraticFamilyParameter]

private theorem fourth_base : Chart4.normalizedQuadraticFamilyToQuad ≫ fourthIntermediate = fourthBase := by
  apply pullback.hom_ext
  · unfold fourthIntermediate fourthBase Chart4.normalizedQuadraticFamilyToGlobal
    erw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · unfold fourthIntermediate fourthBase Chart4.normalizedQuadraticFamilyParameter
    erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

def firstMap : BZeroResolvedSPQRFamily ⟶ Normalization :=
  SPQRRees.phi.hom ≫ ι (some 0) ≫ refinement

def fourthMap : Chart4.BZeroResolvedSPQRFamily ⟶ Normalization :=
  Chart4.SPQRRees.phi.hom ≫ ι (some 3) ≫ refinement

theorem first_map : bZeroResolvedSPQRToQuadFamily ≫ firstIntermediate = firstMap ≫ toQuadratic := by
  let e : BZeroResolvedSPQRFamily ≅ OriginalFinalSectors.Model (some 0) := SPQRRees.phi
  let j := ι (some 0)
  let r := bZeroResolvedSPQRToNormalized
  let q := normalizedQuadraticFamilyToQuad
  have hr : e.hom ≫ firstRefinement = r := e.hom_inv_id_assoc r
  calc
    _ = (r ≫ q) ≫ firstIntermediate :=
      congrArg (fun m => m ≫ firstIntermediate) bZeroResolvedSPQRToNormalized_factorization.symm
    _ = r ≫ firstBase :=
      (Category.assoc r q firstIntermediate).trans (congrArg (fun m => r ≫ m) first_base)
    _ = e.hom ≫ firstRefinement ≫ firstBase :=
      (congrArg (fun m => m ≫ firstBase) hr.symm).trans (Category.assoc _ _ _)
    _ = e.hom ≫ j ≫ toGlobalQuadratic :=
      congrArg (fun m => e.hom ≫ m) OriginalFinalRetainedNormalization.first_factor
    _ = e.hom ≫ j ≫ refinement ≫ toQuadratic :=
      congrArg (fun m => e.hom ≫ j ≫ m) refinement_factor.symm
    _ = firstMap ≫ toQuadratic :=
      (congrArg (fun m => e.hom ≫ m) (Category.assoc j refinement toQuadratic).symm).trans
        (Category.assoc e.hom (j ≫ refinement) toQuadratic).symm

theorem fourth_map : Chart4.bZeroResolvedSPQRToQuadFamily ≫ fourthIntermediate =
    fourthMap ≫ toQuadratic := by
  let e : Chart4.BZeroResolvedSPQRFamily ≅ OriginalFinalSectors.Model (some 3) := Chart4.SPQRRees.phi
  let j := ι (some 3)
  let r := Chart4.bZeroResolvedSPQRToNormalized
  let q := Chart4.normalizedQuadraticFamilyToQuad
  have hr : e.hom ≫ fourthRefinement = r := e.hom_inv_id_assoc r
  calc
    _ = (r ≫ q) ≫ fourthIntermediate :=
      congrArg (fun m => m ≫ fourthIntermediate) Chart4.bZeroResolvedSPQRToNormalized_factorization.symm
    _ = r ≫ fourthBase :=
      (Category.assoc r q fourthIntermediate).trans (congrArg (fun m => r ≫ m) fourth_base)
    _ = e.hom ≫ fourthRefinement ≫ fourthBase :=
      (congrArg (fun m => m ≫ fourthBase) hr.symm).trans (Category.assoc _ _ _)
    _ = e.hom ≫ j ≫ toGlobalQuadratic :=
      congrArg (fun m => e.hom ≫ m) OriginalFinalRetainedNormalization.fourth_factor
    _ = e.hom ≫ j ≫ refinement ≫ toQuadratic :=
      congrArg (fun m => e.hom ≫ j ≫ m) refinement_factor.symm
    _ = fourthMap ≫ toQuadratic :=
      (congrArg (fun m => e.hom ≫ m) (Category.assoc j refinement toQuadratic).symm).trans
        (Category.assoc e.hom (j ≫ refinement) toQuadratic).symm

/-- Sector 1's certified absolute intermediate maps to the normalization
of the actual globally glued model, over the original quadratic pencil. -/
def first : NormalizedQuadraticFamily ⟶ Normalization :=
  bZeroSPQRRelativeNormalizationIsoNormalized.inv ≫
    compare bZeroResolvedSPQRToQuadFamily firstIntermediate toQuadratic firstMap first_map

/-- The corresponding comparison for the certified Rees sector 4. -/
def fourth : Chart4.NormalizedQuadraticFamily ⟶ Normalization :=
  Chart4.bZeroSPQRRelativeNormalizationIsoNormalized.inv ≫
    compare Chart4.bZeroResolvedSPQRToQuadFamily fourthIntermediate toQuadratic fourthMap fourth_map

@[reassoc] theorem first_over_base : first ≫ toQuadratic = firstBase := by
  rw [first, Category.assoc, compare_over_base, ← Category.assoc]
  exact (congrArg (fun f => f ≫ firstIntermediate)
    bZeroSPQRRelativeNormalizationIsoNormalized_inv_toQuad).trans first_base

@[reassoc] theorem fourth_over_base : fourth ≫ toQuadratic = fourthBase := by
  rw [fourth, Category.assoc, compare_over_base, ← Category.assoc]
  exact (congrArg (fun f => f ≫ fourthIntermediate)
    Chart4.bZeroSPQRRelativeNormalizationIsoNormalized_inv_toQuad).trans fourth_base

/-- Restriction of the same global refinement to the retained Rees sector 1. -/
@[reassoc] theorem first_refinement : firstRefinement ≫ first = ι (some 0) ≫ refinement := by
  let e : BZeroResolvedSPQRFamily ≅ OriginalFinalSectors.Model (some 0) := SPQRRees.phi
  let j := ι (some 0)
  let q := bZeroSPQRRelativeNormalizationIsoNormalized
  let s := bZeroResolvedSPQRToQuadFamily.toNormalization
  let f := compare bZeroResolvedSPQRToQuadFamily firstIntermediate toQuadratic firstMap first_map
  have hf : s ≫ f = firstMap := compare_on_source _ _ _ _ _
  change (e.inv ≫ s ≫ q.hom) ≫ (q.inv ≫ f) = j ≫ refinement
  calc
    _ = e.inv ≫ s ≫ q.hom ≫ q.inv ≫ f := by
      simp only [Category.assoc]
    _ = e.inv ≫ s ≫ f :=
      congrArg (fun m => e.inv ≫ s ≫ m) (q.hom_inv_id_assoc f)
    _ = e.inv ≫ (e.hom ≫ j ≫ refinement) := congrArg (fun m => e.inv ≫ m) hf
    _ = j ≫ refinement := e.inv_hom_id_assoc (j ≫ refinement)

/-- Restriction of the same global refinement to the retained Rees sector 4. -/
@[reassoc] theorem fourth_refinement : fourthRefinement ≫ fourth = ι (some 3) ≫ refinement := by
  let e : Chart4.BZeroResolvedSPQRFamily ≅ OriginalFinalSectors.Model (some 3) := Chart4.SPQRRees.phi
  let j := ι (some 3)
  let q := Chart4.bZeroSPQRRelativeNormalizationIsoNormalized
  let s := Chart4.bZeroResolvedSPQRToQuadFamily.toNormalization
  let f := compare Chart4.bZeroResolvedSPQRToQuadFamily fourthIntermediate toQuadratic fourthMap fourth_map
  have hf : s ≫ f = fourthMap := compare_on_source _ _ _ _ _
  change (e.inv ≫ s ≫ q.hom) ≫ (q.inv ≫ f) = j ≫ refinement
  calc
    _ = e.inv ≫ s ≫ q.hom ≫ q.inv ≫ f := by
      simp only [Category.assoc]
    _ = e.inv ≫ s ≫ f :=
      congrArg (fun m => e.inv ≫ s ≫ m) (q.hom_inv_id_assoc f)
    _ = e.inv ≫ (e.hom ≫ j ≫ refinement) := congrArg (fun m => e.inv ≫ m) hf
    _ = j ≫ refinement := e.inv_hom_id_assoc (j ≫ refinement)

theorem first_parameter : first ≫ parameter = normalizedQuadraticFamilyParameter := by
  rw [parameter, first_over_base_assoc, firstBase, originalPencilGlobalQuadraticParameter, pullback.lift_snd]

theorem fourth_parameter : fourth ≫ parameter = Chart4.normalizedQuadraticFamilyParameter := by
  rw [parameter, fourth_over_base_assoc, fourthBase, originalPencilGlobalQuadraticParameter]
  erw [pullback.lift_snd]

end OriginalFinalReesNormalizationComparison
end
end E11Paper1

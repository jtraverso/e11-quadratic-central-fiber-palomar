module

public import E11Paper1.OriginalFinalSectorFamily
public import E11Paper1.RetainedReesSectorOneOriginal
public import E11Paper1.RetainedReesSectorFourOriginal

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace OriginalFinalSectorGraphTransport
open OriginalFinalSectors

def modelIso : (j : Fin 10) → Model (some j) ≅ OriginalSectorGlued.Model j
  | ⟨0, _⟩ => RetainedReesSectorOne.modelIso.symm
  | ⟨1, _⟩ => Iso.refl _
  | ⟨2, _⟩ => Iso.refl _
  | ⟨3, _⟩ => Chart4.RetainedReesSectorFour.modelIso.symm
  | ⟨4, _⟩ => Iso.refl _
  | ⟨5, _⟩ => Iso.refl _
  | ⟨6, _⟩ => Iso.refl _
  | ⟨7, _⟩ => Iso.refl _
  | ⟨8, _⟩ => Iso.refl _
  | ⟨9, _⟩ => Iso.refl _

private theorem retained_target {X : Scheme} (j : Fin 10)
    (a : X ⟶ OriginalPencilGlobalQuadraticChart j.succ) :
    (a ≫ (originalReducedQuadraticSmoothIso j).inv) ≫ originalReducedQuadraticChartι (some j) =
      a ≫ originalPencilGlobalQuadraticChartι j.succ := by
  rw [Category.assoc, smoothTarget_inv_chart]

theorem modelIso_quadratic (j : Fin 10) :
    (modelIso j).hom ≫ OriginalSectorGlued.toGlobalQuadratic j = toGlobalQuadratic (some j) := by
  fin_cases j
  · change RetainedReesSectorOne.reesToGraph ≫
        (OriginalSectorGlued.toQuadraticChart 0 ≫ originalPencilGlobalQuadraticChartι _) =
      (SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 0).inv) ≫
        originalReducedQuadraticChartι (some 0)
    rw [← Category.assoc, RetainedReesSectorOne.reesToGraph_originalQuadratic, retained_target]
  · change (𝟙 _) ≫ (OriginalSectorGlued.toQuadraticChart 1 ≫ originalPencilGlobalQuadraticChartι _) = _
    rw [Category.id_comp]
    exact (retained_target _ _).symm
  · change (𝟙 _) ≫ (OriginalSectorGlued.toQuadraticChart 2 ≫ originalPencilGlobalQuadraticChartι _) = _
    rw [Category.id_comp]
    exact (retained_target _ _).symm
  · change Chart4.RetainedReesSectorFour.reesToGraph ≫
        (OriginalSectorGlued.toQuadraticChart 3 ≫ originalPencilGlobalQuadraticChartι _) =
      (Chart4.SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 3).inv) ≫
        originalReducedQuadraticChartι (some 3)
    erw [← Category.assoc, Chart4.RetainedReesSectorFour.reesToGraph_originalQuadratic]
    exact (retained_target 3 Chart4.SPQRRees.toOriginalQuadraticChart).symm
  all_goals
    rw [show (modelIso _).hom = 𝟙 _ from rfl]
    erw [Category.id_comp]
    exact (retained_target _ _).symm

end OriginalFinalSectorGraphTransport
end
end E11Paper1

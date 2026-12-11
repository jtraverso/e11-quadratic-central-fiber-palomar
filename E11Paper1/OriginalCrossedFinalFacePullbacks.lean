module

public import E11Paper1.OriginalCrossedCoveredIntersectionOpens

@[expose] public section

/-! Actual final-source faces and their existing covered faces form
Cartesian squares with the global effective descent map. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedFinalFacePullbacks
open OriginalExceptionalActualDescent OriginalExceptionalCoveredWholeFaceCover
  OriginalExceptionalDescendedWholeFaceCover

def faceBase (k f : Fin 4) := Spec.map (CommRingCat.ofHom
  (quadraticAffineSchemeDescendedBaseHom OriginalExceptionalFinal.unit
    (coverProjection k f) (normalizedDeck k f) (normalizedDeck_cover k f)))

@[reassoc] theorem descended_base (k f : Fin 4) : descendedToFinal k f ≫ base = faceBase k f := by
  letI := OriginalCrossedFinalOpenInterfaces.faceDescent_epi k f
  apply (cancel_epi (faceDescent k f)).mp
  rw [face_base]
  exact (OriginalExceptionalActualParameter.effective_descent k f).w.symm

/-- The covered face is the actual base change of its fixed final open. -/
theorem face_isPullback (k f : Fin 4) : IsPullback (normalizedToWhole k f) (faceDescent k f)
    descent (descendedToFinal k f) := by
  have hw : IsPullback (normalizedToWhole k f ≫ coefficientProjection) (faceDescent k f)
      (quadraticUnitCoverMap OriginalExceptionalFinal.unit) (descendedToFinal k f ≫ base) := by
    rw [normalized_coefficient, descended_base]
    exact (OriginalExceptionalActualParameter.effective_descent k f).flip
  exact hw.of_right (global_descent_factor k f) OriginalExceptionalFinal.actual_descent.flip

/-- Explicit identification with the pullback of the SAME final face. -/
def coveredFaceIso (k f : Fin 4) : OriginalExceptionalActualFace.NormalizedCoveredFace k f ≅
    pullback descent (descendedToFinal k f) := (face_isPullback k f).isoPullback

@[reassoc] theorem coveredFaceIso_whole (k f : Fin 4) : (coveredFaceIso k f).hom ≫ pullback.fst _ _ =
    normalizedToWhole k f := (face_isPullback k f).isoPullback_hom_fst
@[reassoc] theorem coveredFaceIso_final (k f : Fin 4) : (coveredFaceIso k f).hom ≫ pullback.snd _ _ =
    faceDescent k f := (face_isPullback k f).isoPullback_hom_snd

end OriginalCrossedFinalFacePullbacks
end
end E11Paper1

module

public import E11Paper1.OriginalCrossedFinalBranchAgreement

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

namespace OriginalCrossedForwardGlue
open OriginalExceptionalActualDescent OriginalExceptionalDescendedWholeFaceCover
open OriginalCrossedFinalOpenInterfaces OriginalCrossedFinalBranchAgreement

theorem face_range (k f : Fin 4) : Set.range (descendedToFinal k f) ⊆ commonOpen k := by
  rintro _ ⟨x, rfl⟩
  exact face_in_commonOpen k f x

theorem cover (k : Fin 4) (x : OriginalExceptionalFinal.Model) (hx : x ∈ commonOpen k) :
    ∃ f, x ∈ Set.range (descendedToFinal k f) := by
  obtain ⟨f,y,hy⟩ := whole_cover k x hx
  exact ⟨f,y,hy⟩

theorem compatible (k : Fin 4) {Y : Scheme} (f g : Fin 4)
    (a : Y ⟶ DescendedFace k f) (b : Y ⟶ DescendedFace k g)
    (h : a ≫ descendedToFinal k f = b ≫ descendedToFinal k g) :
    a ≫ exceptionalToSmoothFinal k f = b ≫ exceptionalToSmoothFinal k g := by
  have he := congrArg (fun m => pullback.lift a b h ≫ m) (final_agreement k f g)
  simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using he

def forward (k : Fin 4) : (commonOpen k).toScheme ⟶ OriginalSectorFinal.Model (originalExceptionalNeighbor k) :=
  pieceGlue (commonOpen k) (descendedToFinal k) (face_range k) (cover k)
    (exceptionalToSmoothFinal k) (compatible k)

theorem forward_face (k f : Fin 4) :
    opensLift (commonOpen k) (descendedToFinal k f) (face_range k f) ≫ forward k =
      exceptionalToSmoothFinal k f :=
  pieceMap_pieceGlue _ _ _ _ _ _ f

theorem forward_parameter (k : Fin 4) :
    forward k ≫ OriginalSectorFinal.parameter (originalExceptionalNeighbor k) =
      (commonOpen k).ι ≫ OriginalExceptionalFinal.parameter := by
  apply pieceGlue_hom_ext _ _ _ (cover k)
  intro f
  rw [← Category.assoc, forward_face, ← Category.assoc, opensLift_ι, final_parameter]

end OriginalCrossedForwardGlue
end
end E11Paper1

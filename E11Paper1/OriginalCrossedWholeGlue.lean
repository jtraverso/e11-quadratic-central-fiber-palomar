module

public import E11Paper1.OriginalCrossedInverseOverlap

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedWholeGlue
open OriginalCrossedForwardGlue OriginalCrossedInverseOverlap OriginalCrossedFinalBranchAgreement
open OriginalCrossedActualIntersectionDescent OriginalCrossedActualFinalIntersections
open OriginalCrossedCoveredSpanIdentification OriginalCrossedCoveredIntersectionComparison
open OriginalExceptionalActualDescent OriginalExceptionalDescendedWholeFaceCover
open OriginalCrossedFinalOpenInterfaces OriginalCrossedSmoothAmbientBranches
open OriginalCrossedSmoothGraphBranches

theorem smooth_detect (k f g : Fin 4) (x : DescendedFace k f)
    (hx : exceptionalToSmoothFinal k f x ∈ Set.range (exceptionalToSmoothFinal k g)) :
    x ∈ Set.range (pullback.fst (descendedToFinal k f) (descendedToFinal k g)) := by
  obtain ⟨y,hy⟩ := (faceDescent k f).surjective x
  obtain ⟨w,hw⟩ := hx
  have hc := congrArg (fun h => h y) (face_comparison_factor k f)
  simp only [Scheme.Hom.comp_apply, hy] at hc
  have he : OriginalSectorGlued.projection (i k) (coveredSmoothMap k f y) ∈
      Set.range (UniversalSectorFan.chart (selected g)) := by
    rw [← hc, ← hw]
    unfold exceptionalToSmoothFinal downToFinal
    simp only [Scheme.Hom.comp_apply]
    exact chart_contains_projected (selected_index g) _
  obtain ⟨z,hz⟩ := covered_detect k f g y he
  refine ⟨pairProjection k f g ((coveredSpanIso k f g).hom z), ?_⟩
  have hp : (coveredSpanIso k f g).hom ≫ pairProjection k f g ≫ pullback.fst _ _ =
      toExceptionalFace k f g ≫ faceDescent k f := by
    rw [pairProjection_fst, ← Category.assoc, coveredSpanIso_first]
  have hv := congrArg (fun h => h z) hp
  simpa only [Scheme.Hom.comp_apply, hz, hy] using hv

theorem inverse_compatible (k : Fin 4) {Y : Scheme} (f g : Fin 4)
    (a : Y ⟶ DescendedFace k f) (b : Y ⟶ DescendedFace k g)
    (h : a ≫ exceptionalToSmoothFinal k f = b ≫ exceptionalToSmoothFinal k g) :
    a ≫ descendedToFinal k f = b ≫ descendedToFinal k g := by
  let p := pullback.fst (descendedToFinal k f) (descendedToFinal k g)
  let q := pullback.snd (descendedToFinal k f) (descendedToFinal k g)
  have hr : Set.range a ⊆ Set.range p := by
    rintro _ ⟨z,rfl⟩
    exact smooth_detect k f g (a z) ⟨b z, (congrArg (fun m => m z) h).symm⟩
  let c := IsOpenImmersion.lift p a hr
  have hp : c ≫ p = a := IsOpenImmersion.lift_fac p a hr
  have hq : c ≫ q = b := by
    apply (cancel_mono (exceptionalToSmoothFinal k g)).mp
    rw [Category.assoc]
    change c ≫ pullback.snd _ _ ≫ exceptionalToSmoothFinal k g = _
    rw [← final_agreement k f g, ← Category.assoc, hp, h]
  rw [← hp, ← hq, Category.assoc, Category.assoc]
  exact congrArg (fun m => c ≫ m) pullback.condition

def smoothUnion (k : Fin 4) : (OriginalSectorFinal.Model (i k)).Opens :=
  ⨆ f : Fin 4, (exceptionalToSmoothFinal k f).opensRange

theorem smooth_range (k f : Fin 4) :
    Set.range (exceptionalToSmoothFinal k f) ⊆ smoothUnion k := by
  intro x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨f,hx⟩

theorem smooth_cover (k : Fin 4) (x : OriginalSectorFinal.Model (i k)) (hx : x ∈ smoothUnion k) :
    ∃ f, x ∈ Set.range (exceptionalToSmoothFinal k f) := TopologicalSpace.Opens.mem_iSup.mp hx

abbrev leftPiece (k f : Fin 4) := opensLift (commonOpen k) (descendedToFinal k f) (face_range k f)
abbrev rightPiece (k f : Fin 4) := opensLift (smoothUnion k) (exceptionalToSmoothFinal k f) (smooth_range k f)

theorem forward_range (k : Fin 4) : Set.range (forward k) ⊆ smoothUnion k := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨f,y,hy⟩ := pieceMap_covers (commonOpen k) (descendedToFinal k) (face_range k) (cover k) x
  have he := congrArg (fun m => m y) (forward_face k f)
  change leftPiece k f y = x at hy
  exact smooth_range k f ⟨y, (by simpa only [Scheme.Hom.comp_apply, hy] using he.symm)⟩

def forwardToUnion (k : Fin 4) := opensLift (smoothUnion k) (forward k) (forward_range k)

theorem forwardToUnion_face (k f : Fin 4) : leftPiece k f ≫ forwardToUnion k = rightPiece k f := by
  apply (cancel_mono (smoothUnion k).ι).mp
  rw [Category.assoc, opensLift_ι, forwardToUnion, opensLift_ι, forward_face]

theorem inverse_piece_compatible (k : Fin 4) {Y : Scheme} (f g : Fin 4)
    (a : Y ⟶ DescendedFace k f) (b : Y ⟶ DescendedFace k g)
    (h : a ≫ exceptionalToSmoothFinal k f = b ≫ exceptionalToSmoothFinal k g) :
    a ≫ leftPiece k f = b ≫ leftPiece k g := by
  apply (cancel_mono (commonOpen k).ι).mp
  simp only [Category.assoc, opensLift_ι]
  exact inverse_compatible k f g a b h

def inverse (k : Fin 4) : (smoothUnion k).toScheme ⟶ (commonOpen k).toScheme :=
  pieceGlue (smoothUnion k) (exceptionalToSmoothFinal k) (smooth_range k) (smooth_cover k)
    (leftPiece k) (inverse_piece_compatible k)

theorem inverse_face (k f : Fin 4) : rightPiece k f ≫ inverse k = leftPiece k f :=
  pieceMap_pieceGlue _ _ _ _ _ _ f

def wholeIso (k : Fin 4) : (commonOpen k).toScheme ≅ (smoothUnion k).toScheme where
  hom := forwardToUnion k
  inv := inverse k
  hom_inv_id := by
    apply pieceGlue_hom_ext _ _ _ (cover k)
    intro f
    rw [← Category.assoc, forwardToUnion_face, inverse_face, Category.comp_id]
  inv_hom_id := by
    apply pieceGlue_hom_ext _ _ _ (smooth_cover k)
    intro f
    rw [← Category.assoc, inverse_face, forwardToUnion_face, Category.comp_id]

theorem wholeIso_parameter (k : Fin 4) :
    (wholeIso k).hom ≫ (smoothUnion k).ι ≫ OriginalSectorFinal.parameter (i k) =
      (commonOpen k).ι ≫ OriginalExceptionalFinal.parameter := by
  change forwardToUnion k ≫ (smoothUnion k).ι ≫ _ = _
  rw [← Category.assoc, forwardToUnion, opensLift_ι, forward_parameter]

end OriginalCrossedWholeGlue
end
end E11Paper1

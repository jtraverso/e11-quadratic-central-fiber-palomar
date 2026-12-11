module

public import E11Paper1.OriginalMixedRawFace
public import E11Paper1.OriginalCrossedCoveredSpanIdentification
public import E11Paper1.OriginalSectorMixedIntersections

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

namespace OriginalMixedCoveredFace
open OriginalMixedRawFace OriginalExceptionalActualFace
open OriginalExceptionalRawWholeFaceCover (faceToGlued)
open OriginalExceptionalCoveredWholeFaceCover (normalizedToWhole Covered rawProjection)
open OriginalCrossedCoveredSpanIdentification (actualRawProjection normalizedFace_isPullback)

abbrev CoveredFace (a f b g : Fin 4) := pullback rawProjection (toRaw a f b g)

def coveredLeft (a f b g : Fin 4) : CoveredFace a f b g ⟶ NormalizedCoveredFace a f :=
  (normalizedFace_isPullback a f).lift (pullback.fst _ _) (pullback.snd _ _ ≫ left a f b g)
    ((pullback.condition (f := rawProjection) (g := toRaw a f b g)).trans
      (Category.assoc (pullback.snd rawProjection (toRaw a f b g)) (left a f b g) (faceToGlued a f)).symm)

def coveredRight (a f b g : Fin 4) : CoveredFace a f b g ⟶ NormalizedCoveredFace b g :=
  (normalizedFace_isPullback b g).lift (pullback.fst _ _) (pullback.snd _ _ ≫ right a f b g)
    ((pullback.condition (f := rawProjection) (g := toRaw a f b g)).trans
      ((congrArg (fun m => pullback.snd rawProjection (toRaw a f b g) ≫ m)
        (glued_agreement a f b g)).trans
        (Category.assoc (pullback.snd rawProjection (toRaw a f b g)) (right a f b g) (faceToGlued b g)).symm))

@[reassoc] theorem coveredLeft_whole (a f b g : Fin 4) :
    coveredLeft a f b g ≫ normalizedToWhole a f = pullback.fst _ _ :=
  (normalizedFace_isPullback a f).lift_fst _ _ _
@[reassoc] theorem coveredRight_whole (a f b g : Fin 4) :
    coveredRight a f b g ≫ normalizedToWhole b g = pullback.fst _ _ :=
  (normalizedFace_isPullback b g).lift_fst _ _ _
@[reassoc] theorem coveredLeft_raw (a f b g : Fin 4) :
    coveredLeft a f b g ≫ actualRawProjection a f = pullback.snd _ _ ≫ left a f b g :=
  (normalizedFace_isPullback a f).lift_snd _ _ _
@[reassoc] theorem coveredRight_raw (a f b g : Fin 4) :
    coveredRight a f b g ≫ actualRawProjection b g = pullback.snd _ _ ≫ right a f b g :=
  (normalizedFace_isPullback b g).lift_snd _ _ _

theorem coveredLeft_isPullback (a f b g : Fin 4) :
    IsPullback (coveredLeft a f b g) (pullback.snd _ _) (actualRawProjection a f) (left a f b g) := by
  have hw : IsPullback (coveredLeft a f b g ≫ normalizedToWhole a f) (pullback.snd _ _)
      rawProjection (left a f b g ≫ faceToGlued a f) := by
    rw [coveredLeft_whole]
    exact IsPullback.of_hasPullback rawProjection (toRaw a f b g)
  exact hw.of_right (coveredLeft_raw a f b g) (normalizedFace_isPullback a f)

theorem covered_isPullback (a f b g : Fin 4) :
    IsPullback (coveredLeft a f b g) (coveredRight a f b g)
      (normalizedToWhole a f) (normalizedToWhole b g) := by
  have hw := (coveredLeft_isPullback a f b g).paste_vert (raw_isPullback a f b g)
  rw [← (normalizedFace_isPullback a f).w, ← coveredRight_raw] at hw
  exact hw.of_bot ((coveredLeft_whole a f b g).trans (coveredRight_whole a f b g).symm)
    (normalizedFace_isPullback b g)

def coveredIso (a f b g : Fin 4) : CoveredFace a f b g ≅
    OriginalSectorMixedIntersections.CoveredPair a f b g :=
  (covered_isPullback a f b g).isoPullback

@[reassoc] theorem coveredIso_fst (a f b g : Fin 4) :
    (coveredIso a f b g).hom ≫ pullback.fst _ _ = coveredLeft a f b g :=
  (covered_isPullback a f b g).isoPullback_hom_fst

@[reassoc] theorem coveredIso_snd (a f b g : Fin 4) :
    (coveredIso a f b g).hom ≫ pullback.snd _ _ = coveredRight a f b g :=
  (covered_isPullback a f b g).isoPullback_hom_snd


def equationCoverIso (a f b g : Fin 4) : CoveredFace a f b g ≅
    pullback (toRaw a f b g ≫ OriginalExceptionalCoveredWholeFaceCover.equationMap) coverMap :=
  pullbackSymmetry _ _ ≪≫
    pullbackRightPullbackFstIso OriginalExceptionalCoveredWholeFaceCover.equationMap coverMap (toRaw a f b g)

instance covered_affine (a f b g : Fin 4) : IsAffine (OriginalSectorMixedIntersections.CoveredPair a f b g) := by
  let e := (coveredIso a f b g).symm ≪≫ equationCoverIso a f b g
  exact IsAffine.of_isIso e.hom

end OriginalMixedCoveredFace
end
end E11Paper1


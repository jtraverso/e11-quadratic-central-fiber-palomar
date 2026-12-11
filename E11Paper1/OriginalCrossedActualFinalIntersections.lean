module

public import E11Paper1.OriginalCrossedFinalFacePullbacks

@[expose] public section

/-! The actual pair intersections of the existing covered faces are the
base changes of the actual pair intersections of the fixed final opens. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedActualFinalIntersections
open OriginalExceptionalActualDescent OriginalExceptionalCoveredWholeFaceCover
  OriginalExceptionalDescendedWholeFaceCover OriginalCrossedFinalFacePullbacks

abbrev CoveredPair (k f g : Fin 4) := pullback (normalizedToWhole k f) (normalizedToWhole k g)
abbrev FinalPair (k f g : Fin 4) := pullback (descendedToFinal k f) (descendedToFinal k g)

def pairProjection (k f g : Fin 4) : CoveredPair k f g ⟶ FinalPair k f g :=
  pullback.map _ _ _ _ (faceDescent k f) (faceDescent k g) descent
    (global_descent_factor k f) (global_descent_factor k g)

@[reassoc] theorem pairProjection_fst (k f g : Fin 4) : pairProjection k f g ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ faceDescent k f := by simp [pairProjection, pullback.map]
@[reassoc] theorem pairProjection_snd (k f g : Fin 4) : pairProjection k f g ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ faceDescent k g := by simp [pairProjection, pullback.map]

/-- Cartesian identification through the FIRST actual final face. -/
theorem pairProjection_isPullback (k f g : Fin 4) : IsPullback (pairProjection k f g) (pullback.fst _ _)
    (pullback.fst _ _) (faceDescent k f) := by
  have hw : IsPullback (pairProjection k f g ≫ pullback.snd _ _) (pullback.fst _ _)
      (descendedToFinal k g) (faceDescent k f ≫ descendedToFinal k f) := by
    rw [pairProjection_snd, ← global_descent_factor]
    exact (IsPullback.of_hasPullback (normalizedToWhole k f) (normalizedToWhole k g)).flip.paste_horiz
      (face_isPullback k g).flip
  exact hw.of_right (pairProjection_fst k f g)
    (IsPullback.of_hasPullback (descendedToFinal k f) (descendedToFinal k g)).flip

def coveredToWhole (k f g : Fin 4) := pullback.fst (normalizedToWhole k f) (normalizedToWhole k g) ≫ normalizedToWhole k f
def finalToWhole (k f g : Fin 4) := pullback.fst (descendedToFinal k f) (descendedToFinal k g) ≫ descendedToFinal k f

/-- The SAME global quadratic root cover gives the full pair intersection. -/
theorem actualPair_isPullback (k f g : Fin 4) : IsPullback (coveredToWhole k f g) (pairProjection k f g)
    descent (finalToWhole k f g) :=
  ((pairProjection_isPullback k f g).paste_vert (face_isPullback k f).flip).flip

/-- No intrinsic algebra or replacement final source is substituted here. -/
def actualPairIso (k f g : Fin 4) : CoveredPair k f g ≅ pullback descent (finalToWhole k f g) :=
  (actualPair_isPullback k f g).isoPullback

@[reassoc] theorem actualPairIso_covered (k f g : Fin 4) : (actualPairIso k f g).hom ≫ pullback.fst _ _ =
    coveredToWhole k f g := (actualPair_isPullback k f g).isoPullback_hom_fst
@[reassoc] theorem actualPairIso_final (k f g : Fin 4) : (actualPairIso k f g).hom ≫ pullback.snd _ _ =
    pairProjection k f g := (actualPair_isPullback k f g).isoPullback_hom_snd

theorem faceDescent_fpqc (k f : Fin 4) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
    (faceDescent k f) := by
  have h := (OriginalExceptionalActualParameter.effective_descent k f).flip
  have hu := quadraticUnitCoverMap_fpqc OriginalExceptionalFinal.unit
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩

theorem pairProjection_fpqc (k f g : Fin 4) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
    (pairProjection k f g) := by
  have h := (pairProjection_isPullback k f g).flip
  have hf := faceDescent_fpqc k f
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hf.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hf.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hf.2⟩

instance pairProjection_surjective (k f g : Fin 4) : Surjective (pairProjection k f g) := (pairProjection_fpqc k f g).1.1
instance pairProjection_flat (k f g : Fin 4) : Flat (pairProjection k f g) := (pairProjection_fpqc k f g).1.2
instance pairProjection_quasiCompact (k f g : Fin 4) : QuasiCompact (pairProjection k f g) := (pairProjection_fpqc k f g).2
instance pairProjection_epi (k f g : Fin 4) : Epi (pairProjection k f g) := Flat.epi_of_flat_of_surjective _

end OriginalCrossedActualFinalIntersections
end
end E11Paper1

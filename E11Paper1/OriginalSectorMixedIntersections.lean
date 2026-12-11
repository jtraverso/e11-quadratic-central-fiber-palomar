module

public import E11Paper1.OriginalCrossedActualIntersectionDescent
public import E11Paper1.OriginalSectorMixedTripleRoutes
public import E11Paper1.OriginalSectorSmoothDiagonal

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 550000

namespace OriginalSectorMixedIntersections
open OriginalExceptionalActualDescent OriginalExceptionalCoveredWholeFaceCover
  OriginalExceptionalDescendedWholeFaceCover OriginalCrossedFinalFacePullbacks
open OriginalSectorMixedTripleRoutes OriginalSectorWholeGraph
  OriginalCrossedForwardGlue OriginalCrossedSmoothGraphBranches

abbrev CoveredPair (a f b g : Fin 4) := pullback (normalizedToWhole a f) (normalizedToWhole b g)
abbrev FinalPair (a f b g : Fin 4) := pullback (descendedToFinal a f) (descendedToFinal b g)

def pairProjection (a f b g : Fin 4) : CoveredPair a f b g ⟶ FinalPair a f b g :=
  pullback.map _ _ _ _ (faceDescent a f) (faceDescent b g) descent
    (global_descent_factor a f) (global_descent_factor b g)

@[reassoc] theorem pairProjection_fst (a f b g : Fin 4) :
    pairProjection a f b g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ faceDescent a f := by
  simp [pairProjection, pullback.map]

@[reassoc] theorem pairProjection_snd (a f b g : Fin 4) :
    pairProjection a f b g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ faceDescent b g := by
  simp [pairProjection, pullback.map]

theorem pairProjection_isPullback (a f b g : Fin 4) :
    IsPullback (pairProjection a f b g) (pullback.fst _ _) (pullback.fst _ _) (faceDescent a f) := by
  have hw : IsPullback (pairProjection a f b g ≫ pullback.snd _ _) (pullback.fst _ _)
      (descendedToFinal b g) (faceDescent a f ≫ descendedToFinal a f) := by
    rw [pairProjection_snd, ← global_descent_factor]
    exact (IsPullback.of_hasPullback (normalizedToWhole a f) (normalizedToWhole b g)).flip.paste_horiz
      (face_isPullback b g).flip
  exact hw.of_right (pairProjection_fst a f b g)
    (IsPullback.of_hasPullback (descendedToFinal a f) (descendedToFinal b g)).flip

def finalToWhole (a f b g : Fin 4) : FinalPair a f b g ⟶ OriginalExceptionalFinal.Model :=
  pullback.fst _ _ ≫ descendedToFinal a f

theorem actualPair_isPullback (a f b g : Fin 4) :
    IsPullback (pullback.fst _ _ ≫ normalizedToWhole a f) (pairProjection a f b g)
      descent (finalToWhole a f b g) :=
  ((pairProjection_isPullback a f b g).paste_vert (face_isPullback a f).flip).flip

theorem pairProjection_fpqc (a f b g : Fin 4) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (pairProjection a f b g) := by
  have h := (pairProjection_isPullback a f b g).flip
  have hf := OriginalCrossedActualFinalIntersections.faceDescent_fpqc a f
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hf.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hf.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hf.2⟩

instance pairProjection_epi (a f b g : Fin 4) : Epi (pairProjection a f b g) := by
  letI : Surjective (pairProjection a f b g) := (pairProjection_fpqc a f b g).1.1
  letI : Flat (pairProjection a f b g) := (pairProjection_fpqc a f b g).1.2
  exact Flat.epi_of_flat_of_surjective _

instance finalToWhole_open (a f b g : Fin 4) : IsOpenImmersion (finalToWhole a f b g) := by
  unfold finalToWhole
  infer_instance

theorem finalToWhole_range (a f b g : Fin 4) :
    Set.range (finalToWhole a f b g) ⊆ domain a b := by
  rintro _ ⟨z, rfl⟩
  have h : finalToWhole a f b g = pullback.snd _ _ ≫ descendedToFinal b g := pullback.condition
  exact ⟨face_range a f ⟨(pullback.fst (descendedToFinal a f) (descendedToFinal b g)) z, rfl⟩,
    face_range b g ⟨(pullback.snd (descendedToFinal a f) (descendedToFinal b g)) z, by rw [h]; rfl⟩⟩

def finalMap (a f b g : Fin 4) : FinalPair a f b g ⟶ (domain a b).toScheme :=
  opensLift (domain a b) (finalToWhole a f b g) (finalToWhole_range a f b g)

theorem cover (a b : Fin 4) (x : OriginalExceptionalFinal.Model) (hx : x ∈ domain a b) :
    ∃ q : Fin 4 × Fin 4, x ∈ Set.range (finalToWhole a q.1 b q.2) := by
  obtain ⟨f, y, hy⟩ := whole_cover a x hx.1
  obtain ⟨g, z, hz⟩ := whole_cover b x hx.2
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (descendedToFinal a f) (descendedToFinal b g)) y z (hy.trans hz.symm)
  exact ⟨(f, g), w, by simpa only [finalToWhole, Scheme.Hom.comp_apply, hw] using hy⟩

def coveredMap (a f b g : Fin 4) : CoveredPair a f b g ⟶ (domain a b).toScheme :=
  pairProjection a f b g ≫ finalMap a f b g

/-- The mixed comparison is determined by its restrictions to the full quadratic
base changes of the sixteen actual intersections of the descended faces. -/
theorem agreement_iff (a b : Fin 4) :
    direct a b = viaSmooth a b ↔
      ∀ f g : Fin 4, coveredMap a f b g ≫ direct a b = coveredMap a f b g ≫ viaSmooth a b := by
  constructor
  · intro h f g
    rw [h]
  · intro h
    apply pieceGlue_hom_ext (domain a b) (fun q : Fin 4 × Fin 4 => finalToWhole a q.1 b q.2)
      (fun q => finalToWhole_range a q.1 b q.2) (cover a b)
    intro q
    change finalMap a q.1 b q.2 ≫ direct a b = finalMap a q.1 b q.2 ≫ viaSmooth a b
    apply (cancel_epi (pairProjection a q.1 b q.2)).mp
    simpa only [coveredMap, Category.assoc] using h q.1 q.2

theorem finalMap_left (a f b g : Fin 4) : finalMap a f b g ≫ left a b =
    pullback.fst _ _ ≫ opensLift (commonOpen a) (descendedToFinal a f) (face_range a f) := by
  apply (cancel_mono (commonOpen a).ι).mp
  simp only [Category.assoc, left, opensLift_ι]
  rw [finalMap, opensLift_ι]
  rfl

theorem finalMap_right (a f b g : Fin 4) : finalMap a f b g ≫ right a b =
    pullback.snd _ _ ≫ opensLift (commonOpen b) (descendedToFinal b g) (face_range b g) := by
  apply (cancel_mono (commonOpen b).ι).mp
  simp only [Category.assoc, right, opensLift_ι]
  rw [finalMap, opensLift_ι]
  exact pullback.condition

theorem covered_left_forward (a f b g : Fin 4) :
    coveredMap a f b g ≫ left a b ≫ forward a =
      pullback.fst _ _ ≫ OriginalCrossedActualIntersectionDescent.coveredSmoothMap a f := by
  rw [coveredMap, Category.assoc, ← Category.assoc (finalMap a f b g), finalMap_left]
  simp only [Category.assoc, forward_face]
  rw [pairProjection_fst_assoc,
    OriginalCrossedActualIntersectionDescent.face_comparison_factor]

theorem covered_direct (a f b g : Fin 4) :
    coveredMap a f b g ≫ direct a b =
      pullback.snd _ _ ≫ OriginalCrossedActualIntersectionDescent.coveredSmoothMap b g := by
  rw [direct, coveredMap, Category.assoc, ← Category.assoc (finalMap a f b g), finalMap_right]
  simp only [Category.assoc, forward_face]
  rw [pairProjection_snd_assoc,
    OriginalCrossedActualIntersectionDescent.face_comparison_factor]

theorem covered_first (a f b g : Fin 4) :
    (coveredMap a f b g ≫ first a b) ≫ (originalW (i a) (i b)).ι =
      pullback.fst _ _ ≫ OriginalCrossedActualIntersectionDescent.coveredSmoothMap a f := by
  rw [Category.assoc, first, opensLift_ι, covered_left_forward]

theorem diagonal (a : Fin 4) : direct a a = viaSmooth a a := by
  have h : right a a = left a a := by
    apply (cancel_mono (commonOpen a).ι).mp
    rw [right, left, opensLift_ι]
  rw [direct, h, viaSmooth, OriginalSectorSmoothCocycle.diagonal, Category.id_comp, first, opensLift_ι]

end OriginalSectorMixedIntersections
end
end E11Paper1



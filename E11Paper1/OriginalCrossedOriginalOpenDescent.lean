module

public import E11Paper1.OriginalCrossedEffectiveDescent

@[expose] public section

/-! Identify the fixed smooth endpoint with the actual original chart on the
common coefficient open. Isomorphy is proved by fpqc descent, not assumed. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace QuadraticInvariantMorphism
variable {X Y : Scheme} (d : X ≅ X) (f : X ⟶ Y) (hf : d.hom ≫ f = f)

/-- An actual quadratic base-change presentation identifies the invariant
spectrum with the given affine downstairs endpoint. -/
theorem lift_isIso_of_isPullback {B : Type} [CommRing B] [Invertible (2 : B)]
    [IsAffine X] [IsAffine Y] (u : Bˣ)
    (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)))
    (q : Y ⟶ Spec (CommRingCat.of B))
    (hd : d.hom ≫ d.hom = 𝟙 X)
    (hp : d.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)
    (sq : IsPullback f p q (quadraticUnitCoverMap u)) : IsIso (lift d f hf) := by
  let b := Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u p d hp))
  have he : IsPullback (quadraticAffineSchemeDescentMap d) p b (quadraticUnitCoverMap u) :=
    quadraticAffineSchemeEffectiveDescent_isPullback u p d hd hp
  letI : Surjective (quadraticAffineSchemeDescentMap d) :=
    MorphismProperty.of_isPullback he.flip (quadraticUnitCoverMap_surjective_general u)
  letI : Flat (quadraticAffineSchemeDescentMap d) :=
    MorphismProperty.of_isPullback he.flip (quadraticUnitCoverMap_fpqc u).1.2
  letI := Flat.epi_of_flat_of_surjective (quadraticAffineSchemeDescentMap d)
  have hb : lift d f hf ≫ q = b := by
    apply (cancel_epi (quadraticAffineSchemeDescentMap d)).mp
    rw [← Category.assoc, factor]
    exact sq.w.trans he.w.symm
  have hw : IsPullback ((𝟙 X) ≫ p) (quadraticAffineSchemeDescentMap d)
      (quadraticUnitCoverMap u) (lift d f hf ≫ q) := by
    rw [Category.id_comp, hb]
    exact he.flip
  have hs : IsPullback (𝟙 X) (quadraticAffineSchemeDescentMap d) f (lift d f hf) :=
    hw.of_right (by simpa only [Category.id_comp] using (factor d f hf).symm) sq.flip
  have hc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) f := by
    have h := sq.flip
    have hu := quadraticUnitCoverMap_fpqc u
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
      MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hs hc (show IsIso (𝟙 X) from inferInstance)
end QuadraticInvariantMorphism

namespace OriginalCrossedOriginalOpenDescent
open OriginalCrossedActualInvolutions OriginalCrossedEffectiveDescent
  OriginalExceptionalSmoothCoveredComparison OriginalExceptionalCommonRoot
abbrev PolynomialBase := MvPolynomial (Fin 4) ℂ

def baseHom (k : Fin 4) : PolynomialBase →+* Coefficients k :=
  (algebraMap (Face k) (Coefficients k)).comp (OriginalCommonFaceCoefficientSquares.polynomialToCommon k)

def baseMap (k : Fin 4) := Spec.map (CommRingCat.ofHom (baseHom k))

theorem cover_base (k : Fin 4) : quadraticUnitCoverMap (leftUnit k) ≫ baseMap k =
    Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom) := by
  rw [quadraticUnitCoverMap, baseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact OriginalCommonFaceCoefficientSquares.right_base_square k

abbrev SmoothDown (k f : Fin 4) := pullback
  (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f))) (baseMap k)

def forgetCover (k f : Fin 4) : SmoothCovered k f ⟶ SmoothDown k f :=
  pullback.map _ _ _ _ (𝟙 _) (quadraticUnitCoverMap (leftUnit k)) (𝟙 _)
    (by simp) (by simpa only [Category.comp_id] using (cover_base k).symm)

@[reassoc] theorem forgetCover_original (k f : Fin 4) : forgetCover k f ≫ pullback.fst _ _ =
    pullback.fst _ _ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
@[reassoc] theorem forgetCover_base (k f : Fin 4) : forgetCover k f ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ quadraticUnitCoverMap (leftUnit k) := pullback.lift_snd _ _ _

theorem forgetCover_isPullback (k f : Fin 4) : IsPullback (forgetCover k f)
    (pullback.snd _ _) (pullback.snd _ _) (quadraticUnitCoverMap (leftUnit k)) := by
  have hw : IsPullback (forgetCover k f ≫ pullback.fst _ _) (pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
      (quadraticUnitCoverMap (leftUnit k) ≫ baseMap k) := by
    rw [forgetCover_original, cover_base]
    exact IsPullback.of_hasPullback _ _
  exact hw.of_right (forgetCover_base k f) (IsPullback.of_hasPullback _ _)

@[reassoc] theorem deck_base (k : Fin 4) : (commonDeck k).hom ≫ quadraticUnitCoverMap (leftUnit k) =
    quadraticUnitCoverMap (leftUnit k) := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv (leftUnit k)).toRingHom) ≫ _ = _
  rw [quadraticUnitCoverMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext (AlgEquiv.commutes (quadraticUnitDeckEquiv (leftUnit k)))

theorem forgetCover_invariant (k f : Fin 4) : (smoothDeckIso k f).hom ≫ forgetCover k f = forgetCover k f := by
  change smoothDeck k f ≫ forgetCover k f = forgetCover k f
  apply pullback.hom_ext
  · rw [Category.assoc, forgetCover_original, smoothDeck_original]
  · rw [Category.assoc, forgetCover_base, ← Category.assoc, smoothDeck_coefficient,
      Category.assoc, deck_base]

def fixedToOriginal (k f : Fin 4) : SmoothFixed k f ⟶ SmoothDown k f :=
  QuadraticInvariantMorphism.lift (smoothDeckIso k f) (forgetCover k f) (forgetCover_invariant k f)

@[reassoc] theorem fixedToOriginal_factor (k f : Fin 4) :
    quadraticAffineSchemeDescentMap (smoothDeckIso k f) ≫ fixedToOriginal k f = forgetCover k f :=
  QuadraticInvariantMorphism.factor _ _ _

instance fixedToOriginal_isIso (k f : Fin 4) : IsIso (fixedToOriginal k f) :=
  QuadraticInvariantMorphism.lift_isIso_of_isPullback (smoothDeckIso k f) (forgetCover k f)
    (forgetCover_invariant k f) (leftUnit k) (pullback.snd _ _) (pullback.snd _ _)
    (smoothDeck_sq k f) (smoothDeck_coefficient k f) (forgetCover_isPullback k f)

/-- Endpoint is the original smooth chart, before the root cover. -/
def smoothFixedOriginalIso (k f : Fin 4) : SmoothFixed k f ≅ SmoothDown k f := asIso (fixedToOriginal k f)

def actualDescendedComparison (k f : Fin 4) : OriginalExceptionalActualDescent.DescendedFace k f ≅ SmoothDown k f :=
  (fixedComparison k f) ≪≫ smoothFixedOriginalIso k f

@[reassoc] theorem actualDescendedComparison_factor (k f : Fin 4) :
    quadraticAffineSchemeDescentMap (OriginalExceptionalActualDescent.normalizedDeck k f) ≫
      (actualDescendedComparison k f).hom = (actualCoveredComparison k f).hom ≫ forgetCover k f := by
  rw [actualDescendedComparison, Iso.trans_hom, ← Category.assoc, factor, Category.assoc]
  exact congrArg ((actualCoveredComparison k f).hom ≫ ·) (fixedToOriginal_factor k f)

end OriginalCrossedOriginalOpenDescent
end
end E11Paper1

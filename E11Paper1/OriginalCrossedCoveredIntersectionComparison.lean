module

public import E11Paper1.OriginalCrossedIntersectionUnitNormalization

@[expose] public section

/-! The existing covered cross comparison restricts to the full common-face
comparison. Both coefficient pullbacks and the actual source maps are explicit. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedCoveredIntersectionComparison
open OriginalCrossedFaceIntersections OriginalExceptionalSmoothCoveredComparison
  OriginalCommonFaceCoefficientCharacters OriginalCommonFaceCoefficientSquares

def pairExceptionalCoefficient (k f g : Fin 4) :=
  (exceptionalRingRestriction ℂ k f g).comp (exceptionalHom k f)
def pairSmoothCoefficient (k f g : Fin 4) :=
  (sparseRingRestriction ℂ f g).comp (smoothHom k f)

theorem coefficient_square (k f g : Fin 4) : (pairRingIso ℂ k f g).toRingHom.comp (pairExceptionalCoefficient k f g) =
    pairSmoothCoefficient k f g := by
  rw [pairExceptionalCoefficient, ← RingHom.comp_assoc, ring_square, RingHom.comp_assoc]
  change (sparseRingRestriction ℂ f g).comp ((OriginalExceptionalFaceLattice.faceRingIso k f).toRingHom.comp
    (exceptionalHom k f)) = _
  rw [cross_coefficient]
  rfl

def pairSchemeIso (k f g : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ (SparsePair f g))) ≅
      Spec (CommRingCat.of (AddMonoidAlgebra ℂ (ExceptionalPair k f g))) :=
  Scheme.Spec.mapIso (pairRingIso ℂ k f g).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem raw_square (k f g : Fin 4) : (pairSchemeIso k f g).hom ≫
    Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) =
      Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g)) ≫ (OriginalExceptionalFaceLattice.faceSchemeIso k f).hom := by
  change Spec.map (CommRingCat.ofHom (pairRingIso ℂ k f g).toRingHom) ≫ _ =
    _ ≫ Spec.map (CommRingCat.ofHom (OriginalExceptionalFaceLattice.faceRingIso k f).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (ring_square ℂ k f g)

@[reassoc] theorem raw_inverse_square (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) ≫ (OriginalExceptionalFaceLattice.faceSchemeIso k f).inv =
      (pairSchemeIso k f g).inv ≫ Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g)) := by
  apply (cancel_epi (pairSchemeIso k f g).hom).mp
  rw [← Category.assoc, raw_square, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

@[reassoc] theorem pair_base (k f g : Fin 4) : (pairSchemeIso k f g).hom ≫
    Spec.map (CommRingCat.ofHom (pairExceptionalCoefficient k f g)) =
      Spec.map (CommRingCat.ofHom (pairSmoothCoefficient k f g)) := by
  change Spec.map (CommRingCat.ofHom (pairRingIso ℂ k f g).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, coefficient_square]

@[reassoc] theorem pair_inverse_base (k f g : Fin 4) : (pairSchemeIso k f g).inv ≫
    Spec.map (CommRingCat.ofHom (pairSmoothCoefficient k f g)) =
      Spec.map (CommRingCat.ofHom (pairExceptionalCoefficient k f g)) := by
  apply (cancel_epi (pairSchemeIso k f g).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact (pair_base k f g).symm

abbrev ExceptionalCoveredPair (k f g : Fin 4) := pullback
  (Spec.map (CommRingCat.ofHom (pairExceptionalCoefficient k f g))) (Spec.map (CommRingCat.ofHom (scalar k)))
abbrev SmoothCoveredPair (k f g : Fin 4) := pullback
  (Spec.map (CommRingCat.ofHom (pairSmoothCoefficient k f g))) (Spec.map (CommRingCat.ofHom (scalar k)))

def pairCrossMap (k f g : Fin 4) : ExceptionalCoveredPair k f g ⟶ SmoothCoveredPair k f g :=
  pullback.map _ _ _ _ (pairSchemeIso k f g).inv (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (pair_inverse_base k f g).symm) (by simp)
instance pairCrossMap_isIso (k f g : Fin 4) : IsIso (pairCrossMap k f g) := by unfold pairCrossMap; infer_instance

def pairComparison (k f g : Fin 4) : ExceptionalCoveredPair k f g ≅ SmoothCoveredPair k f g := asIso (pairCrossMap k f g)

@[reassoc] theorem pairComparison_raw (k f g : Fin 4) : (pairComparison k f g).hom ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (pairSchemeIso k f g).inv := by simp [pairComparison, pairCrossMap, pullback.map]
@[reassoc] theorem pairComparison_coefficient (k f g : Fin 4) : (pairComparison k f g).hom ≫ pullback.snd _ _ =
    pullback.snd _ _ := by simp [pairComparison, pairCrossMap, pullback.map]

def toExceptionalFace (k f g : Fin 4) : ExceptionalCoveredPair k f g ⟶ OriginalExceptionalActualFace.NormalizedCoveredFace k f :=
  (exceptional_isPullback k f).lift
    (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g))) (pullback.snd _ _) (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact pullback.condition)

def toSmoothFace (k f g : Fin 4) : SmoothCoveredPair k f g ⟶
    Spec (CommRingCat.of (OriginalSmoothNormalizedCoefficientPullback.Ring k f)) :=
  (smooth_isPullback k f).lift
    (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g))) (pullback.snd _ _) (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact pullback.condition)

@[reassoc] theorem toExceptionalFace_raw (k f g : Fin 4) : toExceptionalFace k f g ≫
    OriginalExceptionalCoefficientPullback.rawProjection k f =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) :=
  (exceptional_isPullback k f).lift_fst _ _ _
@[reassoc] theorem toExceptionalFace_coefficient (k f g : Fin 4) : toExceptionalFace k f g ≫
    OriginalExceptionalActualCommonBase.commonCoverProjection k f = pullback.snd _ _ :=
  (exceptional_isPullback k f).lift_snd _ _ _
@[reassoc] theorem toSmoothFace_raw (k f g : Fin 4) : toSmoothFace k f g ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)) =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g)) :=
  (smooth_isPullback k f).lift_fst _ _ _
@[reassoc] theorem toSmoothFace_coefficient (k f g : Fin 4) : toSmoothFace k f g ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)) = pullback.snd _ _ :=
  (smooth_isPullback k f).lift_snd _ _ _

/-- Full-face restriction of the EXISTING comparison, not a new transported action. -/
theorem intrinsic_face_square (k f g : Fin 4) : toExceptionalFace k f g ≫ (intrinsicComparison k f).hom =
    (pairComparison k f g).hom ≫ toSmoothFace k f g := by
  apply (smooth_isPullback k f).hom_ext
  · simp only [Category.assoc, intrinsicComparison_raw, toExceptionalFace_raw_assoc,
      raw_inverse_square, toSmoothFace_raw, pairComparison_raw_assoc]
  · rw [Category.assoc, intrinsicComparison_coefficient, toExceptionalFace_coefficient,
      Category.assoc, toSmoothFace_coefficient, pairComparison_coefficient]

def toActualSmoothFace (k f g : Fin 4) := toSmoothFace k f g ≫ (OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f).hom

theorem actual_face_square (k f g : Fin 4) : toExceptionalFace k f g ≫ (actualCoveredComparison k f).hom =
    (pairComparison k f g).hom ≫ toActualSmoothFace k f g := by
  rw [actualCoveredComparison, Iso.trans_hom, ← Category.assoc, intrinsic_face_square, Category.assoc]
  rfl

def exceptionalParameter (k f g : Fin 4) := toExceptionalFace k f g ≫
  OriginalExceptionalActualParameter.normalizedParameter k f
def smoothParameter (k f g : Fin 4) := toActualSmoothFace k f g ≫
  OriginalCrossedParameterCompatibility.smoothParameter k f

@[reassoc] theorem comparison_parameter (k f g : Fin 4) : (pairComparison k f g).hom ≫ smoothParameter k f g =
    exceptionalParameter k f g := by
  rw [smoothParameter, ← Category.assoc, ← actual_face_square, Category.assoc,
    OriginalCrossedParameterCompatibility.actual_parameter]
  rfl

def literalZeroMap (k f g : Fin 4) :
    pullback (exceptionalParameter k f g) (polynomialZeroLocusι ℂ) ⟶
      pullback (smoothParameter k f g) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (pairComparison k f g).hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (comparison_parameter k f g).symm) (by simp)
instance literalZeroMap_isIso (k f g : Fin 4) : IsIso (literalZeroMap k f g) := by
  unfold literalZeroMap
  infer_instance

def literalZeroIso (k f g : Fin 4) :
    pullback (exceptionalParameter k f g) (polynomialZeroLocusι ℂ) ≅
      pullback (smoothParameter k f g) (polynomialZeroLocusι ℂ) := asIso (literalZeroMap k f g)

@[reassoc] theorem literalZero_original (k f g : Fin 4) : (literalZeroIso k f g).hom ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (pairComparison k f g).hom := by simp [literalZeroIso, literalZeroMap, pullback.map]
@[reassoc] theorem literalZero_zero (k f g : Fin 4) : (literalZeroIso k f g).hom ≫ pullback.snd _ _ =
    pullback.snd _ _ := by simp [literalZeroIso, literalZeroMap, pullback.map]

end OriginalCrossedCoveredIntersectionComparison
end
end E11Paper1

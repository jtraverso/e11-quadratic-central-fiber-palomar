module

public import E11Paper1.OriginalCrossedActualInvolutions

@[expose] public section

/-! Restrict the ACTUAL exceptional deck action to its intrinsic toric face.
The action and its degree are derived from the fixed chart action. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalExceptionalRawDeckCoordinates
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalActualDescent
abbrev rawProjection := OriginalExceptionalCoefficientPullback.rawProjection

def degree (k f : Fin 4) : exceptionalDual k f →+ ℤ where
  toFun m := m.val 0
  map_zero' := rfl
  map_add' _ _ := rfl

def rawDeck (k f : Fin 4) := Scheme.Spec.mapIso
  (gradedMonoidTwist (degree k f) (-1 : ℂˣ)).toRingEquiv.toCommRingCatIso.op

theorem actualRingIso_character (k f : Fin 4)
    (x : E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace) :
    actualRingIso k f (e11FaceCharacterTwist ℂ (atlasIndex k f) boundaryFace (-1) x) =
      gradedMonoidTwist (degree k f) (-1 : ℂˣ) (actualRingIso k f x) := by
  simp only [actualRingIso, RingEquiv.trans_apply, e11FaceCharacterTwist_normalForm]
  have h := monoidCharacterTwist_mapDomain (globalFaceEquiv k f).symm.toAddMonoidHom
    (gradingUnitCharacter (e11FaceCharacterDegree (atlasIndex k f) boundaryFace) (-1 : ℂˣ))
    (gradingUnitCharacter (degree k f) (-1 : ℂˣ)) (fun _ => rfl)
  exact (RingHom.congr_fun h
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace x)).symm

@[reassoc] theorem rawDeck_base (k f : Fin 4) : (rawDeck k f).hom ≫ (actualSchemeIso k f).hom =
    (actualSchemeIso k f).hom ≫ (rawFaceDeck k f).hom := by
  change Spec.map (CommRingCat.ofHom (gradedMonoidTwist (degree k f) (-1 : ℂˣ)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (actualRingIso k f).toRingHom) =
      Spec.map (CommRingCat.ofHom (actualRingIso k f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (e11FaceCharacterTwist ℂ (atlasIndex k f) boundaryFace (-1)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro x
  exact (actualRingIso_character k f x).symm

def faceProjection (k f : Fin 4) := pullback.fst (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace)
  (pullback.fst (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) OriginalExceptionalActualFace.coverMap)

@[reassoc] theorem chartFaceIso_face (k f : Fin 4) : (chartFaceIso k f).hom ≫ faceProjection k f =
    rawProjection k f ≫ (actualSchemeIso k f).hom := by
  unfold chartFaceIso faceProjection
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackRightPullbackFstIso_inv_fst]
  change specializedMap k f ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

@[reassoc] theorem actualDeck_face (k f : Fin 4) : actualDeck k f ≫ faceProjection k f =
    faceProjection k f ≫ (rawFaceDeck k f).hom := by
  exact pullback.lift_fst _ _ _

@[reassoc] theorem normalizedDeck_face (k f : Fin 4) :
    (normalizedDeck k f).hom ≫ rawProjection k f ≫ (actualSchemeIso k f).hom =
      rawProjection k f ≫ (actualSchemeIso k f).hom ≫ (rawFaceDeck k f).hom := by
  rw [← chartFaceIso_face]
  simp only [normalizedDeck, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  change (chartFaceIso k f).hom ≫ actualDeck k f ≫ faceProjection k f = _
  rw [actualDeck_face, chartFaceIso_face_assoc]

/-- Actual exceptional action on the raw projection, with no assumed
cross-model equivariance. -/
@[reassoc] theorem normalizedDeck_raw (k f : Fin 4) : (normalizedDeck k f).hom ≫ rawProjection k f =
    rawProjection k f ≫ (rawDeck k f).hom := by
  apply (cancel_mono (actualSchemeIso k f).hom).mp
  simp only [Category.assoc, rawDeck_base]
  exact normalizedDeck_face k f

theorem character_degree_even (k : Fin 4) (m : Fin 4 → ℤ) :
    ∃ n : ℤ, characterEquiv k m 3 = m 0 + 2*n := by
  fin_cases k
  · refine ⟨m 1 - m 0,?_⟩
    simp [characterEquiv_apply, characterMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  all_goals
    refine ⟨0,?_⟩
    simp [characterEquiv_apply, characterMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem character_sign (k f : Fin 4) (m : exceptionalDual k f) :
    (-1 : ℂˣ) ^ degree k f m = (-1 : ℂˣ) ^ ((faceEquiv k f m).val 3) := by
  obtain ⟨n,hn⟩ := character_degree_even k m.val
  change (-1 : ℂˣ) ^ m.val 0 = (-1 : ℂˣ) ^ (characterEquiv k m.val 3)
  rw [hn, zpow_add, zpow_mul]
  have hs : (-1 : ℂˣ) ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat, pow_two, neg_mul_neg, one_mul]
  rw [hs, one_zpow, mul_one]

theorem faceRingIso_character (k f : Fin 4) :
    (gradedMonoidTwist (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ)).toRingHom.comp (faceRingIso k f).toRingHom =
      (faceRingIso k f).toRingHom.comp (gradedMonoidTwist (degree k f) (-1 : ℂˣ)).toRingHom := by
  exact monoidCharacterTwist_mapDomain (faceEquiv k f).toAddMonoidHom
    (gradingUnitCharacter (degree k f) (-1 : ℂˣ))
    (gradingUnitCharacter (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ))
    (character_sign k f)

end OriginalExceptionalRawDeckCoordinates
end
end E11Paper1

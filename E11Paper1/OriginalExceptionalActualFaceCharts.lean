module

public import E11Paper1.OriginalExceptionalFaceCoefficients

@[expose] public section

/-! Identification with the ACTUAL exceptional face localization and its
ACTUAL coefficient-specialized covered chart. This is not a replacement
of the final descended source by a normalized source. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalActualFace
open OriginalExceptionalFaceLattice

def boundaryFace : Finset (Fin 4) := {0,1,2}
def atlasIndex (k f : Fin 4) := e11ExceptionalChartIndex (exceptionalIndex k f)

theorem local_global_pairing (k f : Fin 4) (m : Fin 4 → ℤ) (l : Fin 3) :
    e11AffineChartPairingEquiv (atlasIndex k f) (e11LocalToGlobalCharacter m) l.castSucc =
      spPair m (exceptionalRay k f l) := by
  rw [e11AffineChartPairingEquiv_apply, e11AffineChartMatrix_eq_globalCellMatrix]
  change refinedRayCharacterPairing (e11LocalToGlobalCharacter m)
    (e11AffineChartGlobalCell (e11ExceptionalChartIndex (exceptionalIndex k f)) l.castSucc) = _
  rw [e11ExceptionalChart_localCell, e11LocalToGlobalCharacter_pairing]
  change (∑ j : Fin 4, exceptionalRay k f l j * m j) = ∑ j : Fin 4, m j * exceptionalRay k f l j
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem face_lt_three (l : Fin 4) (hl : l ∈ boundaryFace) : l.val < 3 := by
  fin_cases l <;> simp_all [boundaryFace]

def globalFaceEquiv (k f : Fin 4) : exceptionalDual k f ≃+
    e11AffineChartFaceDualSemigroup (atlasIndex k f) boundaryFace where
  toFun m := ⟨e11LocalToGlobalCharacter m.val, by
    rw [mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix]
    intro l hl
    let p : Fin 3 := ⟨l.val, face_lt_three l hl⟩
    have h : 0 ≤ e11AffineChartPairingEquiv (atlasIndex k f)
        (e11LocalToGlobalCharacter m.val) p.castSucc := by
      rw [local_global_pairing]
      exact m.property p
    rw [e11AffineChartPairingEquiv_apply] at h
    exact h⟩
  invFun m := ⟨e11LocalToGlobalCharacter.symm m.val, by
    intro l
    have h := (mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix
      (atlasIndex k f) boundaryFace m.val).mp m.property l.castSucc
      (by fin_cases l <;> simp [boundaryFace])
    rw [← local_global_pairing, AddEquiv.apply_symm_apply,
      e11AffineChartPairingEquiv_apply]
    exact h⟩
  left_inv m := Subtype.ext (e11LocalToGlobalCharacter.symm_apply_apply m.val)
  right_inv m := Subtype.ext (e11LocalToGlobalCharacter.apply_symm_apply m.val)
  map_add' m n := Subtype.ext (e11LocalToGlobalCharacter.map_add m.val n.val)

def actualRingIso (k f : Fin 4) : E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace ≃+*
    AddMonoidAlgebra ℂ (exceptionalDual k f) :=
  (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace).trans
    (AddMonoidAlgebra.domCongr ℂ ℂ (globalFaceEquiv k f).symm).toRingEquiv

/-- The normalized face is the existing localized toric chart. -/
def actualSchemeIso (k f : Fin 4) :
    Spec (CommRingCat.of (AddMonoidAlgebra ℂ (exceptionalDual k f))) ≅
      E11AffineChartFaceOpen ℂ (atlasIndex k f) boundaryFace :=
  Scheme.Spec.mapIso (actualRingIso k f).toCommRingCatIso.op

def faceToEquation (k f : Fin 4) : E11AffineChartFaceOpen ℂ (atlasIndex k f) boundaryFace ⟶
    Spec (CommRingCat.of (QuadraticEquationAlgebra (e11BaseQuarticMonomial ℂ))) :=
  e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace ≫
    e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)

def normalizedToEquation (k f : Fin 4) := (actualSchemeIso k f).hom ≫ faceToEquation k f
abbrev coverMap := e11UnitUntwistedCoverMap ℂ OriginalExceptionalFinal.coefficientHom OriginalExceptionalFinal.unit
abbrev NormalizedCoveredFace (k f : Fin 4) : Scheme := pullback (normalizedToEquation k f) coverMap
abbrev ActualSpecializedFace (k f : Fin 4) : Scheme := pullback (faceToEquation k f) coverMap

def specializedMap (k f : Fin 4) : NormalizedCoveredFace k f ⟶ ActualSpecializedFace k f :=
  pullback.map _ _ _ _ (actualSchemeIso k f).hom (𝟙 _) (𝟙 _)
    (by simp [normalizedToEquation])
    ((Category.comp_id coverMap).trans (Category.id_comp coverMap).symm)
instance (k f : Fin 4) : IsIso (specializedMap k f) := by unfold specializedMap; infer_instance

def specializedIso (k f : Fin 4) : NormalizedCoveredFace k f ≅ ActualSpecializedFace k f :=
  asIso (specializedMap k f)

abbrev ActualChartFace (k f : Fin 4) : Scheme :=
  pullback (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace)
    (pullback.fst (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) coverMap)

/-- Identification with the open of the ACTUAL covered exceptional chart. -/
def chartFaceIso (k f : Fin 4) : NormalizedCoveredFace k f ≅ ActualChartFace k f :=
  specializedIso k f ≪≫
    (pullbackRightPullbackFstIso (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f))
      coverMap (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace)).symm

def faceToChart (k f : Fin 4) : ActualChartFace k f ⟶
    e11UnitTwistedExceptionalChart OriginalExceptionalFinal.unit ℂ
      OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) := pullback.snd _ _

instance (k f : Fin 4) : IsOpenImmersion (faceToChart k f) := by
  exact isOpenImmersion_stableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace)
      (pullback.fst (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) coverMap))
    (e11AffineChartFaceOpen_isOpenImmersion ℂ (atlasIndex k f) boundaryFace)

@[reassoc]
theorem chartFaceIso_cover (k f : Fin 4) :
    (chartFaceIso k f).hom ≫ faceToChart k f ≫
      pullback.snd (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) coverMap =
    pullback.snd (normalizedToEquation k f) coverMap := by
  unfold chartFaceIso faceToChart
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]
  change specializedMap k f ≫ pullback.snd _ _ = _
  unfold specializedMap pullback.map
  erw [pullback.lift_snd, Category.comp_id]

def toFinal (k f : Fin 4) : ActualChartFace k f ⟶ OriginalExceptionalFinal.Model :=
  faceToChart k f ≫ e11UnitExceptionalChartDescentMap OriginalExceptionalFinal.unit ℂ
    OriginalExceptionalFinal.coefficientHom (exceptionalIndex k f) ≫
      OriginalExceptionalFinal.chart (exceptionalIndex k f)

end OriginalExceptionalActualFace
end
end E11Paper1

module

public import E11Paper1.OriginalExceptionalRawWholeFaceCover

@[expose] public section

/-! The cofinal four-face cover after ACTUAL coefficient specialization and
on the ACTUAL common coefficient-root base change of the whole source. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalCoveredWholeFaceCover
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalActualDescent
open OriginalExceptionalActualCommonBase
abbrev Covered := e11UnitTwistedExceptionalModel ℂ OriginalExceptionalFinal.coefficientHom OriginalExceptionalFinal.unit
abbrev equationMap := e11ExceptionalEquationSubdivisionMap ℂ
abbrev rawProjection : Covered ⟶ (e11ExceptionalSchemeGlueData ℂ).glued := pullback.fst equationMap OriginalExceptionalActualFace.coverMap
abbrev coefficientProjection := e11UnitTwistedExceptionalCoverProjection OriginalExceptionalFinal.unit ℂ OriginalExceptionalFinal.coefficientHom

theorem face_equation (k f : Fin 4) : faceToEquation k f =
    OriginalExceptionalRawWholeFaceCover.faceToGlued k f ≫ equationMap := by
  simp only [faceToEquation, OriginalExceptionalRawWholeFaceCover.faceToGlued,
    e11ExceptionalChartEquationMap, Category.assoc]
  rfl

def coveredFaceMap (k f : Fin 4) : ActualSpecializedFace k f ⟶ Covered :=
  pullback.map _ _ _ _ (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (face_equation k f))
    ((Category.comp_id OriginalExceptionalActualFace.coverMap).trans
      (Category.id_comp OriginalExceptionalActualFace.coverMap).symm)

@[reassoc]
theorem coveredFaceMap_fst (k f : Fin 4) : coveredFaceMap k f ≫ rawProjection =
    pullback.fst (faceToEquation k f) OriginalExceptionalActualFace.coverMap ≫
      OriginalExceptionalRawWholeFaceCover.faceToGlued k f := by
  exact pullback.lift_fst _ _ _
@[reassoc]
theorem coveredFaceMap_snd (k f : Fin 4) : coveredFaceMap k f ≫
    pullback.snd equationMap OriginalExceptionalActualFace.coverMap =
      pullback.snd (faceToEquation k f) OriginalExceptionalActualFace.coverMap := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem coveredFaceMap_isPullback (k f : Fin 4) : IsPullback (coveredFaceMap k f)
    (pullback.fst (faceToEquation k f) OriginalExceptionalActualFace.coverMap)
    rawProjection (OriginalExceptionalRawWholeFaceCover.faceToGlued k f) := by
  have whole : IsPullback (coveredFaceMap k f ≫ pullback.snd equationMap OriginalExceptionalActualFace.coverMap)
      (pullback.fst (faceToEquation k f) OriginalExceptionalActualFace.coverMap)
      OriginalExceptionalActualFace.coverMap
      (OriginalExceptionalRawWholeFaceCover.faceToGlued k f ≫ equationMap) := by
    erw [coveredFaceMap_snd k f, ← face_equation k f]
    exact (IsPullback.of_hasPullback (faceToEquation k f) OriginalExceptionalActualFace.coverMap).flip
  exact whole.of_right (coveredFaceMap_fst k f)
    (IsPullback.of_hasPullback equationMap OriginalExceptionalActualFace.coverMap).flip

instance (k f : Fin 4) : IsOpenImmersion (coveredFaceMap k f) :=
  isOpenImmersion_stableUnderBaseChange.of_isPullback (coveredFaceMap_isPullback k f).flip
    (inferInstance : IsOpenImmersion (OriginalExceptionalRawWholeFaceCover.faceToGlued k f))

@[reassoc]
theorem raw_original : equationMap ≫ Spec.map (CommRingCat.ofHom OriginalExceptionalActualCartierUnit.originalEquationCoefficient) =
    OriginalExceptionalRawWholeFaceCover.originalMap := by
  unfold equationMap
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

@[reassoc]
theorem covered_original : coefficientProjection ≫ quadraticUnitCoverMap OriginalExceptionalFinal.unit ≫
    localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0) =
      rawProjection ≫ OriginalExceptionalRawWholeFaceCover.originalMap := by
  change (pullback.snd equationMap OriginalExceptionalActualFace.coverMap ≫ equationCoverCoefficients) ≫
    quadraticUnitCoverMap OriginalExceptionalFinal.unit ≫ _ = _
  simp only [Category.assoc]
  rw [← equation_coefficient_triangle, ← Category.assoc, ← pullback.condition, Category.assoc, raw_original]
  rfl

def normalizedToWhole (k f : Fin 4) : NormalizedCoveredFace k f ⟶ Covered :=
  (specializedIso k f).hom ≫ coveredFaceMap k f
instance (k f : Fin 4) : IsOpenImmersion (normalizedToWhole k f) := by unfold normalizedToWhole; infer_instance

@[reassoc]
theorem normalized_coefficient (k f : Fin 4) : normalizedToWhole k f ≫ coefficientProjection = coverProjection k f := by
  let h := (specializedIso k f).hom
  let m := coveredFaceMap k f
  let p : Covered ⟶ Spec (CommRingCat.of EquationCover) :=
    pullback.snd equationMap OriginalExceptionalActualFace.coverMap
  let q := pullback.snd (faceToEquation k f) OriginalExceptionalActualFace.coverMap
  let c := equationCoverCoefficients
  have hm : m ≫ p = q := coveredFaceMap_snd k f
  have hh : h ≫ q = pullback.snd (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  change (h ≫ m) ≫ p ≫ c = _
  calc
    _ = h ≫ (m ≫ p) ≫ c :=
      (Category.assoc h m (p ≫ c)).trans (congrArg (fun t => h ≫ t) (Category.assoc m p c).symm)
    _ = h ≫ q ≫ c := congrArg (fun t => h ≫ t ≫ c) hm
    _ = _ := (Category.assoc h q c).symm.trans
      ((congrArg (fun t => t ≫ c) hh).trans (coverProjection_eq k f).symm)

/-- Every specialized point over the actual common root-cover open. -/
theorem whole_cover (k : Fin 4) (z : Covered)
    (hz : coefficientProjection z ∈ Set.range (OriginalExceptionalCommonRootOpen.coverMap k)) :
    ∃ f : Fin 4, ∃ y : NormalizedCoveredFace k f, normalizedToWhole k f y = z := by
  rw [OriginalExceptionalCommonRootOpen.whole_cover_range] at hz
  have hg : OriginalExceptionalCommonPrincipalOpen.gamma k ∉
      (OriginalExceptionalRawWholeFaceCover.originalMap (rawProjection z)).asIdeal := by
    change OriginalExceptionalCommonPrincipalOpen.gamma k ∉
      (localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0)
        (quadraticUnitCoverMap OriginalExceptionalFinal.unit (coefficientProjection z))).asIdeal at hz
    have h := congrArg (fun f => f z) covered_original
    change localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0)
        (quadraticUnitCoverMap OriginalExceptionalFinal.unit (coefficientProjection z)) =
      OriginalExceptionalRawWholeFaceCover.originalMap (rawProjection z) at h
    rwa [← h]
  obtain ⟨f,y,hy⟩ := OriginalExceptionalRawWholeFaceCover.whole_cover k (rawProjection z) hg
  obtain ⟨w,hw,-⟩ := Scheme.exists_preimage_of_isPullback (coveredFaceMap_isPullback k f) z y hy.symm
  refine ⟨f,(specializedIso k f).inv w,?_⟩
  change coveredFaceMap k f ((specializedIso k f).hom ((specializedIso k f).inv w)) = z
  have he := congrArg (fun m => m w) (specializedIso k f).inv_hom_id
  change (specializedIso k f).hom ((specializedIso k f).inv w) = w at he
  rw [he]
  exact hw

abbrev CommonModel (k : Fin 4) := pullback coefficientProjection (OriginalExceptionalCommonRootOpen.coverMap k)
def commonProjection (k : Fin 4) : CommonModel k ⟶ Covered := pullback.fst _ _
instance (k : Fin 4) : IsOpenImmersion (commonProjection k) := by unfold commonProjection; infer_instance

def commonFaceMap (k f : Fin 4) : NormalizedCoveredFace k f ⟶ CommonModel k :=
  pullback.lift (normalizedToWhole k f) (commonCoverProjection k f)
    ((normalized_coefficient k f).trans (commonCoverProjection_fac k f).symm)

@[reassoc]
theorem commonFaceMap_original (k f : Fin 4) : commonFaceMap k f ≫ commonProjection k = normalizedToWhole k f :=
  pullback.lift_fst _ _ _

instance (k f : Fin 4) : IsOpenImmersion (commonFaceMap k f) := by
  haveI : IsOpenImmersion (commonFaceMap k f ≫ commonProjection k) := by rw [commonFaceMap_original]; infer_instance
  exact IsOpenImmersion.of_comp _ (commonProjection k)

/-- Unconditional all-point cover of the whole, fixed exceptional source
changed to the common root cover. No inverse of s is introduced. -/
theorem common_whole_cover (k : Fin 4) (z : CommonModel k) :
    ∃ f : Fin 4, ∃ y : NormalizedCoveredFace k f, commonFaceMap k f y = z := by
  have hr : coefficientProjection (commonProjection k z) ∈ Set.range (OriginalExceptionalCommonRootOpen.coverMap k) := by
    refine ⟨(pullback.snd coefficientProjection (OriginalExceptionalCommonRootOpen.coverMap k)) z, ?_⟩
    exact (congrArg (fun f => f z) (pullback.condition (f := coefficientProjection)
      (g := OriginalExceptionalCommonRootOpen.coverMap k))).symm
  obtain ⟨f,y,hy⟩ := whole_cover k (commonProjection k z) hr
  refine ⟨f,y,(commonProjection k).isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun m => m y) (commonFaceMap_original k f)).trans hy

end OriginalExceptionalCoveredWholeFaceCover
end
end E11Paper1

module

public import E11Paper1.OriginalExceptionalActualCartierUnit

@[expose] public section

/-! Changing an ACTUAL normalized exceptional face to the common root cover
is an isomorphism: the original Cartier coordinate is already a unit there. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalActualCommonBase
open OriginalExceptionalFaceLattice OriginalExceptionalActualFace OriginalExceptionalActualDescent
  OriginalExceptionalActualCartierUnit

abbrev C0 := OriginalExceptionalFinal.Coefficients
abbrev U0 := QuadraticUnitCover OriginalExceptionalFinal.unit
abbrev EquationCover := QuadraticEquationAlgebra
  (algebraMap C0 U0 (OriginalExceptionalFinal.coefficientHom (e11BaseQuarticMonomial ℂ)))

def equationCoverCoefficients : Spec (CommRingCat.of EquationCover) ⟶ Spec (CommRingCat.of U0) :=
  Spec.map (CommRingCat.ofHom (algebraMap U0 EquationCover))

@[reassoc]
theorem coverProjection_eq (k f : Fin 4) : coverProjection k f =
    pullback.snd (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap ≫ equationCoverCoefficients := by
  let faceProjection := pullback.snd
    (e11ExceptionalChartEquationMap ℂ (exceptionalIndex k f)) OriginalExceptionalActualFace.coverMap
  let coefficients := equationCoverCoefficients
  change ((chartFaceIso k f).hom ≫ faceToChart k f) ≫ faceProjection ≫ coefficients = _
  exact (Category.assoc ((chartFaceIso k f).hom ≫ faceToChart k f) faceProjection coefficients).symm.trans
    (congrArg (fun t => t ≫ coefficients)
      ((Category.assoc (chartFaceIso k f).hom (faceToChart k f) faceProjection).trans
        (chartFaceIso_cover k f)))

@[reassoc]
theorem equation_coefficient_triangle : OriginalExceptionalActualFace.coverMap ≫
    Spec.map (CommRingCat.ofHom originalEquationCoefficient) =
      equationCoverCoefficients ≫ quadraticUnitCoverMap OriginalExceptionalFinal.unit ≫
        localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0) := by
  simp only [OriginalExceptionalActualFace.coverMap, e11UnitUntwistedCoverMap,
    equationCoverCoefficients, quadraticUnitCoverMap, localizationAwaySpecι,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  change quadraticEquationBaseChangeHom
    ((algebraMap C0 U0).comp OriginalExceptionalFinal.coefficientHom) (e11BaseQuarticMonomial ℂ)
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (e11BaseQuarticMonomial ℂ))
        (originalE11ConeAlgebraEquiv a)) = _
  rw [quadraticEquationBaseChangeHom_of]
  change algebraMap U0 EquationCover (algebraMap C0 U0
    (OriginalExceptionalFinal.coefficientHom (originalE11ConeAlgebraEquiv a))) = _
  change algebraMap U0 EquationCover (algebraMap C0 U0 (algebraMap _ C0
    (originalE11ConeAlgebraEquiv.symm (originalE11ConeAlgebraEquiv a)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

@[reassoc]
theorem actual_coefficient_square (k f : Fin 4) : coverProjection k f ≫
    quadraticUnitCoverMap OriginalExceptionalFinal.unit ≫
      localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0) =
    pullback.fst (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap ≫
      Spec.map (CommRingCat.ofHom (toricCoefficient k f)) := by
  rw [coverProjection_eq]
  simp only [Category.assoc]
  rw [← equation_coefficient_triangle]
  rw [← Category.assoc, ← pullback.condition]
  rw [Category.assoc, actual_coefficient_triangle]

/-- Every point, including every point over s=0, already belongs to the
actual common root-cover open. -/
theorem cover_range (k f : Fin 4) : Set.range (coverProjection k f) ⊆
    Set.range (OriginalExceptionalCommonRootOpen.coverMap k) := by
  rintro _ ⟨z,rfl⟩
  rw [OriginalExceptionalCommonRootOpen.whole_cover_range]
  change OriginalExceptionalCommonPrincipalOpen.gamma k ∉
    (localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0)
      (quadraticUnitCoverMap OriginalExceptionalFinal.unit (coverProjection k f z))).asIdeal
  have h := congrArg (fun m => m z) (actual_coefficient_square k f)
  change localizationAwaySpecι (OriginalPencilConeAlgebra 0) (originalPencilSparseSection 0)
      (quadraticUnitCoverMap OriginalExceptionalFinal.unit (coverProjection k f z)) =
    Spec.map (CommRingCat.ofHom (toricCoefficient k f))
      ((pullback.fst (normalizedToEquation k f) OriginalExceptionalActualFace.coverMap) z) at h
  rw [h]
  exact all_points_gamma k f _

def commonCoverProjection (k f : Fin 4) : NormalizedCoveredFace k f ⟶
    Spec (CommRingCat.of (QuadraticUnitCover (OriginalExceptionalCommonRoot.leftUnit k))) :=
  IsOpenImmersion.lift (OriginalExceptionalCommonRootOpen.coverMap k) (coverProjection k f) (cover_range k f)

@[reassoc]
theorem commonCoverProjection_fac (k f : Fin 4) : commonCoverProjection k f ≫
    OriginalExceptionalCommonRootOpen.coverMap k = coverProjection k f :=
  IsOpenImmersion.lift_fac _ _ _

theorem commonBase_isPullback (k f : Fin 4) : IsPullback (commonCoverProjection k f)
    (𝟙 (NormalizedCoveredFace k f)) (OriginalExceptionalCommonRootOpen.coverMap k) (coverProjection k f) :=
  IsOpenImmersion.isPullback_lift_id (coverProjection k f) (OriginalExceptionalCommonRootOpen.coverMap k) (cover_range k f)

abbrev CommonCoveredFace (k f : Fin 4) :=
  pullback (OriginalExceptionalCommonRootOpen.coverMap k) (coverProjection k f)

def actualCommonBaseIso (k f : Fin 4) : NormalizedCoveredFace k f ≅ CommonCoveredFace k f :=
  (commonBase_isPullback k f).isoPullback

@[reassoc]
theorem actualCommonBaseIso_original (k f : Fin 4) : (actualCommonBaseIso k f).hom ≫
    pullback.snd (OriginalExceptionalCommonRootOpen.coverMap k) (coverProjection k f) = 𝟙 _ :=
  (commonBase_isPullback k f).isoPullback_hom_snd

def commonParameter (k f : Fin 4) :=
  pullback.snd (OriginalExceptionalCommonRootOpen.coverMap k) (coverProjection k f) ≫
    OriginalExceptionalActualParameter.normalizedParameter k f

@[reassoc]
theorem original_s (k f : Fin 4) : (actualCommonBaseIso k f).hom ≫ commonParameter k f =
    OriginalExceptionalActualParameter.normalizedParameter k f := by
  rw [commonParameter, ← Category.assoc, actualCommonBaseIso_original, Category.id_comp]

def zeroMap (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.normalizedParameter k f) (polynomialZeroLocusι ℂ) ⟶
    pullback (commonParameter k f) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ (actualCommonBaseIso k f).hom (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (original_s k f).symm) (by simp)

instance (k f : Fin 4) : IsIso (zeroMap k f) := by unfold zeroMap; infer_instance

def literalZeroIso (k f : Fin 4) :
    pullback (OriginalExceptionalActualParameter.normalizedParameter k f) (polynomialZeroLocusι ℂ) ≅
    pullback (commonParameter k f) (polynomialZeroLocusι ℂ) := asIso (zeroMap k f)

end OriginalExceptionalActualCommonBase
end
end E11Paper1

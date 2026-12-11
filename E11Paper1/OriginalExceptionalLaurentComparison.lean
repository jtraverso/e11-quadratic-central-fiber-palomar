module

public import E11Paper1.OriginalExceptionalFractionModel
public import E11Paper1.OriginalSmoothLaurentBase

@[expose] public section

namespace E11Paper1
open CategoryTheory AlgebraicGeometry Polynomial
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 130000
set_option synthInstance.maxHeartbeats 90000

namespace OriginalExceptionalLaurentComparison
open OriginalExceptionalCartier (neighbor)
open OriginalExceptionalCommonRoot (Face Coefficients rightB)
open OriginalCrossedOriginalOpenDescent (baseMap baseHom)
open OriginalCrossedWholeGlue (smoothUnion wholeIso)
open OriginalExceptionalDescendedWholeFaceCover (commonOpen)
open OriginalSectorGraphEmbeddings (Common embedding embedding_mk quotientLocal)
open OriginalFinalLaurentSections (torus)
open OriginalSmoothCommonFourCover (modelBase rawCoefficient)
open UniversalSectorFan (character charMonomial embed_character)

abbrev P := MvPolynomial (Fin 4) ℂ
abbrev i (k : Fin 4) := originalExceptionalNeighbor k

def torusCoeff (j : Fin 10) : P →+* Common :=
  (embedding j 0).comp ((OriginalSectorGlued.rawChartHom j 0).comp (rawCoefficient j))

private theorem torus_base (j : Fin 10) :
    torus j ≫ modelBase j = Spec.map (CommRingCat.ofHom (torusCoeff j)) := by
  rw [torus, Category.assoc, OriginalSmoothCommonFourCover.chart_base,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

private theorem character_unit (j : Fin 10) (v : Fin 6) :
    IsUnit (quotientLocal j (AddMonoidAlgebra.single (character v) 1)) := by
  apply IsUnit.map (quotientLocal j)
  let m := character v
  refine ⟨⟨AddMonoidAlgebra.single m 1, AddMonoidAlgebra.single (-m) 1, ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
    rfl
  · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    rfl

private theorem torus_X_unit (j : Fin 10) (l : Fin 4) :
    IsUnit (torusCoeff j (MvPolynomial.X l)) := by
  have h : OriginalSectorGlued.rawChartHom j 0 (rawCoefficient j (MvPolynomial.X l)) =
      OriginalSectorGlued.originalX j 0 l :=
    (opIncPencilHom_coefficient j _ _ _ (MvPolynomial.X l)).trans (MvPolynomial.eval₂_X _ _ _)
  change IsUnit (embedding j 0 (OriginalSectorGlued.rawChartHom j 0 (rawCoefficient j (MvPolynomial.X l))))
  rw [h, OriginalSectorGlued.originalX, embedding_mk, ← OriginalSectorGlued.ambient_coordinates]
  have hc : UniversalSectorFan.embed (UniversalSectorFan.rays 0)
      (UniversalSectorFan.ambientAlg 0 (OriginalSectorGlued.ambientCoordinates l)) =
      UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates l) :=
    RingHom.congr_fun (UniversalSectorFan.ambientHom_common 0) (OriginalSectorGlued.ambientCoordinates l)
  rw [hc]
  fin_cases l
  · simpa [OriginalSectorGlued.ambientCoordinates, UniversalSectorFan.commonAlg] using character_unit j 0
  · simpa [OriginalSectorGlued.ambientCoordinates, UniversalSectorFan.commonAlg] using character_unit j 1
  · simpa [OriginalSectorGlued.ambientCoordinates, UniversalSectorFan.commonAlg] using character_unit j 2
  · change IsUnit (quotientLocal j (UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates 3)))
    have hneg : UniversalSectorFan.commonAlg (OriginalSectorGlued.ambientCoordinates 3) =
        -AddMonoidAlgebra.single (character 3) (1 : ℂ) := by
      simp [OriginalSectorGlued.ambientCoordinates, UniversalSectorFan.commonAlg]
    rw [hneg, map_neg]
    exact (character_unit j 3).neg

private theorem torus_sparse_unit (j : Fin 10) :
    IsUnit (torusCoeff j (originalPencilSmoothSparsePolynomial j)) := by
  have h : OriginalSectorGlued.rawChartHom j 0
      (rawCoefficient j (originalPencilSmoothSparsePolynomial j)) =
      Ideal.Quotient.mk _ (charMonomial 0 5) :=
    (opIncPencilHom_coefficient j _ _ _ (originalPencilSmoothSparsePolynomial j)).trans
      (OriginalSectorGlued.graph_zero j 0).symm
  change IsUnit (embedding j 0 (OriginalSectorGlued.rawChartHom j 0
    (rawCoefficient j (originalPencilSmoothSparsePolynomial j))))
  rw [h, embedding_mk, embed_character]
  exact character_unit j 5

def coneHom (k : Fin 4) : OriginalPencilConeAlgebra (neighbor k) →+* Common :=
  (torusCoeff (i k)).comp (originalPencilSmoothCoefficientEquiv (i k)).toRingHom

abbrev rays (k : Fin 4) := originalPencilCommonRays 0 (neighbor k)
abbrev d (k : Fin 4) :=
  originalPencilRayFaceCoefficientDenominator (neighbor k) (rays k) Finset.inter_subset_right

theorem faceDenominator_unit (k : Fin 4) : IsUnit (coneHom k (d k)) := by
  let indices := (originalPencilRayFacePositions (neighbor k) (rays k))ᶜ
  let generator (l : Fin 4) : OriginalPencilConeAlgebra (neighbor k) :=
    AddMonoidAlgebra.single (originalPencilDualGenerator (neighbor k) l) 1
  have h : d k = ∏ l ∈ indices, generator l :=
    originalPencilRayFaceCoefficientDenominator_eq_prod (neighbor k) (rays k) Finset.inter_subset_right
  refine (congrArg IsUnit ((congrArg (coneHom k) h).trans (map_prod (coneHom k) generator indices))).mpr ?_
  apply IsUnit.prod_iff.mpr
  intro l _
  change IsUnit (torusCoeff (i k) (originalPencilSmoothCoefficientEquiv (i k)
    (AddMonoidAlgebra.single (originalPencilDualGenerator (i k).succ l) 1)))
  rw [originalPencilSmoothCoefficientEquiv_single, MvPolynomial.monic_monomial_eq, Finsupp.prod, map_prod]
  exact IsUnit.prod_iff.mpr fun t _ => by rw [map_pow]; exact (torus_X_unit (i k) t).pow _

def faceEquiv (k : Fin 4) : Localization.Away (d k) ≃+* Face k :=
  originalPencilRayFaceCoefficientEquiv (neighbor k) (rays k) Finset.inter_subset_right

def faceHom (k : Fin 4) : Face k →+* Common :=
  (IsLocalization.Away.lift (d k) (faceDenominator_unit k)).comp (faceEquiv k).symm.toRingHom

private theorem faceHom_on_cone (k : Fin 4) (a : OriginalPencilConeAlgebra (neighbor k)) :
    faceHom k (originalPencilCommonFaceRight 0 (neighbor k) a) = coneHom k a := by
  have h := congrArg (fun f : OriginalPencilConeAlgebra (neighbor k) →+* Face k => f a)
    (originalPencilRayFaceCoefficientEquiv_comp (neighbor k) (rays k) Finset.inter_subset_right)
  change faceEquiv k (algebraMap (OriginalPencilConeAlgebra (neighbor k)) (Localization.Away (d k)) a) =
    originalPencilCommonFaceRight 0 (neighbor k) a at h
  rw [← h]
  change IsLocalization.Away.lift (d k) (faceDenominator_unit k)
    ((faceEquiv k).symm (faceEquiv k _)) = _
  rw [RingEquiv.symm_apply_apply, IsLocalization.Away.lift_eq]

theorem face_sparse_unit (k : Fin 4) : IsUnit (faceHom k (rightB k)) := by
  rw [rightB, faceHom_on_cone]
  change IsUnit (torusCoeff (i k) (originalPencilSmoothCoefficientEquiv (i k)
    (originalPencilSparseSection (i k).succ)))
  rw [originalPencilSmoothCoefficientEquiv_sparse]
  exact torus_sparse_unit (i k)

/-- The common exceptional overlap coefficients map into the neighboring
Laurent chart by inverting the actual face denominator and sparse coefficient. -/
def overlapCoefficients (k : Fin 4) : Coefficients k →+* Common :=
  IsLocalization.Away.lift (rightB k) (face_sparse_unit k)

theorem overlapCoefficients_base (k : Fin 4) :
    (overlapCoefficients k).comp (baseHom k) = torusCoeff (i k) := by
  apply RingHom.ext
  intro a
  change overlapCoefficients k (algebraMap (Face k) (Coefficients k)
    (originalPencilCommonFaceRight 0 (neighbor k)
      ((originalPencilSmoothCoefficientEquiv (i k)).symm a))) = _
  rw [overlapCoefficients, IsLocalization.Away.lift_eq]
  let z : OriginalPencilConeAlgebra (neighbor k) := (originalPencilSmoothCoefficientEquiv (i k)).symm a
  exact (faceHom_on_cone k z).trans
    (congrArg (torusCoeff (i k)) ((originalPencilSmoothCoefficientEquiv (i k)).apply_symm_apply a))

theorem torus_range (k : Fin 4) :
    Set.range (torus (i k)) ⊆ (smoothUnion k : Set (OriginalSectorGlued.Model (i k))) := by
  rw [OriginalCrossedWholeCoverage.smoothUnion_range]
  rintro _ ⟨x, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom (overlapCoefficients k)) x, ?_⟩
  have h : Spec.map (CommRingCat.ofHom (overlapCoefficients k)) ≫ baseMap k =
      torus (i k) ≫ modelBase (i k) := by
    rw [baseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, overlapCoefficients_base, torus_base]
  exact congrArg (fun f => f x) h

/-- The neighboring Laurent chart enters the actual exceptional overlap
through the already verified whole-open comparison. -/
def torusToExceptional (k : Fin 4) : Spec (CommRingCat.of Common) ⟶ (commonOpen k).toScheme :=
  opensLift (smoothUnion k) (torus (i k)) (torus_range k) ≫ (wholeIso k).inv

@[reassoc] theorem torusToExceptional_over_smooth (k : Fin 4) :
    torusToExceptional k ≫ (wholeIso k).hom ≫ (smoothUnion k).ι = torus (i k) := by
  rw [torusToExceptional, Category.assoc, Iso.inv_hom_id_assoc, opensLift_ι]

/-- The comparison commutes with the morphism to the original global pencil. -/
theorem torusToExceptional_over_pencil (k : Fin 4) :
    torusToExceptional k ≫ (commonOpen k).ι ≫ OriginalExceptionalFinal.toGlobalQuadratic =
      Spec.map (CommRingCat.ofHom (OriginalSmoothLaurentReverse.toQuotient (i k))) ≫
        OriginalFinalNormalizationCharts.chart (some (i k)) := by
  rw [← OriginalCrossedWholeTriangles.wholeIso_quadratic k, torusToExceptional_over_smooth_assoc]
  exact OriginalSmoothLaurentBase.torus_over_original (i k)

open OriginalFinalNormalizationCharts (Source targetSections targetOpen)
open OriginalExceptionalFractionModel (sectionRestriction toCommonTarget)
open OriginalFinalGlobalGlue (toGlobalQuadratic)

/-- Restrict exceptional sections to a neighbor's common Laurent chart. -/
def sectionsToLaurent (k : Fin 4) : Source none ⟶ CommRingCat.of Common :=
  sectionRestriction k ≫ (torusToExceptional k).appTop ≫ (Scheme.ΓSpecIso _).hom

theorem sectionsToLaurent_over_target (k : Fin 4) :
    (targetSections none).hom ≫ toGlobalQuadratic.app (targetOpen none) ≫ sectionsToLaurent k =
      CommRingCat.ofHom (OriginalExceptionalFractionOpen.toCommon k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))).inv ≫
        (toCommonTarget k).appTop ≫ (torusToExceptional k).appTop ≫ (Scheme.ΓSpecIso _).hom := by
  let a := (targetSections none).hom
  let b := toGlobalQuadratic.app (targetOpen none)
  let c := sectionRestriction k
  let rest := (torusToExceptional k).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Common)).hom
  let m : OriginalFinalNormalizationCharts.ChartRing none ⟶
      CommRingCat.of (OriginalExceptionalFractionOpen.Common k) :=
    CommRingCat.ofHom (OriginalExceptionalFractionOpen.toCommon k)
  let n := (Scheme.ΓSpecIso (CommRingCat.of (OriginalExceptionalFractionOpen.Common k))).inv
  let p := (toCommonTarget k).appTop
  calc
    _ = (a ≫ b ≫ c) ≫ rest :=
      (congrArg (fun f => a ≫ f) (Category.assoc b c rest).symm).trans
        (Category.assoc a (b ≫ c) rest).symm
    _ = (m ≫ n ≫ p) ≫ rest :=
      congrArg (fun f : OriginalFinalNormalizationCharts.ChartRing none ⟶ Γ((commonOpen k).toScheme, ⊤) =>
        f ≫ rest) (OriginalExceptionalFractionModel.sectionRestriction_over_target k)
    _ = _ := (Category.assoc m (n ≫ p) rest).trans
      (congrArg (fun f => m ≫ f) (Category.assoc n p rest))

end OriginalExceptionalLaurentComparison
end
end E11Paper1

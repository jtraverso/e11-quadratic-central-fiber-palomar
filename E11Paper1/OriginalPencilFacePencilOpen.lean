module

public import E11Paper1.PolynomialQuotientFaceLocalization
public import E11Paper1.OriginalPencilFaceTransitions

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/-! Actual principal opens of the ORIGINAL pencil quotients.
For every pair of original cones one overlap has genuine open immersions
into BOTH original pencil charts, preserving the original complex base.
No triple-overlap cocycle or effective global gluing is assumed. -/

def originalPencilRayFaceCoefficientDenominator (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    OriginalPencilConeAlgebra i :=
  addSemigroupDenominator ℂ (originalPencilRayFaceLocalizationData i rays hr)

def originalPencilRayFaceCoefficientEquiv (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    Localization.Away (originalPencilRayFaceCoefficientDenominator i rays hr) ≃+*
      AddMonoidAlgebra ℂ (originalPencilRayDualMonoid rays) :=
  addSemigroupFaceLocalizationEquiv ℂ (originalPencilRayFaceLocalizationData i rays hr)

theorem originalPencilRayFaceCoefficientEquiv_comp (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    (originalPencilRayFaceCoefficientEquiv i rays hr).toRingHom.comp
      (algebraMap (OriginalPencilConeAlgebra i)
        (Localization.Away (originalPencilRayFaceCoefficientDenominator i rays hr))) =
      originalPencilRayFaceRestriction i rays hr :=
  addSemigroupFaceLocalizationEquiv_comp ℂ (originalPencilRayFaceLocalizationData i rays hr)

def originalPencilRayFacePencilElement (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    OriginalPencilChartAlgebra i :=
  Ideal.Quotient.mk _ (C (originalPencilRayFaceCoefficientDenominator i rays hr))

abbrev OriginalPencilRayFacePencilOpenAlgebra (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :=
  Localization.Away (originalPencilRayFacePencilElement i rays hr)

abbrev OriginalPencilRayFacePencilAlgebra (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :=
  PolynomialFaceQuotient (originalPencilRayFaceRestriction i rays hr)
    (rawAffinePencilPolynomial (originalPencilCentralSection i) (originalPencilSparseSection i))

def originalPencilRayFacePencilEquiv (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    OriginalPencilRayFacePencilOpenAlgebra i rays hr ≃+*
      OriginalPencilRayFacePencilAlgebra i rays hr :=
  polynomialQuotientFaceEquiv (originalPencilRayFaceRestriction i rays hr)
    (originalPencilRayFaceCoefficientDenominator i rays hr)
    (originalPencilRayFaceCoefficientEquiv i rays hr)
    (originalPencilRayFaceCoefficientEquiv_comp i rays hr) _

theorem originalPencilRayFacePencilEquiv_mk (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i))
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilRayFacePencilEquiv i rays hr
      (algebraMap (OriginalPencilChartAlgebra i) (OriginalPencilRayFacePencilOpenAlgebra i rays hr)
        (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk _ (f.map (originalPencilRayFaceRestriction i rays hr)) :=
  polynomialQuotientFaceEquiv_mk _ _ _ _ _ f

def originalPencilRayFacePencilHom (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    OriginalPencilChartAlgebra i →+* OriginalPencilRayFacePencilAlgebra i rays hr :=
  polynomialQuotientToFaceHom (originalPencilRayFaceRestriction i rays hr)
    (originalPencilRayFaceCoefficientDenominator i rays hr)
    (originalPencilRayFaceCoefficientEquiv i rays hr)
    (originalPencilRayFaceCoefficientEquiv_comp i rays hr) _

theorem originalPencilRayFacePencilHom_mk (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i))
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilRayFacePencilHom i rays hr (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilRayFaceRestriction i rays hr)) :=
  originalPencilRayFacePencilEquiv_mk i rays hr f

theorem originalPencilRayFacePencilHom_isOpenImmersion (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (originalPencilRayFacePencilHom i rays hr))) :=
  polynomialQuotientToFaceHom_isOpenImmersion _ _ _ _ _

abbrev OriginalPencilOverlapAlgebra (i j : Fin 11) :=
  Polynomial (OriginalPencilCommonFaceAlgebra i j) ⧸
    Ideal.span {originalPencilCommonFaceLeftPolynomial i j}

def originalPencilOverlapLeftEquiv (i j : Fin 11) :
    OriginalPencilRayFacePencilOpenAlgebra i (originalPencilCommonRays i j)
      Finset.inter_subset_left ≃+* OriginalPencilOverlapAlgebra i j :=
  originalPencilRayFacePencilEquiv i _ _

def originalPencilOverlapRightEquiv (i j : Fin 11) :
    OriginalPencilRayFacePencilOpenAlgebra j (originalPencilCommonRays i j)
      Finset.inter_subset_right ≃+* OriginalPencilOverlapAlgebra i j :=
  (originalPencilRayFacePencilEquiv j _ _).trans
    (originalPencilCommonFacePencilEquiv i j).symm.toRingEquiv

theorem originalPencilCommonFacePencilEquiv_symm_mk (i j : Fin 11)
    (f : Polynomial (OriginalPencilCommonFaceAlgebra i j)) :
    (originalPencilCommonFacePencilEquiv i j).symm (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ f := by
  apply (originalPencilCommonFacePencilEquiv i j).injective
  rw [AlgEquiv.apply_symm_apply, originalPencilCommonFacePencilEquiv_mk]

def originalPencilOverlapLeftHom (i j : Fin 11) :
    OriginalPencilChartAlgebra i →+* OriginalPencilOverlapAlgebra i j :=
  originalPencilRayFacePencilHom i _ _

def originalPencilOverlapRightHom (i j : Fin 11) :
    OriginalPencilChartAlgebra j →+* OriginalPencilOverlapAlgebra i j :=
  (originalPencilCommonFacePencilEquiv i j).symm.toRingEquiv.toRingHom.comp
    (originalPencilRayFacePencilHom j _ _)

theorem originalPencilOverlapLeftHom_mk (i j : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra i)) :
    originalPencilOverlapLeftHom i j (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilCommonFaceLeft i j)) :=
  originalPencilRayFacePencilHom_mk i _ _ f

theorem originalPencilOverlapRightHom_mk (i j : Fin 11)
    (f : Polynomial (OriginalPencilConeAlgebra j)) :
    originalPencilOverlapRightHom i j (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (f.map (originalPencilCommonFaceRight i j)) := by
  change (originalPencilCommonFacePencilEquiv i j).symm
    (originalPencilRayFacePencilHom j _ _ (Ideal.Quotient.mk _ f)) = _
  exact (congrArg (originalPencilCommonFacePencilEquiv i j).symm
    (originalPencilRayFacePencilHom_mk j _ _ f)).trans
      (originalPencilCommonFacePencilEquiv_symm_mk i j _)

theorem originalPencilOverlapLeftHom_isOpenImmersion (i j : Fin 11) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i) (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapLeftHom i j))) :=
  originalPencilRayFacePencilHom_isOpenImmersion i _ _

set_option maxHeartbeats 800000 in
theorem originalPencilOverlapRightHom_isOpenImmersion (i j : Fin 11) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra j) (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapRightHom i j))) := by
  let e : OriginalPencilRayFacePencilAlgebra j (originalPencilCommonRays i j)
      Finset.inter_subset_right ≃+* OriginalPencilOverlapAlgebra i j :=
    (originalPencilCommonFacePencilEquiv i j).symm.toRingEquiv
  let f := originalPencilRayFacePencilHom j (originalPencilCommonRays i j)
    Finset.inter_subset_right
  let E := RingEquiv.toCommRingCatIso
    (R := OriginalPencilRayFacePencilAlgebra j (originalPencilCommonRays i j)
      Finset.inter_subset_right) (S := OriginalPencilOverlapAlgebra i j) e
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (R := OriginalPencilChartAlgebra j) f ≫ E.hom))
  rw [Spec.map_comp]
  letI : IsIso E.hom := E.isIso_hom
  haveI := originalPencilRayFacePencilHom_isOpenImmersion j
    (originalPencilCommonRays i j) Finset.inter_subset_right
  infer_instance

def originalPencilOverlapLocalizationTransition (i j : Fin 11) :
    OriginalPencilRayFacePencilOpenAlgebra i (originalPencilCommonRays i j)
      Finset.inter_subset_left ≃+*
    OriginalPencilRayFacePencilOpenAlgebra j (originalPencilCommonRays i j)
      Finset.inter_subset_right :=
  (originalPencilOverlapLeftEquiv i j).trans (originalPencilOverlapRightEquiv i j).symm

theorem originalPencilOverlapLocalizationTransition_over_overlap (i j : Fin 11)
    (z : OriginalPencilRayFacePencilOpenAlgebra i (originalPencilCommonRays i j)
      Finset.inter_subset_left) :
    originalPencilOverlapRightEquiv i j (originalPencilOverlapLocalizationTransition i j z) =
      originalPencilOverlapLeftEquiv i j z :=
  (originalPencilOverlapRightEquiv i j).apply_symm_apply _

theorem originalPencilOverlap_parameter (i j : Fin 11) :
    originalPencilOverlapLeftHom i j (originalPencilChartParameter i) =
      originalPencilOverlapRightHom i j (originalPencilChartParameter j) := by
  rw [originalPencilChartParameter, originalPencilChartParameter,
    originalPencilOverlapLeftHom_mk, originalPencilOverlapRightHom_mk,
    Polynomial.map_X, Polynomial.map_X]

theorem originalPencilRayFaceRestriction_coeff (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i))
    (c : ℂ) :
    originalPencilRayFaceRestriction i rays hr (algebraMap ℂ (OriginalPencilConeAlgebra i) c) =
      algebraMap ℂ (AddMonoidAlgebra ℂ (originalPencilRayDualMonoid rays)) c := by
  change AddMonoidAlgebra.mapDomain
    (addSemigroupInclusion (originalPencilRayFaceLocalizationData i rays hr))
    (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

def originalPencilChartToParameterHom (i : Fin 11) :
    Polynomial ℂ →+* OriginalPencilChartAlgebra i :=
  (Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (algebraMap ℂ (OriginalPencilConeAlgebra i)))

theorem originalPencilOverlap_over_complex_parameter (i j : Fin 11) :
    (originalPencilOverlapLeftHom i j).comp (originalPencilChartToParameterHom i) =
      (originalPencilOverlapRightHom i j).comp (originalPencilChartToParameterHom j) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [originalPencilOverlapLeftHom_mk, originalPencilOverlapRightHom_mk,
      Polynomial.map_C, Polynomial.map_C]
    change Ideal.Quotient.mk _ (C (originalPencilRayFaceRestriction i
      (originalPencilCommonRays i j) Finset.inter_subset_left (algebraMap ℂ _ c))) =
      Ideal.Quotient.mk _ (C (originalPencilRayFaceRestriction j
        (originalPencilCommonRays i j) Finset.inter_subset_right (algebraMap ℂ _ c)))
    erw [originalPencilRayFaceRestriction_coeff, originalPencilRayFaceRestriction_coeff]
  · simp only [RingHom.comp_apply, originalPencilChartToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [originalPencilOverlapLeftHom_mk, originalPencilOverlapRightHom_mk,
      Polynomial.map_X, Polynomial.map_X]

def originalPencilChartToParameterSpec (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilChartAlgebra i)) ⟶
      Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (originalPencilChartToParameterHom i))

theorem originalPencilOverlap_over_complex_parameter_spec (i j : Fin 11) :
    Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i) (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapLeftHom i j)) ≫
        originalPencilChartToParameterSpec i =
      Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra j) (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapRightHom i j)) ≫
        originalPencilChartToParameterSpec j := by
  unfold originalPencilChartToParameterSpec
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalPencilOverlap_over_complex_parameter i j

end
end E11Paper1

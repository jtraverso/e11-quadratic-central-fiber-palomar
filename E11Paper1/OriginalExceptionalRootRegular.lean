module

public import E11Paper1.OriginalExceptionalFractionModel
public import E11Paper1.E11AffineCoordinateRegularity
public import E11Paper1.E11CoordinateStratumCentralFiber

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 50000

namespace OriginalExceptionalRootRegular
open OriginalExceptionalFinal (unit coefficientHom)
open OriginalExceptionalFractionOpen (Target denominator)
open OriginalExceptionalCommonPrincipalOpen (gamma gammaBase)
open OriginalExceptionalActualParameter (scaledGroundHom chartParameter_scaled)

private abbrev Covered (i : Fin 16) := e11UnitTwistedExceptionalChart unit ℂ coefficientHom i

private theorem section_comp {A B : Type} [CommRing A] [CommRing B] {Y : Scheme}
    (p : Y ⟶ Spec (CommRingCat.of B)) (f : A →+* B) (a : A) :
    affineSchemePullbackSectionHom (p ≫ Spec.map (CommRingCat.ofHom f)) a =
      affineSchemePullbackSectionHom p (f a) := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (p ≫ Spec.map (CommRingCat.ofHom f)).appTop =
      CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ p.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun t : CommRingCat.of A ⟶ Γ(Y, ⊤) => t a) h

private def normalizedHom :=
  quadraticGroundParameterHom
    ((algebraMap OriginalExceptionalFinal.Coefficients (QuadraticUnitCover unit)).comp
      (coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))))
    (algebraMap OriginalExceptionalFinal.Coefficients (QuadraticUnitCover unit)
      (coefficientHom (e11BaseQuarticMonomial ℂ)))

private abbrev normalizedQ := algebraMap OriginalExceptionalFinal.Coefficients (QuadraticUnitCover unit)
  (coefficientHom (e11BaseQuarticMonomial ℂ))

private abbrev coverProjection (i : Fin 16) :
    Covered i ⟶ Spec (CommRingCat.of (QuadraticEquationAlgebra normalizedQ)) :=
  pullback.snd (e11ExceptionalChartEquationMap ℂ i)
    (e11UnitUntwistedCoverMap ℂ coefficientHom unit)

private theorem normalized_root_regular (i : Fin 16) :
    IsRegular (affineSchemePullbackSectionHom (coverProjection i) (AdjoinRoot.root (X^2 - C normalizedQ))) := by
  have h := e11UnitCoveredExceptionalChart_normalizedEquationParameter ℂ unit coefficientHom i
  change coverProjection i ≫ Spec.map (CommRingCat.ofHom normalizedHom) =
    e11UnitCoveredExceptionalChartToricMap ℂ unit coefficientHom i ≫ _ at h
  let j := e11ExceptionalChartIndex i
  let p := e11UnitCoveredExceptionalChartToricMap ℂ unit coefficientHom i
  have he := congrArg (fun f : Covered i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) =>
    affineSchemePullbackSectionHom f X) h
  change affineSchemePullbackSectionHom
    (coverProjection i ≫ Spec.map (CommRingCat.ofHom normalizedHom)) X =
    affineSchemePullbackSectionHom (p ≫ Spec.map (CommRingCat.ofHom (principalParameterHom
      (R := ℂ) (unimodularAffineToricBoundaryElement ℂ (e11AffineChartMatrix j)
        (e11AffineChartMatrix_det_isUnit j))))) X at he
  rw [section_comp, section_comp] at he
  rw [show normalizedHom X = AdjoinRoot.root _ from quadraticGroundParameterHom_X _ _] at he
  change _ = affineSchemePullbackSectionHom p
    ((X : Polynomial ℂ).eval₂ _ (unimodularAffineToricBoundaryElement ℂ
      (e11AffineChartMatrix j) (e11AffineChartMatrix_det_isUnit j))) at he
  rw [eval₂_X, e11AffineChartBoundaryElement_eq_coordinateProduct, map_prod] at he
  rw [he]
  exact OriginalSectorGraphEmbeddings.regular_prod Finset.univ _
    (fun k _ => e11UnitCoveredExceptionalChartCoordinate_regular ℂ unit coefficientHom i k)

/-- On every covered exceptional chart the literal parameter is a unit
times the regular normalized boundary parameter. -/
theorem covered_root_regular (i : Fin 16) :
    IsRegular (affineSchemePullbackSectionHom
      (e11UnitCoveredExceptionalChartParameterMap ℂ unit coefficientHom i) X) := by
  let sections := affineSchemePullbackSectionHom (coverProjection i)
  have h := (congrArg
    (fun f : Covered i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) => affineSchemePullbackSectionHom f X)
    (chartParameter_scaled i)).trans (section_comp (coverProjection i) scaledGroundHom X)
  have hparam := quadraticUnitScaledGroundParameterHom_X
    (coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))) unit
    (coefficientHom (e11BaseQuarticMonomial ℂ))
  have hprod := h.trans ((congrArg sections hparam).trans (map_mul sections _ _))
  have hu := ((quadraticUnitCoverRootUnit unit).isUnit.map
    (algebraMap (QuadraticUnitCover unit) _)).map sections
  exact (congrArg IsRegular hprod).mpr (hu.isRegular.mul (normalized_root_regular i))

private def complementExponent (k : Fin 4) : OriginalPencilConeMonoid 0 :=
  ⟨(originalPencilCartierShift 0 + originalPencilCartierShift 0) -
    originalPencilDualDoubleGenerators 0 k, by
    intro j
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_add, Pi.add_apply,
      originalPencilCartierShift_pairing,
      ← originalCharacterRayPairing_matrix, originalPencilDualDoubleGenerators_pairing]
    split_ifs <;> norm_num⟩

private theorem gamma_dvd_central_sq (k : Fin 4) : gamma k ∣ originalPencilCentralSection 0 ^ 2 := by
  refine ⟨AddMonoidAlgebra.single (complementExponent k) (1 : ℂ), ?_⟩
  rw [pow_two, originalPencilCentralSection, gamma, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  apply Subtype.ext
  change originalPencilCartierShift 0 + originalPencilCartierShift 0 =
    originalPencilDualDoubleGenerators 0 k + ((originalPencilCartierShift 0 +
      originalPencilCartierShift 0) - originalPencilDualDoubleGenerators 0 k)
  abel

/-- Inverting the literal root inverts the exceptional overlap denominator. -/
theorem denominator_dvd_root_four (k : Fin 4) :
    denominator k ∣ (originalPencilQuadraticRoot 0)^4 := by
  let f := algebraMap (OriginalPencilConeAlgebra 0) (OriginalPencilOpenCoefficients 0)
  have h := map_dvd f (gamma_dvd_central_sq k)
  rw [map_pow] at h
  have h' : gammaBase k ∣ (originalPencilOpenParameter 0)^2 := by
    rw [originalPencilOpenParameter, mul_pow, mul_comm]
    exact dvd_mul_of_dvd_left h _
  have h'' := map_dvd (AdjoinRoot.of (X^2 - C (originalPencilOpenParameter 0))) h'
  have hs : AdjoinRoot.of (X^2 - C (originalPencilOpenParameter 0)) (originalPencilOpenParameter 0) =
      (originalPencilQuadraticRoot 0)^2 := (originalPencilQuadraticRoot_sq 0).symm
  rw [map_pow, hs, ← pow_mul] at h''
  exact h''

private theorem descent_injective {Y : Scheme} [IsAffine Y] (e : Y ≅ Y) :
    Function.Injective (quadraticAffineSchemeDescentMap e).appTop := by
  let F := quadraticFixedSubring (quadraticSchemeSectionAction e)
  have h : (quadraticAffineSchemeDescentMap e).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of F)).hom ≫ CommRingCat.ofHom F.subtype := by
    unfold quadraticAffineSchemeDescentMap
    rw [Scheme.Hom.comp_appTop]
    change (Spec.map (CommRingCat.ofHom F.subtype)).appTop ≫ Y.toSpecΓ.appTop = _
    rw [Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
  rw [h]
  exact Subtype.val_injective.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).hom).injective

def chartRoot (i : Fin 16) : Γ(OriginalExceptionalFinal.Chart i, ⊤) :=
  affineSchemePullbackSectionHom
    (e11UnitDescendedExceptionalChartParameterMap ℂ unit coefficientHom i) X

theorem chart_root_regular (i : Fin 16) : IsRegular (chartRoot i) := by
  let d := e11UnitExceptionalChartDescentMap unit ℂ coefficientHom i
  have hd : Function.Injective d.appTop :=
    descent_injective (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom i)
  apply isRegular_of_injective_ringHom d.appTop.hom hd
  have h := e11UnitExceptionalChartDescentMap_over_parameter ℂ unit coefficientHom i
  have he := congrArg (fun p : Covered i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) =>
    affineSchemePullbackSectionHom p X) h
  change affineSchemePullbackSectionHom
    (d ≫ e11UnitDescendedExceptionalChartParameterMap ℂ unit coefficientHom i) X = _ at he
  simp only [affineSchemePullbackSectionHom, Scheme.Hom.comp_appTop] at he
  change d.appTop (chartRoot i) =
    affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartParameterMap ℂ unit coefficientHom i) X at he
  rw [he]
  exact covered_root_regular i

end OriginalExceptionalRootRegular
end
end E11Paper1

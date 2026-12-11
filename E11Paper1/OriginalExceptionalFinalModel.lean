module

public import E11Paper1.OriginalPencilE11Identification
public import E11Paper1.OriginalExceptionalGlobalCoverage
public import E11Paper1.E11DescendedExceptionalCentralFiberCharts
public import E11Paper1.E11DescendedExceptionalSmoothness

@[expose] public section

/-! The existing descended sixteen-chart exceptional model, specialized to
the ORIGINAL coefficient localization. The unit is the forced -B⁻¹; the
parameter downstairs is the actual s, rather than its normalized cover value.
No comparison with other modified sectors or global gluing is assumed. -/

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
namespace OriginalExceptionalFinal

abbrev Coefficients := OriginalPencilOpenCoefficients 0

def coefficientHom : E11EvenBaseAlgebra ℂ →+* Coefficients :=
  (algebraMap (OriginalPencilConeAlgebra 0) Coefficients).comp
    originalE11ConeAlgebraEquiv.symm.toRingHom

abbrev unit : Coefficientsˣ := originalPencilQuadraticUnit 0

theorem unit_forced : unit = -(rawAwayCoefficientUnit (originalPencilSparseSection 0))⁻¹ := rfl

theorem coefficient_central : coefficientHom (e11BaseQuarticMonomial ℂ) =
    originalPencilOpenCentral 0 := by
  change algebraMap (OriginalPencilConeAlgebra 0) Coefficients
    (originalE11ConeAlgebraEquiv.symm (e11BaseQuarticMonomial ℂ)) = _
  rw [← originalE11ConeAlgebraEquiv_central, AlgEquiv.symm_apply_apply]
  rfl

theorem coefficient_ground : coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ)) =
    originalPencilOpenComplexHom 0 := by
  apply RingHom.ext
  intro a
  change algebraMap (OriginalPencilConeAlgebra 0) Coefficients
    (originalE11ConeAlgebraEquiv.symm (algebraMap ℂ (E11EvenBaseAlgebra ℂ) a)) = _
  rw [originalE11ConeAlgebraEquiv.symm.commutes]
  rfl

def q : Coefficients := (unit : Coefficients) * coefficientHom (e11BaseQuarticMonomial ℂ)

theorem q_original : q = originalPencilOpenParameter 0 := by
  rw [q, coefficient_central]
  rfl

instance twoInvertible : Invertible (2 : Coefficients) :=
  (by
    have h : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (algebraMap ℂ Coefficients) : IsUnit (2 : Coefficients)).invertible

instance coefficient_etale : Etale (Spec.map (CommRingCat.ofHom coefficientHom)) := by
  unfold coefficientHom
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  letI : IsIso (Spec.map (CommRingCat.ofHom originalE11ConeAlgebraEquiv.symm.toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso
      originalE11ConeAlgebraEquiv.symm.toRingEquiv.toCommRingCatIso.op).hom)
  infer_instance

/-- Root-preserving target identification; no transport of an AlgEquiv by Eq.rec. -/
def targetEquiv : OriginalPencilQuadraticAlgebra 0 ≃ₐ[Coefficients] QuadraticEquationAlgebra q :=
  quadraticEquationScaleEquiv 1 (originalPencilOpenParameter 0) q (by simpa using q_original)

theorem targetEquiv_root : targetEquiv (originalPencilQuadraticRoot 0) = AdjoinRoot.root _ := by
  simp [targetEquiv, originalPencilQuadraticRoot]

def targetIso : Spec (CommRingCat.of (QuadraticEquationAlgebra q)) ≅
    Spec (CommRingCat.of (OriginalPencilQuadraticAlgebra 0)) :=
  Scheme.Spec.mapIso targetEquiv.toRingEquiv.toCommRingCatIso.op

@[reassoc]
theorem targetIso_parameter : targetIso.hom ≫ Spec.map (CommRingCat.ofHom
    (quadraticRootParameterHom (originalPencilOpenComplexHom 0) (originalPencilOpenParameter 0))) =
      Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
        (coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))) q)) := by
  have h : targetEquiv.toRingHom.comp
      (quadraticRootParameterHom (originalPencilOpenComplexHom 0) (originalPencilOpenParameter 0)) =
        quadraticGroundParameterHom (coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))) q := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, quadraticRootParameterHom, quadraticGroundParameterHom,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change targetEquiv (algebraMap Coefficients (OriginalPencilQuadraticAlgebra 0)
        (originalPencilOpenComplexHom 0 a)) = algebraMap Coefficients (QuadraticEquationAlgebra q)
          ((coefficientHom.comp (algebraMap ℂ (E11EvenBaseAlgebra ℂ))) a)
      rw [targetEquiv.commutes, coefficient_ground]
    · simp only [RingHom.comp_apply, quadraticRootParameterHom_X, quadraticGroundParameterHom_X]
      change targetEquiv (originalPencilQuadraticRoot 0) = AdjoinRoot.root _
      exact targetEquiv_root
  change Spec.map (CommRingCat.ofHom targetEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

abbrev Model : Scheme := e11UnitDescendedExceptionalModel ℂ unit coefficientHom
abbrev parameter := e11UnitDescendedExceptionalParameterMap ℂ unit coefficientHom
abbrev Chart (c : Fin 16) := e11UnitDescendedExceptionalChart unit ℂ coefficientHom c
abbrev chart (c : Fin 16) : Chart c ⟶ Model :=
  (e11UnitDescendedExceptionalSchemeGlueData ℂ unit coefficientHom).ι c

instance (c : Fin 16) : IsOpenImmersion (chart c) :=
  (e11UnitDescendedExceptionalSchemeGlueData ℂ unit coefficientHom).ι_isOpenImmersion c
instance (c : Fin 16) : IsAffine (Chart c) := by
  unfold Chart e11UnitDescendedExceptionalChart
  infer_instance

theorem chart_cover (z : Model) : ∃ c y, chart c y = z :=
  (e11UnitDescendedExceptionalSchemeGlueData ℂ unit coefficientHom).ι_jointly_surjective z

abbrev cover : Model.OpenCover :=
  (e11UnitDescendedExceptionalSchemeGlueData ℂ unit coefficientHom).openCover

def toQuadraticSpec : Model ⟶ Spec (CommRingCat.of (OriginalPencilQuadraticAlgebra 0)) :=
  e11UnitDescendedExceptionalFamilyMap ℂ unit coefficientHom ≫ targetIso.hom

@[reassoc]
theorem toQuadraticSpec_parameter : toQuadraticSpec ≫ Spec.map (CommRingCat.ofHom
    (quadraticRootParameterHom (originalPencilOpenComplexHom 0) (originalPencilOpenParameter 0))) =
      parameter := by
  exact (Category.assoc _ targetIso.hom _).trans
    (congrArg (e11UnitDescendedExceptionalFamilyMap ℂ unit coefficientHom ≫ ·) targetIso_parameter)

def toReducedTarget : Model ⟶ OriginalReducedQuadraticChart none :=
  toQuadraticSpec ≫ originalReducedExceptionalQuadraticIso.hom

def toGlobalQuadratic : Model ⟶ OriginalPencilGlobalQuadraticFamily :=
  toReducedTarget ≫ originalReducedQuadraticChartι none

@[reassoc]
theorem toGlobalQuadratic_parameter : toGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter =
    parameter := by
  rw [toGlobalQuadratic, toReducedTarget, Category.assoc, Category.assoc,
    originalReducedExceptionalQuadraticIso_parameter, toQuadraticSpec_parameter]

def toOriginal : Model ⟶ OriginalPencilGlobalFamily :=
  toGlobalQuadratic ≫ originalPencilGlobalQuadraticProjection

theorem literal_square : toOriginal ≫ originalPencilGlobalFamilyParameter =
    parameter ≫ bZeroIncidenceSquareParameter := by
  rw [toOriginal, Category.assoc, originalPencilGlobalQuadratic_literal_square,
    ← Category.assoc, toGlobalQuadratic_parameter]

@[reassoc]
theorem chart_parameter (c : Fin 16) : chart c ≫ parameter =
    e11UnitDescendedExceptionalChartParameterMap ℂ unit coefficientHom c :=
  e11UnitDescendedExceptionalParameterMap_chart ℂ unit coefficientHom c

abbrev ZeroFiber := e11UnitDescendedExceptionalCentralFiber ℂ unit coefficientHom
abbrev fiberInclusion := e11UnitDescendedExceptionalCentralFiberι ℂ unit coefficientHom

def fiberChart (c : Fin 16) : pullback (chart c) fiberInclusion ⟶ ZeroFiber := pullback.snd _ _

instance (c : Fin 16) : IsOpenImmersion (fiberChart c) := by unfold fiberChart; infer_instance

def fiberChartIso (c : Fin 16) : pullback (chart c) fiberInclusion ≅
    pullback (e11UnitDescendedExceptionalChartParameterMap ℂ unit coefficientHom c)
      (polynomialZeroLocusι ℂ) := e11UnitDescendedExceptionalCentralFiberChartIso ℂ unit coefficientHom c

theorem fiberChart_cover (z : ZeroFiber) : ∃ c y, fiberChart c y = z := by
  obtain ⟨c, x, hx⟩ := chart_cover (fiberInclusion z)
  obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  exact ⟨c, y, hy⟩

/-- Effective descent on the ACTUAL coefficient-root cover, specialized without hypotheses. -/
theorem actual_descent : IsPullback
    (e11UnitExceptionalGlobalDescentMap ℂ unit coefficientHom)
    (e11UnitTwistedExceptionalCoverProjection unit ℂ coefficientHom)
    (e11UnitDescendedExceptionalBaseMap ℂ unit coefficientHom) (quadraticUnitCoverMap unit) :=
  e11UnitExceptionalGlobalDescent_isPullback ℂ unit coefficientHom

def coveredModelIso : e11UnitTwistedExceptionalModel ℂ coefficientHom unit ≅
    e11UnitDescendedExceptionalBaseChange ℂ unit coefficientHom :=
  e11UnitExceptionalGlobalBaseChangeIso ℂ unit coefficientHom

def Identified : Prop := q = originalPencilOpenParameter 0 ∧
    (∀ z : Model, ∃ c y, chart c y = z) ∧
    (∀ c, IsOpenImmersion (chart c)) ∧
    (∀ c, IsAffine (Chart c)) ∧
    toGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter = parameter ∧
    toOriginal ≫ originalPencilGlobalFamilyParameter = parameter ≫ bZeroIncidenceSquareParameter ∧
    (∀ z : ZeroFiber, ∃ c y, fiberChart c y = z) ∧
    IsPullback (e11UnitExceptionalGlobalDescentMap ℂ unit coefficientHom)
      (e11UnitTwistedExceptionalCoverProjection unit ℂ coefficientHom)
      (e11UnitDescendedExceptionalBaseMap ℂ unit coefficientHom) (quadraticUnitCoverMap unit)

theorem complete : Identified :=
  ⟨q_original, chart_cover, fun _ => inferInstance, fun _ => inferInstance,
    toGlobalQuadratic_parameter, literal_square, fiberChart_cover, actual_descent⟩

end OriginalExceptionalFinal
end
end E11Paper1

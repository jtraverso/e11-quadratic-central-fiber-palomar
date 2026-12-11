module

public import E11Paper1.OriginalFinalNormalizationRestrictions
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace OriginalFinalNormalizationCharts
open OriginalFinalGlobalGlue (toGlobalQuadratic)
open OriginalFinalRelativeNormalization (Normalization toQuadratic)

def chartConstants (i : Fin 11) : ℂ →+* OriginalPencilChartAlgebra i :=
  (originalPencilChartToParameterHom i).comp C

private theorem chartParameter (i : Fin 11) :
    originalPencilChartToParameterHom i =
      polynomialParameterValueHom (chartConstants i) (originalPencilChartParameter i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [chartConstants, polynomialParameterValueHom]
  · simp [polynomialParameterValueHom, originalPencilChartToParameterHom, originalPencilChartParameter]

/-- The ring of each actual reduced-cover target chart, with the original t
specialized to the square of the adjoined s. -/
def ChartRing : OriginalReducedCoverIndex → CommRingCat
  | none => .of (OriginalPencilQuadraticAlgebra 0)
  | some j => .of (QuadraticEquationAlgebra (originalPencilChartParameter j.succ))

def rootMap (i : OriginalReducedCoverIndex) : ℂ[X] →+* ChartRing i :=
  match i with
  | none => quadraticRootParameterHom (originalPencilOpenComplexHom 0) (originalPencilOpenParameter 0)
  | some j => quadraticRootParameterHom (chartConstants j.succ) (originalPencilChartParameter j.succ)

theorem smoothPullback (j : Fin 10) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X^2 - C (originalPencilChartParameter j.succ)))))
      (Spec.map (CommRingCat.ofHom (rootMap (some j))))
      (originalPencilChartToParameterSpec j.succ) bZeroIncidenceSquareParameter := by
  rw [originalPencilChartToParameterSpec, chartParameter]
  exact quadraticParameterBaseChange_isPullback (chartConstants j.succ) (originalPencilChartParameter j.succ)

def specIso : (i : OriginalReducedCoverIndex) → Spec (ChartRing i) ≅ OriginalReducedQuadraticChart i
  | none => originalReducedExceptionalQuadraticIso
  | some j => (smoothPullback j).isoPullback ≪≫ (originalReducedQuadraticSmoothIso j).symm

def chart (i : OriginalReducedCoverIndex) :
    Spec (ChartRing i) ⟶ OriginalPencilGlobalQuadraticFamily :=
  (specIso i).hom ≫ originalReducedQuadraticChartι i

instance (i : OriginalReducedCoverIndex) : IsOpenImmersion (chart i) := by
  unfold chart
  infer_instance

theorem chart_parameter (i : OriginalReducedCoverIndex) :
    chart i ≫ originalPencilGlobalQuadraticParameter = Spec.map (CommRingCat.ofHom (rootMap i)) := by
  cases i with
  | none => exact originalReducedExceptionalQuadraticIso_parameter
  | some j =>
    let e := (smoothPullback j).isoPullback.hom
    let v := (originalReducedQuadraticSmoothIso j).inv
    let c := originalReducedQuadraticChartι (some j)
    let parameter := originalPencilGlobalQuadraticParameter
    have h : v ≫ c ≫ parameter =
        pullback.snd (originalPencilChartToParameterSpec j.succ) bZeroIncidenceSquareParameter :=
      (Category.assoc v c parameter).symm.trans
        ((congrArg (fun m => m ≫ parameter) (OriginalFinalSectors.smoothTarget_inv_chart j)).trans
          (originalPencilGlobalQuadraticChartι_parameter j.succ))
    exact (Category.assoc (e ≫ v) c parameter).trans
      ((Category.assoc e v (c ≫ parameter)).trans
        ((congrArg (fun m => e ≫ m) h).trans (smoothPullback j).isoPullback_hom_snd))

theorem chart_cover (x : OriginalPencilGlobalQuadraticFamily) :
    ∃ i y, chart i y = x := by
  obtain ⟨i, y, hy⟩ := originalReducedQuadratic_all_points x
  refine ⟨i, (specIso i).inv y, ?_⟩
  change ((specIso i).inv ≫ (specIso i).hom ≫ originalReducedQuadraticChartι i) y = x
  rw [Iso.inv_hom_id_assoc]
  exact hy

abbrev targetOpen (i : OriginalReducedCoverIndex) := chart i ''ᵁ ⊤

theorem targetOpen_affine (i : OriginalReducedCoverIndex) : IsAffineOpen (targetOpen i) :=
  (isAffineOpen_top _).image_of_isOpenImmersion (chart i)

def targetSections (i : OriginalReducedCoverIndex) :
    ChartRing i ≅ Γ(OriginalPencilGlobalQuadraticFamily, targetOpen i) :=
  (Scheme.ΓSpecIso _).symm ≪≫ ((chart i).appIso ⊤).symm

abbrev Base (i : OriginalReducedCoverIndex) := Γ(OriginalPencilGlobalQuadraticFamily, targetOpen i)

abbrev Source (i : OriginalReducedCoverIndex) :=
  Γ(OriginalFinalGlobalGlue.Model, toGlobalQuadratic ⁻¹ᵁ targetOpen i)

instance (i : OriginalReducedCoverIndex) : Algebra (Base i) (Source i) :=
  (toGlobalQuadratic.app (targetOpen i)).hom.toAlgebra

def relativeSections (i : OriginalReducedCoverIndex) :
    Γ(Normalization, toQuadratic ⁻¹ᵁ targetOpen i) ≅
      CommRingCat.of (integralClosure (Base i) (Source i)) :=
  toGlobalQuadratic.normalizationObjIso (targetOpen_affine i)

theorem relativeSections_over_base (i : OriginalReducedCoverIndex) :
    toQuadratic.app (targetOpen i) ≫ (relativeSections i).hom =
      CommRingCat.ofHom (algebraMap (Base i) (integralClosure (Base i) (Source i))) := by
  rw [relativeSections, toGlobalQuadratic.fromNormalization_app (targetOpen_affine i),
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

def absoluteEquiv (i : OriginalReducedCoverIndex)
    (e : Source i →ₐ[Base i] FractionRing (Base i))
    (inj : Function.Injective e)
    (lift : ∀ x : FractionRing (Base i), IsIntegral (Base i) x → x ∈ Set.range e) :
    integralClosure (Base i) (Source i) ≃ₐ[Base i]
      integralClosure (Base i) (FractionRing (Base i)) := by
  have he : Function.Bijective e.mapIntegralClosure := by
    constructor
    · intro x y h
      exact Subtype.ext (inj (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := lift x hx
      exact ⟨⟨y, (isIntegral_algHom_iff e inj).mp hx⟩, rfl⟩
  exact AlgEquiv.ofBijective e.mapIntegralClosure he

/-- An embedding of the source sections into the original total fraction ring
gives the absolute identification once its image contains the integral elements. -/
def absoluteSections (i : OriginalReducedCoverIndex)
    (e : Source i →ₐ[Base i] FractionRing (Base i))
    (inj : Function.Injective e)
    (lift : ∀ x : FractionRing (Base i), IsIntegral (Base i) x → x ∈ Set.range e) :
    Γ(Normalization, toQuadratic ⁻¹ᵁ targetOpen i) ≅
      CommRingCat.of (integralClosure (Base i) (FractionRing (Base i))) :=
  relativeSections i ≪≫ (absoluteEquiv i e inj lift).toRingEquiv.toCommRingCatIso

theorem absoluteSections_over_base (i : OriginalReducedCoverIndex)
    (e : Source i →ₐ[Base i] FractionRing (Base i))
    (inj : Function.Injective e)
    (lift : ∀ x : FractionRing (Base i), IsIntegral (Base i) x → x ∈ Set.range e) :
    toQuadratic.app (targetOpen i) ≫ (absoluteSections i e inj lift).hom =
      CommRingCat.ofHom (algebraMap (Base i) (integralClosure (Base i) (FractionRing (Base i)))) := by
  rw [absoluteSections, Iso.trans_hom, ← Category.assoc, relativeSections_over_base]
  exact CommRingCat.hom_ext ((absoluteEquiv i e inj lift).toAlgHom.comp_algebraMap)

/-- Integral closedness of the source sections in the common fraction ring
suffices for the absolute comparison. -/
def absoluteSectionsOfIntegrallyClosed (i : OriginalReducedCoverIndex)
    [Algebra (Source i) (FractionRing (Base i))]
    [IsScalarTower (Base i) (Source i) (FractionRing (Base i))]
    (h : IsIntegrallyClosedIn (Source i) (FractionRing (Base i))) :
    Γ(Normalization, toQuadratic ⁻¹ᵁ targetOpen i) ≅
      CommRingCat.of (integralClosure (Base i) (FractionRing (Base i))) :=
  absoluteSections i (IsScalarTower.toAlgHom _ _ _) (isIntegrallyClosedIn_iff.mp h).1
    (fun _ hx => (isIntegrallyClosedIn_iff.mp h).2 hx.tower_top)

end OriginalFinalNormalizationCharts
end
end E11Paper1

module

public import E11Paper1.E11ExceptionalParameterTransition
public import E11Paper1.E11ParameterFiberArrow

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-!
# The glued sixteen-chart exceptional family over its parameter

This restricts the proved overlap and cocycle data to the original E11
cone, and glues the actual parameter maps. The ambient ninety-six-chart
pair is not substituted for the manuscript's global family.
-/

def e11ExceptionalSchemeGlueData (R : Type) [CommRing R] : Scheme.GlueData where
  J := Fin 16
  U i := (e11ToricSchemeGlueData R).U (e11ExceptionalChartIndex i)
  V ij := (e11ToricSchemeGlueData R).V
    (e11ExceptionalChartIndex ij.1, e11ExceptionalChartIndex ij.2)
  f i j := (e11ToricSchemeGlueData R).f
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
  f_mono i j := (e11ToricSchemeGlueData R).f_mono
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
  f_hasPullback i j k := (e11ToricSchemeGlueData R).f_hasPullback
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k)
  f_id i := (e11ToricSchemeGlueData R).f_id (e11ExceptionalChartIndex i)
  t i j := (e11ToricSchemeGlueData R).t
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
  t_id i := (e11ToricSchemeGlueData R).t_id (e11ExceptionalChartIndex i)
  t' i j k := (e11ToricSchemeGlueData R).t'
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
    (e11ExceptionalChartIndex k)
  t_fac i j k := (e11ToricSchemeGlueData R).t_fac
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k)
  cocycle i j k := (e11ToricSchemeGlueData R).cocycle
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex k)
  f_open i j := (e11ToricSchemeGlueData R).f_open
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)

set_option maxHeartbeats 800000 in
theorem e11ExceptionalSchemeGlueData_parametersCompatible
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11ExceptionalSchemeGlueData R).f i j ≫
        e11AffineChartParameterMap R (e11ExceptionalChartIndex i) =
      ((e11ExceptionalSchemeGlueData R).t i j ≫
        (e11ExceptionalSchemeGlueData R).f j i) ≫
        e11AffineChartParameterMap R (e11ExceptionalChartIndex j) := by
  change (e11ToricSchemeGlueData R).f _ _ ≫ _ =
    ((e11ToricSchemeGlueData R).t _ _ ≫ (e11ToricSchemeGlueData R).f _ _) ≫ _
  rw [← e11ToricOverlapIso_hom_faceOpenι R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j),
    ← e11ToricOverlapIso_hom_faceOpenι R (e11ExceptionalChartIndex j)
    (e11ExceptionalChartIndex i)]
  erw [Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((e11ToricSchemeGlueData R).t _ _),
    e11ToricFaceTransition_compatible, Category.assoc]
  exact congrArg (fun f => (e11ToricOverlapIso R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j)).hom ≫ f)
      (e11ExceptionalFaceTransition_overParameter R i j).symm

def e11ExceptionalFamilyParameterMap (R : Type) [CommRing R] :
    (e11ExceptionalSchemeGlueData R).glued ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R)
    (fun i => e11AffineChartParameterMap R (e11ExceptionalChartIndex i))
    (e11ExceptionalSchemeGlueData_parametersCompatible R)

@[reassoc (attr := simp)]
theorem e11ExceptionalFamilyParameterMap_chart
    (R : Type) [CommRing R] (i : Fin 16) :
    (e11ExceptionalSchemeGlueData R).ι i ≫ e11ExceptionalFamilyParameterMap R =
      e11AffineChartParameterMap R (e11ExceptionalChartIndex i) := by
  unfold e11ExceptionalFamilyParameterMap
  exact ι_glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R)
    (fun j => e11AffineChartParameterMap R (e11ExceptionalChartIndex j))
    (e11ExceptionalSchemeGlueData_parametersCompatible R) i

theorem e11ExceptionalFamily_totalSpace_smooth (R : Type) [CommRing R] :
    Smooth (e11ExceptionalFamilyParameterMap R ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
  apply smooth_of_smooth_chart_restrictions (e11ExceptionalSchemeGlueData R)
  intro i
  erw [← Category.assoc, e11ExceptionalFamilyParameterMap_chart R i,
    e11AffineChartParameterMap_structureMap]
  exact e11AffineChart_structureMap_smooth R (e11ExceptionalChartIndex i)

def e11ExceptionalCentralFiberι (R : Type) [CommRing R] :
    pullback (e11ExceptionalFamilyParameterMap R) (polynomialZeroLocusι R) ⟶
      (e11ExceptionalSchemeGlueData R).glued :=
  pullback.fst _ _

/-- The actual global zero fibre restricts to the canonical chart boundary,
with its scheme structure and projection preserved. -/
def e11ExceptionalCentralFiberChartIso
    (R : Type) [CommRing R] (i : Fin 16) :
    pullback ((e11ExceptionalSchemeGlueData R).ι i) (e11ExceptionalCentralFiberι R) ≅
      pullback (𝟙 (e11AffineChart R (e11ExceptionalChartIndex i)))
        (e11AffineChartBoundaryι R (e11ExceptionalChartIndex i)) :=
  e11CentralFiberRestrictionIso (e11ExceptionalFamilyParameterMap R)
    ((e11ExceptionalSchemeGlueData R).ι i) (e11ExceptionalChartIndex i) (𝟙 _)
    ((e11ExceptionalFamilyParameterMap_chart R i).trans (Category.id_comp _).symm)

@[reassoc (attr := simp)]
theorem e11ExceptionalCentralFiberChartIso_hom_fst
    (R : Type) [CommRing R] (i : Fin 16) :
    (e11ExceptionalCentralFiberChartIso R i).hom ≫ pullback.fst _ _ =
      pullback.fst ((e11ExceptionalSchemeGlueData R).ι i) (e11ExceptionalCentralFiberι R) :=
  e11CentralFiberRestrictionIso_hom_fst _ _ _ _ _

theorem e11ExceptionalCentralFiber_isClosedImmersion (R : Type) [CommRing R] :
    IsClosedImmersion (e11ExceptionalCentralFiberι R) := by
  letI : IsClosedImmersion (polynomialZeroLocusι R) := by
    dsimp [polynomialZeroLocusι]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact inferInstanceAs (IsClosedImmersion
    (pullback.fst (e11ExceptionalFamilyParameterMap R) (polynomialZeroLocusι R)))

def e11ExceptionalCentralFiberChartArrowIso
    (R : Type) [CommRing R] (i : Fin 16) :
    Arrow.mk (pullback.snd (e11ExceptionalCentralFiberι R)
        ((e11ExceptionalSchemeGlueData R).ι i)) ≅
      Arrow.mk (e11AffineChartBoundaryι R (e11ExceptionalChartIndex i)) :=
  e11CentralFiberIdentityChartArrowIso (e11ExceptionalFamilyParameterMap R)
    (e11ExceptionalChartIndex i) ((e11ExceptionalSchemeGlueData R).ι i)
    (e11ExceptionalFamilyParameterMap_chart R i)

/-- Smooth total space and actual scheme-theoretic coordinate boundary on
every chart of the sixteen-chart family. Global irreducible-component
tracking, and realization inside the manuscript family, are not asserted. -/
theorem e11ExceptionalFamily_smooth_coordinateNC (R : Type) [CommRing R] :
    Smooth (e11ExceptionalFamilyParameterMap R ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) ∧
    IsClosedImmersion (e11ExceptionalCentralFiberι R) ∧
    ∀ i : Fin 16, Nonempty
      (Arrow.mk (pullback.snd (e11ExceptionalCentralFiberι R)
          ((e11ExceptionalSchemeGlueData R).ι i)) ≅
        Arrow.mk (e11AffineChartBoundaryι R (e11ExceptionalChartIndex i))) :=
  ⟨e11ExceptionalFamily_totalSpace_smooth R, e11ExceptionalCentralFiber_isClosedImmersion R,
    fun i => ⟨e11ExceptionalCentralFiberChartArrowIso R i⟩⟩

end

end E11Paper1

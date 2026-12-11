module

public import E11Paper1.QuadraticUnitFamilyBaseChange
public import E11Paper1.E11ExceptionalSubdivisionGluing
public import E11Paper1.QuadraticChartEquations

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

/-- The already constructed sixteen-chart morphism with the coefficient-polynomial
equation as target, rather than its equivalent monoid-algebra presentation. -/
def e11ExceptionalEquationSubdivisionMap :
    (e11ExceptionalSchemeGlueData K).glued ⟶
      Spec (CommRingCat.of (QuadraticEquationAlgebra (e11BaseQuarticMonomial K))) :=
  e11ExceptionalQuadraticSubdivisionMap K ≫ Spec.map (CommRingCat.ofHom
    (e11QuadraticEquationQuotientEquiv K).symm.toRingEquiv.toRingHom)

variable {B : Type} [CommRing B] (φ : E11EvenBaseAlgebra K →+* B) (u : Bˣ)

/-- The untwisted equation on the same coefficient root cover as the twisted family. -/
def e11UnitUntwistedCoverMap :
    Spec (CommRingCat.of (QuadraticEquationAlgebra
      (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))) ⟶
    Spec (CommRingCat.of (QuadraticEquationAlgebra (e11BaseQuarticMonomial K))) :=
  Spec.map (CommRingCat.ofHom (quadraticEquationBaseChangeHom
    ((algebraMap B (QuadraticUnitCover u)).comp φ) (e11BaseQuarticMonomial K)))

theorem e11UnitUntwistedCoverMap_etale [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Etale (e11UnitUntwistedCoverMap K φ u) := by
  apply MorphismProperty.of_isPullback
    (quadraticEquation_isPullback
      ((algebraMap B (QuadraticUnitCover u)).comp φ) (e11BaseQuarticMonomial K))
  change Etale (Spec.map (CommRingCat.ofHom φ ≫
    CommRingCat.ofHom (algebraMap B (QuadraticUnitCover u))))
  rw [Spec.map_comp]
  letI := quadraticUnitCoverMap_etale u
  exact inferInstanceAs (Etale (quadraticUnitCoverMap u ≫ Spec.map (CommRingCat.ofHom φ)))

theorem e11UnitUntwistedCoverMap_surjective [IsDomain B]
    [Surjective (Spec.map (CommRingCat.ofHom φ))] :
    Surjective (e11UnitUntwistedCoverMap K φ u) := by
  apply MorphismProperty.of_isPullback
    (quadraticEquation_isPullback
      ((algebraMap B (QuadraticUnitCover u)).comp φ) (e11BaseQuarticMonomial K))
  change Surjective (Spec.map (CommRingCat.ofHom φ ≫
    CommRingCat.ofHom (algebraMap B (QuadraticUnitCover u))))
  rw [Spec.map_comp]
  letI := quadraticUnitCoverMap_surjective u
  exact inferInstanceAs (Surjective (quadraticUnitCoverMap u ≫ Spec.map (CommRingCat.ofHom φ)))

/-- A genuine scheme: the pullback of the glued subdivision to the root cover.
No smoothness, gluing or family-instance proposition is assumed. -/
def e11UnitTwistedExceptionalModel : Scheme :=
  pullback (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u)

def e11UnitTwistedExceptionalProjection :
    e11UnitTwistedExceptionalModel K φ u ⟶ (e11ExceptionalSchemeGlueData K).glued :=
  pullback.fst _ _

/-- Map from the constructed smooth model to the unit-twisted E11 equation.
This is not yet claimed proper, birational, or descended off the root cover. -/
def e11UnitTwistedExceptionalMap :
    e11UnitTwistedExceptionalModel K φ u ⟶
    Spec (CommRingCat.of (QuadraticEquationAlgebra ((u : B) *
      φ (e11BaseQuarticMonomial K)))) :=
  pullback.snd _ _ ≫ quadraticUnitTrivializedFamilyMap u (φ (e11BaseQuarticMonomial K))

def e11UnitTwistedExceptionalStructureMap :
    e11UnitTwistedExceptionalModel K φ u ⟶ Spec (CommRingCat.of K) :=
  e11UnitTwistedExceptionalProjection K φ u ≫ e11ExceptionalFamilyParameterMap K ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

theorem e11UnitTwistedExceptionalProjection_etale
    [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Etale (e11UnitTwistedExceptionalProjection K φ u) := by
  letI := e11UnitUntwistedCoverMap_etale K φ u
  exact inferInstanceAs (Etale (pullback.fst _ (e11UnitUntwistedCoverMap K φ u)))

theorem e11UnitTwistedExceptionalProjection_surjective
    [IsDomain B] [Surjective (Spec.map (CommRingCat.ofHom φ))] :
    Surjective (e11UnitTwistedExceptionalProjection K φ u) := by
  letI := e11UnitUntwistedCoverMap_surjective K φ u
  exact inferInstanceAs (Surjective (pullback.fst _ (e11UnitUntwistedCoverMap K φ u)))

/-- Smoothness of the constructed total space after the coefficient root cover.
The unit can be nonconstant. This is a local model, not manuscript T1. -/
theorem e11UnitTwistedExceptionalModel_smooth
    [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Smooth (e11UnitTwistedExceptionalStructureMap K φ u) := by
  letI := e11UnitTwistedExceptionalProjection_etale K φ u
  letI := e11ExceptionalFamily_totalSpace_smooth K
  exact inferInstanceAs (Smooth (e11UnitTwistedExceptionalProjection K φ u ≫
    (e11ExceptionalFamilyParameterMap K ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))))

/-- Principal-open coefficient charts are actual instances, not an assumed
etale realization. Units may be nonconstant on these open charts. -/
theorem e11LocalizedUnitTwistedExceptionalModel_smooth [Invertible (2 : K)]
    (d : E11EvenBaseAlgebra K) (v : (Localization.Away d)ˣ) :
    Smooth (e11UnitTwistedExceptionalStructureMap K
      (algebraMap (E11EvenBaseAlgebra K) (Localization.Away d)) v) := by
  have htwo : IsUnit (2 : Localization.Away d) := by
    have h := (isUnit_of_invertible (2 : K)).map (algebraMap K (Localization.Away d))
    rw [map_ofNat] at h
    exact h
  letI := htwo.invertible
  exact e11UnitTwistedExceptionalModel_smooth K _ v

theorem e11ComplexLocalizedUnitTwistedExceptionalModel_smooth
    (d : E11EvenBaseAlgebra ℂ) (v : (Localization.Away d)ˣ) :
    Smooth (e11UnitTwistedExceptionalStructureMap ℂ
      (algebraMap (E11EvenBaseAlgebra ℂ) (Localization.Away d)) v) := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  exact e11LocalizedUnitTwistedExceptionalModel_smooth ℂ d v

end
end E11Paper1

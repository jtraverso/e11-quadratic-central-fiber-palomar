module

public import E11Paper1.QuadraticGroundParameter
public import E11Paper1.E11DescendedExceptionalStructure

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

/-- The equation presentation retains the actual universal toric parameter. -/
theorem e11ExceptionalEquationSubdivisionMap_over_groundParameter :
    e11ExceptionalEquationSubdivisionMap K ≫ Spec.map (CommRingCat.ofHom
        (quadraticGroundParameterHom (algebraMap K (E11EvenBaseAlgebra K))
          (e11BaseQuarticMonomial K))) =
      e11ExceptionalFamilyParameterMap K := by
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone, Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (quadraticGroundParameterHom
        (algebraMap K (E11EvenBaseAlgebra K)) (e11BaseQuarticMonomial K)) ≫
      CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv K).symm.toRingHom =
      CommRingCat.ofHom (principalParameterHom (R := K) (e11OriginalLocalBaseMonomial K)) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change (e11OriginalLocalConeEquationEquiv K).symm
        (quadraticGroundParameterHom _ _ (C a)) = principalParameterHom (R := K) _ (C a)
      rw [quadraticGroundParameterHom_C]
      change (e11OriginalLocalConeEquationEquiv K).symm (algebraMap K _ a) = _
      rw [AlgEquiv.commutes]
      simp [principalParameterHom]
    · change (e11OriginalLocalConeEquationEquiv K).symm
        (quadraticGroundParameterHom _ _ X) = principalParameterHom (R := K) _ X
      rw [quadraticGroundParameterHom_X,
        ← e11OriginalLocalConeEquationEquiv_baseMonomial K, AlgEquiv.symm_apply_apply]
      simp [principalParameterHom]
  rw [h]
  exact e11ExceptionalSubdivisionMap_overParameter K

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The normalized parameter on the same coefficient-root cover as the model. -/
def e11UnitNormalizedExceptionalParameterMap :
    e11UnitTwistedExceptionalModel K φ u ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  e11UnitTwistedExceptionalProjection K φ u ≫ e11ExceptionalFamilyParameterMap K

theorem e11UnitNormalizedExceptionalParameterMap_equation :
    e11UnitNormalizedExceptionalParameterMap K u φ =
      pullback.snd (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u) ≫
        Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
          (((algebraMap B (QuadraticUnitCover u)).comp φ).comp
            (algebraMap K (E11EvenBaseAlgebra K)))
          (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))) := by
  unfold e11UnitNormalizedExceptionalParameterMap e11UnitTwistedExceptionalProjection
  erw [← e11ExceptionalEquationSubdivisionMap_over_groundParameter K,
    ← Category.assoc, pullback.condition, Category.assoc]
  congr 1
  unfold e11UnitUntwistedCoverMap
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  exact quadraticGroundParameterHom_baseChange _ _ _

/-- The original, unit-twisted parameter; unlike the normalized parameter,
this is the parameter inherited from the family downstairs. -/
def e11UnitCoveredExceptionalParameterMap :
    e11UnitTwistedExceptionalModel K φ u ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  e11UnitTwistedExceptionalMap K φ u ≫ Spec.map (CommRingCat.ofHom
    (quadraticGroundParameterHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
      ((u : B) * φ (e11BaseQuarticMonomial K))))

theorem e11UnitCoveredExceptionalParameterMap_scaled :
    e11UnitCoveredExceptionalParameterMap K u φ =
      pullback.snd (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u) ≫
        Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom
          (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K)))) := by
  unfold e11UnitCoveredExceptionalParameterMap e11UnitTwistedExceptionalMap
  let p := pullback.snd (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u)
  let β := φ.comp (algebraMap K (E11EvenBaseAlgebra K))
  let q := φ (e11BaseQuarticMonomial K)
  exact (Category.assoc p (quadraticUnitTrivializedFamilyMap u q)
    (Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom β ((u : B) * q))))).trans
      (congrArg (fun f => p ≫ f) (quadraticUnitTrivializedFamilyMap_over_groundParameter β u q))

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalParameterMap_over_ground :
    e11UnitCoveredExceptionalParameterMap K u φ ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      e11UnitTwistedExceptionalStructureMap K φ u := by
  erw [e11UnitCoveredExceptionalParameterMap_scaled K u φ, Category.assoc]
  have h : Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom
        (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K)))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of
        (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K)))))) ≫
        quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ := by
    unfold quadraticUnitCoverMap e11UnitCoefficientGroundMap
    simp only [← Spec.map_comp]
    rw [Spec.map_inj]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact quadraticUnitScaledGroundParameterHom_C _ _ _ a
  erw [h, ← Category.assoc]
  exact e11UnitTwistedExceptionalCoverProjection_over_ground K u φ

variable [Invertible (2 : B)]

/-- The descended family map defines its original affine-line parameter. -/
def e11UnitDescendedExceptionalParameterMap :
    e11UnitDescendedExceptionalModel K u φ ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  e11UnitDescendedExceptionalFamilyMap K u φ ≫ Spec.map (CommRingCat.ofHom
    (quadraticGroundParameterHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
      ((u : B) * φ (e11BaseQuarticMonomial K))))

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalDescentMap_over_parameter :
    e11UnitExceptionalGlobalDescentMap K u φ ≫ e11UnitDescendedExceptionalParameterMap K u φ =
      e11UnitCoveredExceptionalParameterMap K u φ := by
  unfold e11UnitDescendedExceptionalParameterMap e11UnitCoveredExceptionalParameterMap
  rw [← Category.assoc, e11UnitExceptionalGlobalDescentMap_over_family]

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalParameterMap_over_ground :
    e11UnitDescendedExceptionalParameterMap K u φ ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      e11UnitDescendedExceptionalStructureMap K u φ := by
  apply (cancel_epi (e11UnitExceptionalGlobalDescentMap K u φ)).mp
  rw [← Category.assoc, e11UnitExceptionalGlobalDescentMap_over_parameter,
    e11UnitCoveredExceptionalParameterMap_over_ground,
    e11UnitExceptionalGlobalDescentMap_over_ground]

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalParameterMap_chart (i : Fin 16) :
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
        e11UnitDescendedExceptionalParameterMap K u φ =
      e11UnitDescendedExceptionalChartFamilyMap u K φ i ≫ Spec.map (CommRingCat.ofHom
        (quadraticGroundParameterHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K)))
          ((u : B) * φ (e11BaseQuarticMonomial K)))) := by
  unfold e11UnitDescendedExceptionalParameterMap
  erw [← Category.assoc, e11UnitDescendedExceptionalFamilyMap_chart K u φ i]
  rfl

end
end E11Paper1

module

public import E11Paper1.E11ExceptionalGlobalCechComparison

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

theorem e11ExceptionalSubdivisionMap_over_ground :
    e11ExceptionalSubdivisionMap K ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K E11OriginalLocalDualSemigroup))) =
      e11ExceptionalFamilyParameterMap K ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
  have h : Spec.map (CommRingCat.ofHom (principalParameterHom (R := K)
        (e11OriginalLocalBaseMonomial K))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K E11OriginalLocalDualSemigroup))) := by
    rw [← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    simp [principalParameterHom]
  rw [← h, ← Category.assoc, e11ExceptionalSubdivisionMap_overParameter]

theorem e11ExceptionalEquationSubdivisionMap_over_ground :
    e11ExceptionalEquationSubdivisionMap K ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (QuadraticEquationAlgebra (e11BaseQuarticMonomial K)))) =
      e11ExceptionalFamilyParameterMap K ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
  rw [e11ExceptionalEquationSubdivisionMap_eq_cone, Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap K (QuadraticEquationAlgebra (e11BaseQuarticMonomial K))) ≫
      CommRingCat.ofHom (e11OriginalLocalConeEquationEquiv K).symm.toRingHom =
      CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K E11OriginalLocalDualSemigroup)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (e11OriginalLocalConeEquationEquiv K).symm.commutes a
  rw [h]
  exact e11ExceptionalSubdivisionMap_over_ground K

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The ground coefficient map induced by the actual coefficient homomorphism. -/
def e11UnitCoefficientGroundMap : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (φ.comp (algebraMap K (E11EvenBaseAlgebra K))))

theorem e11UnitUntwistedCoverMap_over_ground :
    e11UnitUntwistedCoverMap K φ u ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (QuadraticEquationAlgebra (e11BaseQuarticMonomial K)))) =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of
        (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K)))))) ≫
        quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ := by
  unfold e11UnitUntwistedCoverMap quadraticUnitCoverMap e11UnitCoefficientGroundMap
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change quadraticEquationBaseChangeHom ((algebraMap B (QuadraticUnitCover u)).comp φ)
    (e11BaseQuarticMonomial K) (AdjoinRoot.of _ (algebraMap K (E11EvenBaseAlgebra K) a)) = _
  rw [quadraticEquationBaseChangeHom_of]
  rfl

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalCoverProjection_over_ground :
    e11UnitTwistedExceptionalCoverProjection u K φ ≫
        quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ =
      e11UnitTwistedExceptionalStructureMap K φ u := by
  let f := e11ExceptionalEquationSubdivisionMap K
  let g := e11UnitUntwistedCoverMap K φ u
  let p := pullback.fst f g
  let q := pullback.snd f g
  let c := Spec.map (CommRingCat.ofHom (AdjoinRoot.of
    (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))))
  let b := quadraticUnitCoverMap u ≫ e11UnitCoefficientGroundMap K φ
  let a := Spec.map (CommRingCat.ofHom
    (algebraMap K (QuadraticEquationAlgebra (e11BaseQuarticMonomial K))))
  change (q ≫ c) ≫ b = p ≫ e11ExceptionalFamilyParameterMap K ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))
  have h : g ≫ a = c ≫ b := e11UnitUntwistedCoverMap_over_ground K u φ
  exact (Category.assoc q c b).trans <|
    (congrArg (fun x => q ≫ x) h.symm).trans <|
    (Category.assoc q g a).symm.trans <|
    (congrArg (fun x => x ≫ a) (pullback.condition (f := f) (g := g)).symm).trans <|
    (Category.assoc p f a).trans <|
    congrArg (fun x => p ≫ x) (e11ExceptionalEquationSubdivisionMap_over_ground K)

variable [Invertible (2 : B)]

/-- The descended structural map to the original ground base, not a new ground map. -/
def e11UnitDescendedExceptionalStructureMap :
    e11UnitDescendedExceptionalModel K u φ ⟶ Spec (CommRingCat.of K) :=
  e11UnitDescendedExceptionalBaseMap K u φ ≫ e11UnitCoefficientGroundMap K φ

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalDescentMap_over_ground :
    e11UnitExceptionalGlobalDescentMap K u φ ≫ e11UnitDescendedExceptionalStructureMap K u φ =
      e11UnitTwistedExceptionalStructureMap K φ u := by
  unfold e11UnitDescendedExceptionalStructureMap
  rw [← Category.assoc, (e11UnitExceptionalGlobalDescent_isPullback K u φ).w, Category.assoc,
    e11UnitTwistedExceptionalCoverProjection_over_ground]

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalStructureMap_chart (i : Fin 16) :
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
        e11UnitDescendedExceptionalStructureMap K u φ =
      e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ := by
  unfold e11UnitDescendedExceptionalStructureMap
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun f => f ≫ e11UnitCoefficientGroundMap K φ)
      (e11UnitDescendedExceptionalBaseMap_chart K u φ i))

theorem e11UnitExceptionalGlobalDescentMap_etale :
    Etale (e11UnitExceptionalGlobalDescentMap K u φ) :=
  MorphismProperty.of_isPullback (e11UnitExceptionalGlobalDescent_isPullback K u φ).flip
    (quadraticUnitCoverMap_etale u)

/-- Smoothness over the original ground base after the proved etale covering.
This is not yet smoothness of the descended source itself. -/
theorem e11UnitDescendedExceptionalStructureMap_smooth_after_cover
    [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Smooth (e11UnitExceptionalGlobalDescentMap K u φ ≫
      e11UnitDescendedExceptionalStructureMap K u φ) := by
  rw [e11UnitExceptionalGlobalDescentMap_over_ground]
  exact e11UnitTwistedExceptionalModel_smooth K φ u

end
end E11Paper1

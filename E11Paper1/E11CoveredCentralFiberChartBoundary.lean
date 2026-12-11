module

public import E11Paper1.E11CoveredCentralFiberToricComparison

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The actual map from a covered chart to its original unimodular chart. -/
def e11UnitCoveredExceptionalChartToricMap (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ e11AffineChart K (e11ExceptionalChartIndex i) :=
  pullback.fst (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u)

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalChartToricMap_over_normalizedParameter (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitNormalizedExceptionalParameterMap K u φ =
      e11UnitCoveredExceptionalChartToricMap K u φ i ≫
        e11AffineChartParameterMap K (e11ExceptionalChartIndex i) := by
  unfold e11UnitNormalizedExceptionalParameterMap e11UnitTwistedExceptionalProjection
    e11UnitCoveredExceptionalChartToricMap
  erw [← Category.assoc, e11UnitTwistedExceptionalChartInclusion_fst u K φ i, Category.assoc,
    e11ExceptionalFamilyParameterMap_chart K i] <;> rfl

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalChartParameterMap_scaled (i : Fin 16) :
    e11UnitCoveredExceptionalChartParameterMap K u φ i =
      pullback.snd (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u) ≫
        Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom
          (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K)))) := by
  unfold e11UnitCoveredExceptionalChartParameterMap
  erw [e11UnitCoveredExceptionalParameterMap_scaled K u φ, ← Category.assoc,
    e11UnitTwistedExceptionalChartInclusion_snd u K φ i] <;> rfl

theorem e11UnitCoveredExceptionalChart_normalizedEquationParameter (i : Fin 16) :
    pullback.snd (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u) ≫
        Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
          ((algebraMap B (QuadraticUnitCover u)).comp
            (φ.comp (algebraMap K (E11EvenBaseAlgebra K))))
          (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))) =
      e11UnitCoveredExceptionalChartToricMap K u φ i ≫
        e11AffineChartParameterMap K (e11ExceptionalChartIndex i) := by
  erw [← e11UnitCoveredExceptionalChartToricMap_over_normalizedParameter K u φ i,
    e11UnitNormalizedExceptionalParameterMap_equation K u φ, ← Category.assoc,
    e11UnitTwistedExceptionalChartInclusion_snd u K φ i] <;> rfl

/-- The original parameter zero fibre in the covered chart is the pullback
of its canonical squarefree coordinate boundary. -/
def e11UnitCoveredExceptionalChartZeroFiberBoundaryIso (i : Fin 16) :
    pullback (e11UnitCoveredExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K) ≅
      pullback (e11UnitCoveredExceptionalChartToricMap K u φ i)
        (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i)) :=
  pullback.congrHom (e11UnitCoveredExceptionalChartParameterMap_scaled K u φ i) rfl ≪≫
    quadraticUnitGroundZeroFiberBaseChangeIso
      (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K))
      (pullback.snd (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u)) ≪≫
    pullback.congrHom (e11UnitCoveredExceptionalChart_normalizedEquationParameter K u φ i) rfl ≪≫
    (e11LocalZeroFiberIso (e11ExceptionalChartIndex i)
      (e11UnitCoveredExceptionalChartToricMap K u φ i)).symm

private theorem isoTrans_hom_over {A B C X : Scheme}
    {e : A ≅ B} {f : B ≅ C} {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ X}
    (he : e.hom ≫ b = a) (hf : f.hom ≫ c = b) : (e ≪≫ f).hom ≫ c = a :=
  (Category.assoc e.hom f.hom c).trans ((congrArg (fun g => e.hom ≫ g) hf).trans he)

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalChartZeroFiberBoundaryIso_hom_fst (i : Fin 16) :
    (e11UnitCoveredExceptionalChartZeroFiberBoundaryIso K u φ i).hom ≫ pullback.fst _ _ =
      pullback.fst (e11UnitCoveredExceptionalChartParameterMap K u φ i) (polynomialZeroLocusι K) := by
  have hi : (e11LocalZeroFiberIso (e11ExceptionalChartIndex i)
      (e11UnitCoveredExceptionalChartToricMap K u φ i)).inv ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact (e11LocalZeroFiberIso_hom_fst _ _).symm
  have hp := quadraticUnitGroundZeroFiberBaseChangeIso_hom_fst
    (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K))
    (pullback.snd (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u))
  exact isoTrans_hom_over
    (pullbackCongrHom_preserves_fst (e11UnitCoveredExceptionalChartParameterMap_scaled K u φ i)
      (polynomialZeroLocusι K)) <|
    isoTrans_hom_over hp <|
    isoTrans_hom_over
      (pullbackCongrHom_preserves_fst (e11UnitCoveredExceptionalChart_normalizedEquationParameter K u φ i)
        (polynomialZeroLocusι K)) hi

/-- Restriction of the actual global covered central fibre to each actual
covered chart, retaining its scheme structure and ambient projection. -/
def e11UnitCoveredExceptionalCentralFiberChartBoundaryIso (i : Fin 16) :
    pullback (e11UnitTwistedExceptionalChartInclusion u K φ i)
      (e11UnitCoveredExceptionalCentralFiberι K u φ) ≅
    pullback (e11UnitCoveredExceptionalChartToricMap K u φ i)
      (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i)) :=
  pullbackRightPullbackFstIso (e11UnitCoveredExceptionalParameterMap K u φ)
    (polynomialZeroLocusι K) (e11UnitTwistedExceptionalChartInclusion u K φ i) ≪≫
    e11UnitCoveredExceptionalChartZeroFiberBoundaryIso K u φ i

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalCentralFiberChartBoundaryIso_hom_fst (i : Fin 16) :
    (e11UnitCoveredExceptionalCentralFiberChartBoundaryIso K u φ i).hom ≫ pullback.fst _ _ =
      pullback.fst (e11UnitTwistedExceptionalChartInclusion u K φ i)
        (e11UnitCoveredExceptionalCentralFiberι K u φ) := by
  unfold e11UnitCoveredExceptionalCentralFiberChartBoundaryIso
  erw [Iso.trans_hom, Category.assoc,
    e11UnitCoveredExceptionalChartZeroFiberBoundaryIso_hom_fst K u φ i]
  exact pullbackRightPullbackFstIso_hom_fst _ _ _

theorem e11UnitCoveredExceptionalChartToricMap_etale (i : Fin 16)
    [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))] :
    Etale (e11UnitCoveredExceptionalChartToricMap K u φ i) := by
  exact MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback (e11ExceptionalChartEquationMap K i)
      (e11UnitUntwistedCoverMap K φ u)).flip (e11UnitUntwistedCoverMap_etale K φ u)

end
end E11Paper1

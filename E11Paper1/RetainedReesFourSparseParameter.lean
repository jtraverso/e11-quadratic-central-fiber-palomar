module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSparseModel

@[expose] public section

/-! The SAME literal s on the retained sparse Rees source and the actual
graph model, with the induced map on literal zero fibres. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesSparse
open OriginalSectorSparseLattice
attribute [local instance] legacyCommRing legacySelfAction

theorem chartIso_fibre (c : Fin 8) :
    chartIso c (OriginalSectorGlued.root 3 (index c)) = bZeroSpFiberEq (chart c) := by
  rw [chartIso_root]
  have h := bZeroSpFromQuad_root (chart c)
  change bZeroSpFromSubst (chart c) (bZeroSparseSubstEquiv (AdjoinRoot.root _)) =
    bZeroSpFiberEq (chart c) at h
  rw [show bZeroSparseSubstEquiv (AdjoinRoot.root _) = chartX 4 from
    bZeroQuadSubstEquiv_root _, bZeroSpFromSubst_X] at h
  exact h

@[reassoc]
theorem sparseToGraph_parameter : sparseToGraph ≫ OriginalSectorGlued.parameter 3 = bZeroSpParameter := by
  apply bZeroSpGlueInput.glueData.openCover.hom_ext
  intro c
  obtain ⟨j, rfl⟩ := chart_surjective c
  change bZeroSpι (chart j) ≫ (sparseToGraph ≫ OriginalSectorGlued.parameter 3) =
    bZeroSpι (chart j) ≫ bZeroSpParameter
  rw [sparseToGraph_chart_assoc, OriginalSectorGlued.chart_parameter, bZeroSpι_parameter,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((OriginalSectorGlued.principal_naturality (chartIso j).toAlgHom
      (OriginalSectorGlued.root 3 (index j))).trans
        (congrArg (principalParameterHom (R := ℂ)) (chartIso_fibre j)))

@[reassoc]
theorem sparseReesToGraph_parameter :
    sparseReesToGraph ≫ OriginalSectorGlued.parameter 3 = bZeroSpReesParameter := by
  rw [sparseReesToGraph, Category.assoc, sparseToGraph_parameter, bZeroSpPhiS_inv_parameter]

def sparseReesZeroToGraph :
    pullback bZeroSpReesParameter (polynomialZeroLocusι ℂ) ⟶
      pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) :=
  pullback.map bZeroSpReesParameter (polynomialZeroLocusι ℂ)
    (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ)
    sparseReesToGraph
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id bZeroSpReesParameter).trans sparseReesToGraph_parameter.symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

end RetainedReesSparse
end
end E11Paper1.Chart4

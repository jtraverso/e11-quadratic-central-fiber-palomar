module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourSparseParameter

@[expose] public section

/-! Retained whole Q-chart comparison, original coordinates and literal s.
This does not assert the whole SPQR-model identification. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesQ

abbrev Raw := BZeroRawChartRing bZeroThirdX2QuadRelations
def rawX (k : Fin 6) : Raw := Ideal.Quotient.mk _ (X k)
def F : HypAmbient := OriginalSectorCharts.relation 3 (.inr (.inr none))

theorem F_eq : F = (-(X 3 ^ 2 * X 4)) ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 +
    X 2 ^ 4 + X 0 ^ 4 * (-(X 3 ^ 2 * X 4)) ^ 4 - X 0 * X 1 * X 2 * X 4 := by
  change opIncSparse 3 ![X 0, X 1, X 2, -(X 3 ^ 2 * X 4)] - X 0 * X 1 * X 2 * X 4 = _
  rw [RetainedReesIndices.sparse_three, bZeroIncidenceSparse_explicit]
  rfl

theorem raw_equation0 : rawX 3 ^ 2 + rawX 0 ^ 4 * rawX 1 ^ 4 + rawX 1 ^ 4 + 1 +
    rawX 2 ^ 4 + rawX 0 ^ 4 * rawX 3 ^ 4 - rawX 0 * rawX 1 * rawX 2 * rawX 5 = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span (Set.range bZeroThirdX2QuadRelations)))
      (bZeroThirdX2QuadRelations 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
  rw [bZeroThirdX2QuadRelations_eq.1] at h
  simpa only [rawX, map_sub, map_add, map_mul, map_pow, map_one] using h

theorem raw_equation1 : rawX 3 + rawX 4 ^ 2 * rawX 5 = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span (Set.range bZeroThirdX2QuadRelations)))
      (bZeroThirdX2QuadRelations 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)
  rw [bZeroThirdX2QuadRelations_eq.2] at h
  simpa only [rawX, map_add, map_mul, map_pow] using h

theorem raw_x3 : rawX 3 = -(rawX 4 ^ 2 * rawX 5) := eq_neg_of_add_eq_zero_left raw_equation1

def forwardPolys : Fin 6 → HypAmbient := ![X 0, X 1, X 2, -(X 3 ^ 2 * X 4), X 3, X 4]

theorem forward_relation0 : aeval forwardPolys (bZeroThirdX2QuadRelations 0) = F := by
  rw [bZeroThirdX2QuadRelations_eq.1, F_eq]
  simp [forwardPolys]

theorem forward_relation1 : aeval forwardPolys (bZeroThirdX2QuadRelations 1) = 0 := by
  rw [bZeroThirdX2QuadRelations_eq.2]
  simp [forwardPolys]

theorem forward_eval (p : BZeroIncidenceAmbient) :
    aeval (fun k => (Ideal.Quotient.mk (Ideal.span {F})) (forwardPolys k)) p =
      Ideal.Quotient.mk (Ideal.span {F}) (aeval forwardPolys p) := by
  have h : aeval (fun k => (Ideal.Quotient.mk (Ideal.span {F})) (forwardPolys k)) =
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})).comp (aeval forwardPolys) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact AlgHom.congr_fun h p

def forward : Raw →ₐ[ℂ] HypChartRing F :=
  chartQuotLift _ (fun k => Ideal.Quotient.mk (Ideal.span {F}) (forwardPolys k)) (by
    intro j
    rw [forward_eval]
    fin_cases j
    · change (Ideal.Quotient.mk (Ideal.span {F}))
        ((aeval forwardPolys) (bZeroThirdX2QuadRelations 0)) = 0
      rw [forward_relation0]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    · change (Ideal.Quotient.mk (Ideal.span {F}))
        ((aeval forwardPolys) (bZeroThirdX2QuadRelations 1)) = 0
      rw [forward_relation1, map_zero])

theorem forward_mk (p : BZeroIncidenceAmbient) :
    forward (Ideal.Quotient.mk _ p) =
      aeval (fun k => (Ideal.Quotient.mk (Ideal.span {F})) (forwardPolys k)) p := rfl

theorem forward_X (k : Fin 6) : forward (rawX k) = Ideal.Quotient.mk _ (forwardPolys k) := by
  rw [rawX, forward_mk, aeval_X]

def backwardVals : Fin 5 → Raw := ![rawX 0, rawX 1, rawX 2, rawX 4, rawX 5]

theorem backward_F : aeval backwardVals F = 0 := by
  rw [F_eq]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, aeval_X,
    backwardVals, Matrix.cons_val, Fin.isValue]
  rw [← raw_x3]
  exact raw_equation0

def backward : HypChartRing F →ₐ[ℂ] Raw :=
  Ideal.Quotient.liftₐ _ (aeval backwardVals) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul, backward_F, mul_zero])

theorem backward_mk (p : HypAmbient) :
    backward (Ideal.Quotient.mk _ p) = aeval backwardVals p := rfl

theorem forward_backward : forward.comp backward = AlgHom.id ℂ (HypChartRing F) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro l
  change forward (backward (Ideal.Quotient.mk _ (X l))) = Ideal.Quotient.mk _ (X l)
  rw [backward_mk, aeval_X]
  fin_cases l <;> simp [backwardVals, forward_X, forwardPolys]

theorem backward_forward : backward.comp forward = AlgHom.id ℂ Raw := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change backward (forward (rawX k)) = rawX k
  rw [forward_X, backward_mk]
  fin_cases k <;> simp [forwardPolys, backwardVals, raw_x3]

def rawIso : Raw ≃ₐ[ℂ] HypChartRing F :=
  AlgEquiv.ofAlgHom forward backward forward_backward backward_forward

def actualChartIso : OriginalSectorGlued.ChartRing 3 12 ≃ₐ[ℂ]
    BZeroChart1QuadChartRing .thirdX2 :=
  (OriginalSectorGraph.ringIso 3 12).trans
    (rawIso.symm.trans (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).symm)

theorem actualChartIso_root : actualChartIso (OriginalSectorGlued.root 3 12) =
    (AdjoinRoot.root _ : BZeroChart1QuadChartRing .thirdX2) := by
  apply (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).injective
  change (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2))
    ((bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).symm
      (rawIso.symm (OriginalSectorGraph.ringIso 3 12 (OriginalSectorGlued.root 3 12)))) = _
  refine (AlgEquiv.apply_symm_apply
    (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)) _).trans ?_
  refine (congrArg (fun a => rawIso.symm a) (OriginalSectorGraph.ringIso_root 3 12)).trans ?_
  refine Eq.trans ?_ (bZeroQuadSubstEquiv_root (bZeroChart1ChartRels .thirdX2)).symm
  change backward (Ideal.Quotient.mk (Ideal.span {F}) (X 3)) = rawX 4
  rw [backward_mk, aeval_X]
  rfl

theorem actualChartIso_original (k : Fin 4) :
    actualChartIso (OriginalSectorGlued.originalX 3 12 k) =
      (AdjoinRoot.of _ (Ideal.Quotient.mk _ (X k.castSucc.castSucc)) :
        BZeroChart1QuadChartRing .thirdX2) := by
  apply (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).injective
  change (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2))
    ((bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).symm
      (rawIso.symm (OriginalSectorGraph.ringIso 3 12 (OriginalSectorGlued.originalX 3 12 k)))) = _
  refine (AlgEquiv.apply_symm_apply
    (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)) _).trans ?_
  refine (congrArg (fun a => rawIso.symm a) (OriginalSectorGraph.ringIso_originalX 3 12 k)).trans ?_
  refine Eq.trans ?_ (bZeroQuadSubstEquiv_of
    (bZeroChart1ChartRels .thirdX2) (X k.castSucc.castSucc)).symm
  change backward (Ideal.Quotient.mk (Ideal.span {F})
    (OriginalSectorCharts.coordinates (.inr (.inr none)) k)) =
    Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X k.castSucc.castSucc))
  fin_cases k <;>
    simp [OriginalSectorCharts.coordinates, backward_mk, backwardVals,
      BZeroSaturationTask.substVar, Function.update]
  all_goals first | rfl | exact raw_x3.symm

def toGraph : BZeroChart1QuadChart .thirdX2 ⟶ OriginalSectorGlued.Model 3 :=
  Spec.map (CommRingCat.ofHom actualChartIso.toRingHom) ≫ OriginalSectorGlued.chart 3 12

instance : IsOpenImmersion toGraph := by
  letI := isIso_spec_ringEquiv actualChartIso.toRingEquiv
  unfold toGraph
  infer_instance

@[reassoc]
theorem toGraph_parameter : toGraph ≫ OriginalSectorGlued.parameter 3 =
    bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadParameter := by
  rw [toGraph, Category.assoc, OriginalSectorGlued.chart_parameter,
    bZeroChart1QuadChartι_parameter, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    ((OriginalSectorGlued.principal_naturality actualChartIso.toAlgHom
      (OriginalSectorGlued.root 3 12)).trans
        (congrArg (principalParameterHom (R := ℂ)) actualChartIso_root))

def zeroToGraph :
    pullback (bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadParameter) (polynomialZeroLocusι ℂ) ⟶
      pullback (OriginalSectorGlued.parameter 3) (polynomialZeroLocusι ℂ) :=
  pullback.map _ _ _ _ toGraph
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ)}))))
    (𝟙 (Spec (CommRingCat.of (Polynomial ℂ))))
    ((Category.comp_id _).trans toGraph_parameter.symm)
    ((Category.comp_id (polynomialZeroLocusι ℂ)).trans (Category.id_comp (polynomialZeroLocusι ℂ)).symm)

end RetainedReesQ
end
end E11Paper1.Chart4

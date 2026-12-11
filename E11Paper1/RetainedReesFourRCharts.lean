module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourQComparison

@[expose] public section

/-! The two WHOLE retained R charts and their actual common-face separators.
No localization of s is used in the chart comparisons. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesR

def index : BZeroResSide → Fin 15 | .w => 13 | .s => 14

theorem oldIndex (c : BZeroResSide) :
    OriginalSectorGraph.oldIndex (index c) = .inr (.inr (some (RetainedReesIndices.oldR c))) := by cases c <;> rfl

theorem relation_eq (c : BZeroResSide) :
    OriginalSectorCharts.relation 3 (.inr (.inr (some (RetainedReesIndices.oldR c)))) = bZeroResRelation c := by
  cases c
  · change opIncSparse 3 ![X 0, X 1, X 4 * X 2, -(X 2 * X 3 ^ 2)] - X 0 * X 1 * X 4 = _
    rw [RetainedReesIndices.sparse_three, bZeroIncidenceSparse_explicit, bZeroResRelation_w]
    rfl
  · change opIncSparse 3 ![X 0, X 1, X 4 * -(X 3 ^ 2 * X 2), X 2] - X 0 * X 1 * X 4 = _
    rw [RetainedReesIndices.sparse_three, bZeroIncidenceSparse_explicit, bZeroResRelation_s]
    rfl

def hypersurfaceIso (c : BZeroResSide) :
    OriginalSectorCharts.Ring 3 (OriginalSectorGraph.oldIndex (index c)) ≃ₐ[ℂ] BZeroResChartRing c :=
  Ideal.quotientEquivAlgOfEq ℂ (by rw [bZeroResIdeal_eq, oldIndex, relation_eq])

theorem hypersurfaceIso_mk (c : BZeroResSide) (f : HypAmbient) :
    hypersurfaceIso c (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

def chartIso (c : BZeroResSide) :
    OriginalSectorGlued.ChartRing 3 (index c) ≃ₐ[ℂ] BZeroResChartRing c :=
  (OriginalSectorGraph.ringIso 3 (index c)).trans (hypersurfaceIso c)

def originalPolys (c : BZeroResSide) : Fin 4 → HypAmbient :=
  ![X 0, X 1, X 4 * bZeroResSubst c 2, bZeroResSubst c 3]

theorem chartIso_original (c : BZeroResSide) (k : Fin 4) :
    chartIso c (OriginalSectorGlued.originalX 3 (index c) k) =
      Ideal.Quotient.mk _ (originalPolys c k) := by
  change hypersurfaceIso c
    (OriginalSectorGraph.ringIso 3 (index c) (OriginalSectorGlued.originalX 3 (index c) k)) = _
  rw [OriginalSectorGraph.ringIso_originalX]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.coordinates
    (OriginalSectorGraph.oldIndex (index c)) k) = _
  rw [oldIndex]
  fin_cases k
  · rfl
  · rfl
  · exact congrArg (fun f : HypAmbient => Ideal.Quotient.mk (bZeroResIdeal c) (X 4 * f)) (RetainedReesIndices.rSubst c 2)
  · exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.rSubst c 3)

def fibre (c : BZeroResSide) : BZeroResChartRing c := Ideal.Quotient.mk _ (bZeroResSubst c 4)

theorem chartIso_root (c : BZeroResSide) :
    chartIso c (OriginalSectorGlued.root 3 (index c)) = fibre c := by
  change hypersurfaceIso c
    (OriginalSectorGraph.ringIso 3 (index c) (OriginalSectorGlued.root 3 (index c))) = _
  rw [OriginalSectorGraph.ringIso_root]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.root (OriginalSectorGraph.oldIndex (index c))) = _
  rw [oldIndex]
  exact congrArg (Ideal.Quotient.mk _) (RetainedReesIndices.rSubst c 4)

theorem chartIso_dual (c : BZeroResSide) (l : Fin 5) :
    chartIso c (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial (index c) l)) =
      Ideal.Quotient.mk _ (C (UniversalSectorFan.coordinateSign (index c) l) * X l) := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 3 (index c) (Ideal.Quotient.mk _ _)) = _
  rw [OriginalSectorGraph.ringIso_mk,
    if_neg (show ¬ (index c).val < 8 by cases c <;> decide), RetainedReesSparse.coefficient_dual]
  rfl

theorem separator_w_s : UniversalSectorFan.separator 13 (UniversalSectorFan.weight 13 14) =
    UniversalSectorFan.dual 13 3 := by decide +kernel
theorem separator_s_w : UniversalSectorFan.separator 14 (UniversalSectorFan.weight 14 13) =
    UniversalSectorFan.dual 14 3 := by decide +kernel

theorem denominator_dual {c d : Fin 15} (l : Fin 5)
    (h : UniversalSectorFan.separator c (UniversalSectorFan.weight c d) = UniversalSectorFan.dual c l) :
    UniversalSectorFan.monomialDenominator c (UniversalSectorFan.weight c d) =
      RetainedReesSparse.dualMonomial c l := by
  apply congrArg (fun m : UniversalSectorFan.Cone c => AddMonoidAlgebra.single m (1 : ℂ))
  exact Subtype.ext h

theorem chartIso_separator_w_s :
    chartIso .w ((OriginalSectorGraphEmbeddings.input 3).g (13 : Fin 15) (14 : Fin 15)) = bZeroResSlope .w := by
  change chartIso .w (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator 13 (UniversalSectorFan.weight 13 14))) = _
  rw [denominator_dual 3 separator_w_s]
  simpa [index, UniversalSectorFan.coordinateSign] using chartIso_dual .w 3

theorem chartIso_separator_s_w :
    chartIso .s ((OriginalSectorGraphEmbeddings.input 3).g (14 : Fin 15) (13 : Fin 15)) = bZeroResSlope .s := by
  change chartIso .s (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator 14 (UniversalSectorFan.weight 14 13))) = _
  rw [denominator_dual 3 separator_s_w]
  simpa [index, UniversalSectorFan.coordinateSign] using chartIso_dual .s 3

end RetainedReesR
end
end E11Paper1.Chart4

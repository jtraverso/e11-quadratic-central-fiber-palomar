module

public import E11Paper1.RetainedReesRModel
public import E11Paper1.RetainedReesPLattice

@[expose] public section

/-! The four whole retained P hypersurfaces, with the original coordinates
and the same literal s; no torus restriction of the final charts. -/
namespace E11Paper1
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
namespace RetainedReesP


theorem oldIndex (c : BZeroSSChart) : OriginalSectorGraph.oldIndex (index c) = .inr (.inl c) := by
  cases c <;> rfl

theorem relation_eq (c : BZeroSSChart) :
    OriginalSectorCharts.relation 0 (.inr (.inl c)) = bZeroSSRelation c := by
  rw [bZeroSSRelation_eq]
  change opIncSparse 0 ![X 0, X 4 * bZeroSSToric c 1, bZeroSSToric c 0, bZeroSSToric c 2] - X 0 * X 4 = _
  rw [opIncSparse_zero, bZeroIncidenceSparse_explicit]
  rfl

def hypersurfaceIso (c : BZeroSSChart) :
    OriginalSectorCharts.Ring 0 (OriginalSectorGraph.oldIndex (index c)) ≃ₐ[ℂ] BZeroSSChartRing c :=
  Ideal.quotientEquivAlgOfEq ℂ (congrArg (fun F : HypAmbient => Ideal.span {F})
    (by rw [oldIndex, relation_eq]))

theorem hypersurfaceIso_mk (c : BZeroSSChart) (p : HypAmbient) :
    hypersurfaceIso c (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := rfl

def chartIso (c : BZeroSSChart) : OriginalSectorGlued.ChartRing 0 (index c) ≃ₐ[ℂ] BZeroSSChartRing c :=
  (OriginalSectorGraph.ringIso 0 (index c)).trans (hypersurfaceIso c)

def originalPolys (c : BZeroSSChart) : Fin 4 → HypAmbient :=
  ![X 0, X 4 * bZeroSSToric c 1, bZeroSSToric c 0, bZeroSSToric c 2]

theorem chartIso_original (c : BZeroSSChart) (k : Fin 4) :
    chartIso c (OriginalSectorGlued.originalX 0 (index c) k) = Ideal.Quotient.mk _ (originalPolys c k) := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 0 (index c)
    (OriginalSectorGlued.originalX 0 (index c) k)) = _
  rw [OriginalSectorGraph.ringIso_originalX]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.coordinates (OriginalSectorGraph.oldIndex (index c)) k) = _
  rw [oldIndex]
  fin_cases k <;> rfl

def fibre (c : BZeroSSChart) : BZeroSSChartRing c := Ideal.Quotient.mk _ (bZeroSSToric c 3)

theorem chartIso_root (c : BZeroSSChart) : chartIso c (OriginalSectorGlued.root 0 (index c)) = fibre c := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 0 (index c) (OriginalSectorGlued.root 0 (index c))) = _
  rw [OriginalSectorGraph.ringIso_root]
  change Ideal.Quotient.mk _ (OriginalSectorCharts.root (OriginalSectorGraph.oldIndex (index c))) = _
  rw [oldIndex]
  rfl

theorem chartIso_dual (c : BZeroSSChart) (l : Fin 5) :
    chartIso c (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial (index c) l)) =
      Ideal.Quotient.mk _ (C (UniversalSectorFan.coordinateSign (index c) l) * X l) := by
  change hypersurfaceIso c (OriginalSectorGraph.ringIso 0 (index c) (Ideal.Quotient.mk _ _)) = _
  rw [OriginalSectorGraph.ringIso_mk,
    if_neg (show ¬ (index c).val < 8 by cases c <;> decide), RetainedReesSparse.coefficient_dual]
  rfl

end RetainedReesP
end
end E11Paper1

module

public import E11Paper1.OriginalPencilGlobalGluingClosure
public import E11Paper1.OriginalPencilQuadraticBaseChange
public import E11Paper1.OriginalPencilE11Identification

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

/-- The literal ORIGINAL pencil, constructed from its eleven quotient charts. -/
abbrev OriginalPencilGlobalFamily :=
  originalPencilGlobalCompleteGate.gluing.glueData.glued

def originalPencilGlobalFamilyParameter :
    OriginalPencilGlobalFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  originalPencilGlobalCompleteGate.parameter.parameter

def originalPencilGlobalFamilyChart (i : Fin 11) :
    OriginalPencilSchemeChart i ⟶ OriginalPencilGlobalFamily :=
  originalPencilGlobalCompleteGate.gluing.glueData.ι i

instance originalPencilGlobalFamilyChart_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (originalPencilGlobalFamilyChart i) :=
  originalPencilGlobalCompleteGate.gluing.glueData.ι_isOpenImmersion i

theorem originalPencilGlobalFamilyChart_over_complex_parameter (i : Fin 11) :
    originalPencilGlobalFamilyChart i ≫ originalPencilGlobalFamilyParameter =
      originalPencilChartToParameterSpec i :=
  originalPencilGlobalCompleteGate.parameter.chart_parameter i

/-- The R44 original B-nonzero graph chart now maps into the ACTUAL global pencil. -/
def originalPencilGlobalGraphOpen (i : Fin 11) :
    Spec (CommRingCat.of (OriginalPencilOpenCoefficients i)) ⟶
      OriginalPencilGlobalFamily :=
  originalPencilOpenGraphSpec i ≫ originalPencilGlobalFamilyChart i

instance originalPencilGlobalGraphOpen_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (originalPencilGlobalGraphOpen i) := by
  letI := originalPencilOpenGraphSpec_isOpenImmersion i
  unfold originalPencilGlobalGraphOpen
  infer_instance

theorem originalPencilGlobalGraphOpen_over_complex_parameter (i : Fin 11) :
    originalPencilGlobalGraphOpen i ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom (polynomialParameterValueHom
        (originalPencilOpenComplexHom i) (originalPencilOpenParameter i))) := by
  unfold originalPencilGlobalGraphOpen
  rw [Category.assoc, originalPencilGlobalFamilyChart_over_complex_parameter]
  exact originalPencilOpenGraphSpec_over_complex_parameter i

/-- The already identified D1 source occurs as an OPEN of the constructed global pencil.
This is an algebraic inclusion, not a formal/analytic comparison. -/
def originalE11GlobalGraphOpen :
    Spec (CommRingCat.of E11RawSparsePencilChart) ⟶ OriginalPencilGlobalFamily :=
  originalE11PencilGraphOpen ≫ originalPencilGlobalFamilyChart 0

instance originalE11GlobalGraphOpen_isOpenImmersion :
    IsOpenImmersion originalE11GlobalGraphOpen := by
  unfold originalE11GlobalGraphOpen
  infer_instance

end
end E11Paper1

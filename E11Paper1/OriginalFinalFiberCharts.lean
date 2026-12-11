module

public import E11Paper1.OriginalFinalCentralFiber
public import E11Paper1.E11StrictSNC

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace OriginalFinalFiberCharts
open OriginalFinalGlobalGlue (Model ι parameter)
open OriginalFinalAtlas (ZeroFiber)
open OriginalSectorCentralFiber (F active chartIso chartIso_root)
open OriginalFinalSectorGraphTransport (modelIso modelIso_quadratic)

def presentation (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (HypChartRing (F i c))) ≅
      Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)) :=
  Scheme.Spec.mapIso (chartIso i c).toRingEquiv.toCommRingCatIso.op

/-- The same polynomial presentation is an open chart of the actual global
source, including over the two retained Rees sectors. -/
def smoothChart (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (HypChartRing (F i c))) ⟶ Model :=
  (presentation i c).hom ≫ OriginalSectorGlued.chart i c ≫ (modelIso i).inv ≫ ι (some i)

instance (i : Fin 10) (c : Fin 15) : IsOpenImmersion (smoothChart i c) := by
  unfold smoothChart
  infer_instance

private theorem graph_parameter (i : Fin 10) :
    (modelIso i).inv ≫ ι (some i) ≫ parameter = OriginalSectorGlued.parameter i := by
  rw [OriginalFinalGlobalGlue.ι_parameter, OriginalFinalSectors.parameter, ← modelIso_quadratic]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, OriginalSectorGlued.toGlobalQuadratic_parameter]

abbrev fiberProduct (i : Fin 10) (c : Fin 15) :=
  ∏ l ∈ active c, (hypX l : HypChartRing (F i c))

theorem smoothChart_parameter (i : Fin 10) (c : Fin 15) :
    smoothChart i c ≫ parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (fiberProduct i c))) := by
  simp only [smoothChart, Category.assoc, graph_parameter, OriginalSectorGlued.chart_parameter]
  change Spec.map (CommRingCat.ofHom (chartIso i c).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (principalParameterHom (OriginalSectorGlued.root i c))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    ((OriginalSectorGlued.principal_naturality (chartIso i c).toAlgHom _).trans
      (congrArg (principalParameterHom (R := ℂ)) (chartIso_root i c)))

/-- An actual quotient chart of the global literal fibre. -/
def smoothFiberChart (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (HypChartRing (F i c) ⧸ Ideal.span {fiberProduct i c})) ⟶ ZeroFiber :=
  principalChartZeroFiberι (fiberProduct i c) parameter (smoothChart i c) (smoothChart_parameter i c)

instance (i : Fin 10) (c : Fin 15) : IsOpenImmersion (smoothFiberChart i c) := by
  unfold smoothFiberChart
  infer_instance

/-- These are the pullbacks along the literal global zero inclusion. -/
def smoothFiberChartIso (i : Fin 10) (c : Fin 15) :
    pullback (smoothChart i c) OriginalFinalCentralFiber.fiberι ≅
      Spec (CommRingCat.of (HypChartRing (F i c) ⧸ Ideal.span {fiberProduct i c})) :=
  principalChartZeroFiberIso (fiberProduct i c) parameter (smoothChart i c) (smoothChart_parameter i c)

theorem smoothChart_cover_sector (i : Fin 10) (x : OriginalFinalSectors.Model (some i)) :
    ∃ c y, smoothChart i c y = ι (some i) x := by
  obtain ⟨c, w, hw⟩ := OriginalSectorGlued.chart_cover i ((modelIso i).hom x)
  refine ⟨c, (presentation i c).inv w, ?_⟩
  change ((presentation i c).inv ≫ smoothChart i c) w = _
  rw [smoothChart, Iso.inv_hom_id_assoc]
  simp only [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply (modelIso i).hom (modelIso i).inv,
    Iso.hom_inv_id]
  rfl

theorem smoothFiberChart_cover_sector (i : Fin 10) (z : ZeroFiber)
    (x : OriginalFinalSectors.Model (some i))
    (hx : ι (some i) x = OriginalFinalCentralFiber.fiberι z) :
    ∃ c y, smoothFiberChart i c y = z := by
  obtain ⟨c, w, hw⟩ := smoothChart_cover_sector i x
  obtain ⟨y, hy⟩ := principalChartZeroFiberι_cover (fiberProduct i c) parameter
    (smoothChart i c) (smoothChart_parameter i c) z w (hw.trans hx)
  exact ⟨c, y, hy⟩

/-- At each prime of each actual smooth-sector chart the local equations of
the literal fibre satisfy strict normal crossings. -/
theorem smoothChart_strict_snc (i : Fin 10) (c : Fin 15) (p : Ideal (HypChartRing (F i c)))
    [p.IsPrime] : IsStrictNormalCrossingsAt (active c) (fun k => hypX k) p :=
  OriginalSectorCentralFiber.chart_strict_snc i c p

theorem exceptional_sector_strict_snc :
    E11UnitDescendedExceptionalStrictSNC ℂ OriginalExceptionalFinal.unit
      OriginalExceptionalFinal.coefficientHom := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  exact e11UnitDescendedExceptional_strictSNC ℂ OriginalExceptionalFinal.unit
    OriginalExceptionalFinal.coefficientHom

end OriginalFinalFiberCharts
end
end E11Paper1

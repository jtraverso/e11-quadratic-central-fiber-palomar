module

public import E11Paper1.OriginalSectorGraphIdentification

@[expose] public section

/-! Whole models for the remaining original smooth sectors, with the EXACT
fifteen frozen hypersurfaces as an open atlas. All chart maps are identified
over the original quadratic family and the literal root parameter. This is
the sector-model construction, not the later inter-sector gluing theorem. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorFinal

abbrev Model := OriginalSectorGlued.Model
abbrev parameter := OriginalSectorGlued.parameter
abbrev toOriginal := OriginalSectorGlued.toOriginal
abbrev toQuadraticChart := OriginalSectorGlued.toQuadraticChart
abbrev toGlobalQuadratic := OriginalSectorGlued.toGlobalQuadratic

def chartIso (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (OriginalSectorCharts.Ring i (OriginalSectorGraph.oldIndex c))) ≅
      Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)) :=
  Scheme.Spec.mapIso (OriginalSectorGraph.ringIso i c).toRingEquiv.toCommRingCatIso.op

def chart (i : Fin 10) (c : Fin 15) := (chartIso i c).hom ≫ OriginalSectorGlued.chart i c

instance (i : Fin 10) (c : Fin 15) : IsOpenImmersion (chart i c) := by
  unfold chart; infer_instance

theorem chart_cover (i : Fin 10) (z : Model i) : ∃ c y, chart i c y = z := by
  obtain ⟨c, y, hy⟩ := OriginalSectorGlued.chart_cover i z
  refine ⟨c, (chartIso i c).inv y, ?_⟩
  have hi : (chartIso i c).hom ((chartIso i c).inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [chart, Scheme.Hom.comp_apply, hi]
  exact hy

@[reassoc]
theorem chart_parameter (i : Fin 10) (c : Fin 15) :
    chart i c ≫ parameter i = OriginalSectorCharts.parameter i (OriginalSectorGraph.oldIndex c) := by
  rw [chart, Category.assoc, OriginalSectorGlued.chart_parameter]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGraph.ringIso i c).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (OriginalSectorGlued.root i c))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    ((OriginalSectorGlued.principal_naturality (OriginalSectorGraph.ringIso i c).toAlgHom
      (OriginalSectorGlued.root i c)).trans (congrArg (principalParameterHom (R := ℂ))
        (OriginalSectorGraph.ringIso_root i c)))

@[reassoc]
theorem chart_toOriginal (i : Fin 10) (c : Fin 15) :
    chart i c ≫ toOriginal i = OriginalSectorCharts.toOriginal i (OriginalSectorGraph.oldIndex c) := by
  change ((chartIso i c).hom ≫ OriginalSectorGlued.chart i c) ≫
    (OriginalSectorGlued.toRawOriginal i ≫ (originalPencilSmoothSpecIso i).hom) = _
  rw [Category.assoc, OriginalSectorGlued.chart_toRawOriginal_assoc]
  change Spec.map (CommRingCat.ofHom (OriginalSectorGraph.ringIso i c).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (OriginalSectorGlued.rawChartHom i c)) ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    OriginalSectorGraph.ringIso_pencil]
  rfl

@[reassoc]
theorem chart_toQuadraticChart (i : Fin 10) (c : Fin 15) : chart i c ≫ toQuadraticChart i =
    OriginalSectorCharts.toQuadraticChart i (OriginalSectorGraph.oldIndex c) := by
  apply pullback.hom_ext
  · rw [Category.assoc, OriginalSectorGlued.toQuadraticChart_fst, chart_toOriginal,
      OriginalSectorCharts.toQuadraticChart_fst]
  · rw [Category.assoc, OriginalSectorGlued.toQuadraticChart_snd, chart_parameter,
      OriginalSectorCharts.toQuadraticChart_snd]

@[reassoc]
theorem chart_toGlobalQuadratic (i : Fin 10) (c : Fin 15) : chart i c ≫ toGlobalQuadratic i =
    OriginalSectorCharts.toGlobalQuadratic i (OriginalSectorGraph.oldIndex c) := by
  change chart i c ≫ (toQuadraticChart i ≫ originalPencilGlobalQuadraticChartι i.succ) = _
  rw [← Category.assoc, chart_toQuadraticChart]
  rfl

abbrev ZeroFiber (i : Fin 10) : Scheme := pullback (parameter i) (polynomialZeroLocusι ℂ)

def fiberChart (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (OriginalSectorCharts.Ring i (OriginalSectorGraph.oldIndex c) ⧸
      Ideal.span {OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c)})) ⟶ ZeroFiber i :=
  principalChartZeroFiberι (OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c))
    (parameter i) (chart i c) (chart_parameter i c)

instance (i : Fin 10) (c : Fin 15) : IsOpenImmersion (fiberChart i c) := by
  exact principalChartZeroFiberι_isOpenImmersion
    (OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c))
    (parameter i) (chart i c) (chart_parameter i c)

def fiberChartIso (i : Fin 10) (c : Fin 15) :
    Spec (CommRingCat.of (OriginalSectorCharts.Ring i (OriginalSectorGraph.oldIndex c) ⧸
      Ideal.span {OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c)})) ≅
        pullback (chart i c) (pullback.fst (parameter i) (polynomialZeroLocusι ℂ)) :=
  (principalChartZeroFiberIso (OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c))
    (parameter i) (chart i c) (chart_parameter i c)).symm

theorem fiberChart_cover (i : Fin 10) (z : ZeroFiber i) : ∃ c y, fiberChart i c y = z := by
  obtain ⟨c, x, hx⟩ := chart_cover i (pullback.fst (parameter i) (polynomialZeroLocusι ℂ) z)
  obtain ⟨y, hy⟩ := principalChartZeroFiberι_cover
    (OriginalSectorCharts.s i (OriginalSectorGraph.oldIndex c))
    (parameter i) (chart i c) (chart_parameter i c) z x hx
  exact ⟨c, y, hy⟩

/-- The eight sectors other than the previously constructed sectors 1/4. -/
def additionalSector : Fin 8 → Fin 10 := ![1, 2, 4, 5, 6, 7, 8, 9]

theorem additionalSector_exhaustive (i : Fin 10) :
    i = 0 ∨ i = 3 ∨ ∃ k : Fin 8, i = additionalSector k := by
  revert i
  decide

/-- No model, gluing, comparison, or conclusion is a hypothesis. -/
def Identified (i : Fin 10) : Prop :=
    (∀ z : Model i, ∃ c y, chart i c y = z) ∧
    (∀ c, IsOpenImmersion (chart i c)) ∧
    (∀ c, chart i c ≫ toOriginal i =
      OriginalSectorCharts.toOriginal i (OriginalSectorGraph.oldIndex c)) ∧
    (∀ c, chart i c ≫ toGlobalQuadratic i =
      OriginalSectorCharts.toGlobalQuadratic i (OriginalSectorGraph.oldIndex c)) ∧
    (∀ c, chart i c ≫ parameter i =
      OriginalSectorCharts.parameter i (OriginalSectorGraph.oldIndex c)) ∧
    toOriginal i ≫ originalPencilChartToParameterSpec i.succ =
      parameter i ≫ bZeroIncidenceSquareParameter ∧
    (∀ z : ZeroFiber i, ∃ c y, fiberChart i c y = z)

theorem complete (i : Fin 10) : Identified i :=
  ⟨chart_cover i, fun _ => inferInstance, chart_toOriginal i, chart_toGlobalQuadratic i,
    chart_parameter i, OriginalSectorGlued.literal_square i, fiberChart_cover i⟩

theorem additional_complete (k : Fin 8) : Identified (additionalSector k) := complete (additionalSector k)

end OriginalSectorFinal
end
end E11Paper1

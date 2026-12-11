module

public import E11Paper1.OriginalExceptionalFinalModel
public import E11Paper1.OriginalSectorFinalModels
public import E11Paper1.BZeroSPQROriginalChartCoverage
public import E11Paper1.Chart4.BZeroSPQROriginalChartCoverage

@[expose] public section

/-! The actual indexed collection of final local models over the SAME
reduced ORIGINAL quadratic target cover. Its exceptional member is the
concrete descended unit model; sectors 1/4 retain their accepted Rees sources.
This supplies the inputs to subsequent inter-sector comparisons and gluing;
it does not assume or assert those later work packages. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalFinalSectors

structure SectorModel (i : OriginalReducedCoverIndex) where
  source : Scheme
  toTarget : source ⟶ OriginalReducedQuadraticChart i
  atlas : source.OpenCover
  affine : ∀ c, IsAffine (atlas.X c)

def exceptional : SectorModel none where
  source := OriginalExceptionalFinal.Model
  toTarget := OriginalExceptionalFinal.toReducedTarget
  atlas := OriginalExceptionalFinal.cover
  affine c := by
    change IsAffine (Spec _)
    exact isAffine_Spec _

def first : SectorModel (some 0) where
  source := SPQRRees.Model
  toTarget := SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 0).inv
  atlas := SPQRRees.affineOpenCover
  affine _ := inferInstance

def fourth : SectorModel (some 3) where
  source := Chart4.SPQRRees.Model
  toTarget := Chart4.SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 3).inv
  atlas := Chart4.SPQRRees.affineOpenCover
  affine _ := inferInstance

def graphCover (j : Fin 10) : (OriginalSectorFinal.Model j).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 15)
    (fun c => Spec (CommRingCat.of (OriginalSectorCharts.Ring j (OriginalSectorGraph.oldIndex c))))
    (OriginalSectorFinal.chart j) (OriginalSectorFinal.chart_cover j)

def generic (j : Fin 10) : SectorModel (some j) where
  source := OriginalSectorFinal.Model j
  toTarget := OriginalSectorFinal.toQuadraticChart j ≫ (originalReducedQuadraticSmoothIso j).inv
  atlas := graphCover j
  affine c := inferInstanceAs (IsAffine
    (Spec (CommRingCat.of (OriginalSectorCharts.Ring j (OriginalSectorGraph.oldIndex c)))))

def smooth : (j : Fin 10) → SectorModel (some j)
  | ⟨0, _⟩ => first
  | ⟨3, _⟩ => fourth
  | j => generic j

def member : (i : OriginalReducedCoverIndex) → SectorModel i
  | none => exceptional
  | some j => smooth j

abbrev Model (i : OriginalReducedCoverIndex) := (member i).source
abbrev atlas (i : OriginalReducedCoverIndex) := (member i).atlas

def toGlobalQuadratic (i : OriginalReducedCoverIndex) : Model i ⟶ OriginalPencilGlobalQuadraticFamily :=
  (member i).toTarget ≫ originalReducedQuadraticChartι i

def parameter (i : OriginalReducedCoverIndex) : Model i ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  toGlobalQuadratic i ≫ originalPencilGlobalQuadraticParameter

def toOriginal (i : OriginalReducedCoverIndex) : Model i ⟶ OriginalPencilGlobalFamily :=
  toGlobalQuadratic i ≫ originalPencilGlobalQuadraticProjection

theorem literal_square (i : OriginalReducedCoverIndex) :
    toOriginal i ≫ originalPencilGlobalFamilyParameter = parameter i ≫ bZeroIncidenceSquareParameter := by
  rw [toOriginal, Category.assoc, originalPencilGlobalQuadratic_literal_square, ← Category.assoc]
  rfl

theorem chart_cover (i : OriginalReducedCoverIndex) (z : Model i) :
    ∃ c y, (atlas i).f c y = z := (atlas i).exists_eq z

instance (i : OriginalReducedCoverIndex) (c : (atlas i).I₀) : IsAffine ((atlas i).X c) :=
  (member i).affine c

@[reassoc]
theorem smoothTarget_inv_chart (j : Fin 10) : (originalReducedQuadraticSmoothIso j).inv ≫
    originalReducedQuadraticChartι (some j) = originalPencilGlobalQuadraticChartι j.succ := by
  rw [← originalReducedQuadraticSmoothIso_chart, Iso.inv_hom_id_assoc]

/-- The exceptional member is the existing descended model on the actual coefficient localization. -/
def exceptionalIso : Model none ≅ OriginalExceptionalFinal.Model := Iso.refl _

theorem exceptional_target : (member none).toTarget =
    exceptionalIso.hom ≫ OriginalExceptionalFinal.toReducedTarget := by
  change OriginalExceptionalFinal.toReducedTarget = (𝟙 OriginalExceptionalFinal.Model) ≫
    OriginalExceptionalFinal.toReducedTarget
  exact (Category.id_comp _).symm

theorem exceptional_parameter : parameter none = OriginalExceptionalFinal.parameter :=
  OriginalExceptionalFinal.toGlobalQuadratic_parameter

theorem exceptional_toGlobal : toGlobalQuadratic none = OriginalExceptionalFinal.toGlobalQuadratic := rfl

def exceptionalAtlasIndex : (atlas none).I₀ ≃ Fin 16 := Equiv.refl _

theorem first_source : Model (some 0) = SPQRRees.Model := rfl
theorem fourth_source : Model (some 3) = Chart4.SPQRRees.Model := rfl

theorem remaining_source (j : Fin 10) (h0 : j ≠ 0) (h3 : j ≠ 3) :
    Model (some j) = OriginalSectorFinal.Model j := by
  fin_cases j <;> first | contradiction | rfl

theorem first_parameter : parameter (some 0) = SPQRRees.parameter := by
  change (SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 0).inv) ≫
    originalReducedQuadraticChartι (some 0) ≫ originalPencilGlobalQuadraticParameter = _
  rw [Category.assoc, smoothTarget_inv_chart_assoc,
    originalPencilGlobalQuadraticChartι_parameter, SPQRRees.toOriginalQuadraticChart_parameter]

theorem fourth_parameter : parameter (some 3) = Chart4.SPQRRees.parameter := by
  change (Chart4.SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 3).inv) ≫
    originalReducedQuadraticChartι (some 3) ≫ originalPencilGlobalQuadraticParameter = _
  have h := (smoothTarget_inv_chart_assoc (3 : Fin 10)
    originalPencilGlobalQuadraticParameter).trans
    (originalPencilGlobalQuadraticChartι_parameter (3 : Fin 10).succ)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => Chart4.SPQRRees.toOriginalQuadraticChart ≫ f) h).trans
      Chart4.SPQRRees.toOriginalQuadraticChart_parameter)

theorem generic_parameter (j : Fin 10) : (generic j).toTarget ≫
    originalReducedQuadraticChartι (some j) ≫ originalPencilGlobalQuadraticParameter =
      OriginalSectorFinal.parameter j := by
  change (OriginalSectorFinal.toQuadraticChart j ≫ (originalReducedQuadraticSmoothIso j).inv) ≫ _ = _
  rw [Category.assoc, smoothTarget_inv_chart_assoc, originalPencilGlobalQuadraticChartι_parameter]
  exact OriginalSectorGlued.toQuadraticChart_snd j

abbrev ZeroFiber (i : OriginalReducedCoverIndex) := pullback (parameter i) (polynomialZeroLocusι ℂ)

def zeroCover (i : OriginalReducedCoverIndex) : (ZeroFiber i).OpenCover :=
  (atlas i).pullback₂ (pullback.fst (parameter i) (polynomialZeroLocusι ℂ))

theorem zero_cover (i : OriginalReducedCoverIndex) (z : ZeroFiber i) :
    ∃ c y, (zeroCover i).f c y = z := (zeroCover i).exists_eq z

def exceptionalZeroIso : ZeroFiber none ≅ OriginalExceptionalFinal.ZeroFiber :=
  pullback.congrHom exceptional_parameter rfl

/-- Literal parameter-zero fibres, without taking their reductions. -/
@[reassoc]
theorem exceptionalZeroIso_projection : exceptionalZeroIso.hom ≫
    OriginalExceptionalFinal.fiberInclusion = pullback.fst (parameter none) (polynomialZeroLocusι ℂ) := by
  unfold exceptionalZeroIso OriginalExceptionalFinal.fiberInclusion
    e11UnitDescendedExceptionalCentralFiberι
  erw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]

theorem target_cover (z : OriginalPencilGlobalQuadraticFamily) :
    ∃ i y, originalReducedQuadraticChartι i y = z := originalReducedQuadratic_all_points z

/-- Concrete local models on the same original cover; no transition or global gluing hypothesis. -/
theorem complete :
    (∀ i (z : Model i), ∃ c y, (atlas i).f c y = z) ∧
    (∀ i c, IsAffine ((atlas i).X c)) ∧
    (∀ i, toOriginal i ≫ originalPencilGlobalFamilyParameter = parameter i ≫ bZeroIncidenceSquareParameter) ∧
    (∀ i (z : ZeroFiber i), ∃ c y, (zeroCover i).f c y = z) ∧
    parameter none = OriginalExceptionalFinal.parameter ∧
    Model (some 0) = SPQRRees.Model ∧ Model (some 3) = Chart4.SPQRRees.Model ∧
    (∀ z : OriginalPencilGlobalQuadraticFamily, ∃ i y, originalReducedQuadraticChartι i y = z) :=
  ⟨chart_cover, fun _ _ => inferInstance, literal_square, zero_cover,
    exceptional_parameter, first_source, fourth_source, target_cover⟩

end OriginalFinalSectors
end
end E11Paper1

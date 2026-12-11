module

public import E11Paper1.OriginalSectorPolynomialTable
public import E11Paper1.Chart4.BZeroSPQROriginalChartCoverage
public import E11Paper1.OriginalPencilGlobalQuadraticFamily
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

@[expose] public section

/-! Complete final models of original sectors 6 and 8 by equality of their
LITERAL sparse polynomials with sector 4. Sources are canonical pullbacks of
the existing independent final Rees model, not first incidence substitutes.
The six other remaining sectors are outside this module's conclusion. -/

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

namespace OriginalSectorTransport

abbrev Raw (B : MvPolynomial (Fin 4) ℂ) :=
  RawAffinePencilAlgebra (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ)) B

def rawParameter (B : MvPolynomial (Fin 4) ℂ) :
    Spec (CommRingCat.of (Raw B)) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp
    (Polynomial.mapRingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ))))

def rawIso (B C : MvPolynomial (Fin 4) ℂ) (h : B = C) :
    Spec (CommRingCat.of (Raw B)) ≅ Spec (CommRingCat.of (Raw C)) :=
  eqToIso (congrArg (fun D => Spec (CommRingCat.of (Raw D))) h)

theorem rawIso_parameter (B C : MvPolynomial (Fin 4) ℂ) (h : B = C) :
    (rawIso B C h).hom ≫ rawParameter C = rawParameter B := by
  subst C
  simp [rawIso]

def chartIso (k : Fin 2) : OriginalPencilSchemeChart (OriginalSectorTable.sector k).succ ≅
    OriginalPencilSchemeChart (3 : Fin 10).succ :=
  (originalPencilSmoothSpecIso (OriginalSectorTable.sector k)).symm ≪≫
    rawIso _ _ (OriginalSectorTable.sector_sparse_eq k) ≪≫ originalPencilSmoothSpecIso 3

@[reassoc]
theorem chartIso_parameter (k : Fin 2) :
    (chartIso k).hom ≫ originalPencilChartToParameterSpec (3 : Fin 10).succ =
      originalPencilChartToParameterSpec (OriginalSectorTable.sector k).succ := by
  apply (cancel_epi (originalPencilSmoothSpecIso (OriginalSectorTable.sector k)).hom).mp
  simp only [chartIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, originalPencilSmoothSpecIso_over_complex_parameter]
  exact rawIso_parameter _ _ _

/-- Base change of an actual parameter-preserving isomorphism. -/
def parameterPullbackIso {X Y S T : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ≅ Y) (h : e.hom ≫ g = f) (z : T ⟶ S) : pullback f z ≅ pullback g z where
  hom := pullback.lift (pullback.fst f z ≫ e.hom) (pullback.snd f z)
    (by rw [Category.assoc, h, pullback.condition])
  inv := pullback.lift (pullback.fst g z ≫ e.inv) (pullback.snd g z)
    (by rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [Category.assoc]

@[reassoc]
theorem parameterPullbackIso_fst {X Y S T : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ≅ Y) (h : e.hom ≫ g = f) (z : T ⟶ S) :
    (parameterPullbackIso f g e h z).hom ≫ pullback.fst g z = pullback.fst f z ≫ e.hom :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem parameterPullbackIso_snd {X Y S T : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
    (e : X ≅ Y) (h : e.hom ≫ g = f) (z : T ⟶ S) :
    (parameterPullbackIso f g e h z).hom ≫ pullback.snd g z = pullback.snd f z :=
  pullback.lift_snd _ _ _

def quadraticIso (k : Fin 2) : OriginalPencilGlobalQuadraticChart (OriginalSectorTable.sector k).succ ≅
    OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ :=
  parameterPullbackIso _ _ (chartIso k) (chartIso_parameter k) bZeroIncidenceSquareParameter

@[reassoc]
theorem quadraticIso_parameter (k : Fin 2) :
    (quadraticIso k).hom ≫ pullback.snd (originalPencilChartToParameterSpec (3 : Fin 10).succ)
      bZeroIncidenceSquareParameter =
    pullback.snd (originalPencilChartToParameterSpec (OriginalSectorTable.sector k).succ)
      bZeroIncidenceSquareParameter := parameterPullbackIso_snd _ _ _ _ _

abbrev Model (k : Fin 2) : Scheme :=
  pullback Chart4.SPQRRees.toOriginalQuadraticChart (quadraticIso k).hom

def toChart (k : Fin 2) : Model k ⟶
    OriginalPencilGlobalQuadraticChart (OriginalSectorTable.sector k).succ := pullback.snd _ _

def modelIso (k : Fin 2) : Model k ≅ Chart4.SPQRRees.Model := by
  letI := (IsPullback.of_hasPullback Chart4.SPQRRees.toOriginalQuadraticChart
    (quadraticIso k).hom).isIso_fst_of_isIso (quadraticIso k).isIso_hom
  exact asIso (pullback.fst Chart4.SPQRRees.toOriginalQuadraticChart (quadraticIso k).hom)

instance (k : Fin 2) : Surjective (toChart k) :=
  Chart4.SPQRRees.original_chart_baseChange_surjective (quadraticIso k).hom

def parameter (k : Fin 2) : Model k ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  toChart k ≫ pullback.snd
    (originalPencilChartToParameterSpec (OriginalSectorTable.sector k).succ) bZeroIncidenceSquareParameter

@[reassoc]
theorem modelIso_parameter (k : Fin 2) :
    (modelIso k).hom ≫ Chart4.SPQRRees.parameter = parameter k := by
  rw [← Chart4.SPQRRees.toOriginalQuadraticChart_parameter]
  change pullback.fst Chart4.SPQRRees.toOriginalQuadraticChart (quadraticIso k).hom ≫
    (Chart4.SPQRRees.toOriginalQuadraticChart ≫ _) = _
  rw [← Category.assoc]
  erw [pullback.condition (f := Chart4.SPQRRees.toOriginalQuadraticChart)
    (g := (quadraticIso k).hom), Category.assoc]
  change pullback.snd Chart4.SPQRRees.toOriginalQuadraticChart (quadraticIso k).hom ≫
    (quadraticIso k).hom ≫ pullback.snd (originalPencilChartToParameterSpec (3 : Fin 10).succ)
      bZeroIncidenceSquareParameter = parameter k
  rw [quadraticIso_parameter]
  rfl

@[reassoc]
theorem modelIso_inv_parameter (k : Fin 2) :
    (modelIso k).inv ≫ parameter k = Chart4.SPQRRees.parameter := by
  rw [← modelIso_parameter, Iso.inv_hom_id_assoc]

def toGlobal (k : Fin 2) : Model k ⟶ OriginalPencilGlobalFamily :=
  toChart k ≫ pullback.fst _ _ ≫ originalPencilGlobalFamilyChart (OriginalSectorTable.sector k).succ

theorem literal_square (k : Fin 2) : toGlobal k ≫ originalPencilGlobalFamilyParameter =
    parameter k ≫ bZeroIncidenceSquareParameter := by
  simp only [toGlobal, parameter, Category.assoc,
    originalPencilGlobalFamilyChart_over_complex_parameter, pullback.condition]

def chart (k : Fin 2) (c : Chart4.BZeroSPQRChart) := Chart4.SPQRRees.chart c ≫ (modelIso k).inv

instance (k : Fin 2) (c : Chart4.BZeroSPQRChart) : IsOpenImmersion (chart k c) := by
  unfold chart; infer_instance

theorem chart_cover (k : Fin 2) (z : Model k) : ∃ c y, chart k c y = z := by
  obtain ⟨c, y, hy⟩ := Chart4.SPQRRees.chart_cover ((modelIso k).hom z)
  refine ⟨c, y, ?_⟩
  rw [chart, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

@[reassoc]
theorem chart_parameter (k : Fin 2) (c : Chart4.BZeroSPQRChart) :
    chart k c ≫ parameter k = Spec.map (CommRingCat.ofHom
      (principalParameterHom (R := ℂ) (Chart4.bZeroSPQRFiberEq c))) := by
  rw [chart, Category.assoc, modelIso_inv_parameter]
  exact Chart4.SPQRRees.chart_parameter c

def structureMap (k : Fin 2) : Model k ⟶ Spec (CommRingCat.of ℂ) :=
  parameter k ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem smooth (k : Fin 2) : Smooth (structureMap k) := by
  letI : MorphismProperty.RespectsIso @Smooth.{0} := by
    rw [HasRingHomProperty.eq_affineLocally (@Smooth.{0}) (Q := @RingHom.Smooth)]
    exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso
  apply (MorphismProperty.cancel_left_of_respectsIso @Smooth.{0}
    (modelIso k).inv (structureMap k)).mp
  unfold structureMap
  rw [modelIso_inv_parameter_assoc]
  exact Chart4.SPQRRees.smooth

abbrev ZeroFiber (k : Fin 2) : Scheme := pullback (parameter k) (polynomialZeroLocusι ℂ)

def zeroIso (k : Fin 2) : ZeroFiber k ≅ Chart4.SPQRRees.ZeroFiber :=
  parameterPullbackIso _ _ (modelIso k) (modelIso_parameter k) (polynomialZeroLocusι ℂ)

def fiberChart (k : Fin 2) (c : Chart4.BZeroSPQRChart) :=
  Chart4.SPQRRees.fiberChart c ≫ (zeroIso k).inv

instance (k : Fin 2) (c : Chart4.BZeroSPQRChart) : IsOpenImmersion (fiberChart k c) := by
  unfold fiberChart; infer_instance

theorem fiberChart_cover (k : Fin 2) (z : ZeroFiber k) : ∃ c y, fiberChart k c y = z := by
  obtain ⟨c, y, hy⟩ := Chart4.SPQRRees.fiberChart_cover ((zeroIso k).hom z)
  refine ⟨c, y, ?_⟩
  rw [fiberChart, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

theorem complete (k : Fin 2) :
    Surjective (toChart k) ∧ Smooth (structureMap k) ∧
    (∀ z : Model k, ∃ c y, chart k c y = z) ∧
    (∀ z : ZeroFiber k, ∃ c y, fiberChart k c y = z) ∧
    toGlobal k ≫ originalPencilGlobalFamilyParameter = parameter k ≫ bZeroIncidenceSquareParameter :=
  ⟨inferInstance, smooth k, chart_cover k, fiberChart_cover k, literal_square k⟩

end OriginalSectorTransport
end
end E11Paper1

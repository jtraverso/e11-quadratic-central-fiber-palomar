module

public import E11Paper1.Chart4.OriginalPencilBZeroIncidence
public import E11Paper1.OriginalPencilBZeroIncidenceCharts

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
open CategoryTheory AlgebraicGeometry

/-! Actual affine incidence quotients for the SAME original pencil.
No identification with Rees/blowup charts, strict transforms or a covering
modification is asserted here. In particular, no division by x0 or B is used. -/

-- The incidence side type is the ORIGINAL `E11Paper1.BZeroIncidenceSide` (shared with the
-- generic family `opIncGlueData`), so that the chart-4 incidence data is literally
-- `opIncGlueData 3`.

abbrev BZeroIncidenceAmbient := MvPolynomial (Fin 6) ℂ

def bZeroIncidenceAmbientCoordinates : Fin 4 → BZeroIncidenceAmbient :=
  ![X 0, X 1, X 2, X 3]

def bZeroIncidenceAmbientSparse : BZeroIncidenceAmbient :=
  bZeroIncidenceSparse bZeroIncidenceAmbientCoordinates

/-- Coordinates 4 and 5 are the ORIGINAL parameter t and the incidence slope. -/
def bZeroIncidenceRelations (side : BZeroIncidenceSide) :
    Fin 2 → BZeroIncidenceAmbient :=
  match side with
  | .x0 => ![bZeroIncidenceAmbientSparse - X 0 * X 5,
      X 1 * X 2 * X 3 + X 4 * X 5]
  | .sparse => ![X 0 - bZeroIncidenceAmbientSparse * X 5,
      X 5 * X 1 * X 2 * X 3 + X 4]

def bZeroIncidenceIdeal (side : BZeroIncidenceSide) : Ideal BZeroIncidenceAmbient :=
  Ideal.span (Set.range (bZeroIncidenceRelations side))

abbrev BZeroIncidenceChartRing (side : BZeroIncidenceSide) :=
  BZeroIncidenceAmbient ⧸ bZeroIncidenceIdeal side

def bZeroIncidenceChartCoordinates (side : BZeroIncidenceSide) :
    Fin 4 → BZeroIncidenceChartRing side :=
  fun k => Ideal.Quotient.mk _ (bZeroIncidenceAmbientCoordinates k)

def bZeroIncidenceChartParameter (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing side := Ideal.Quotient.mk _ (X 4)

def bZeroIncidenceChartSlope (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing side := Ideal.Quotient.mk _ (X 5)

theorem bZeroIncidenceRelation_vanish (side : BZeroIncidenceSide) (k : Fin 2) :
    (Ideal.Quotient.mk _ (bZeroIncidenceRelations side k) :
      BZeroIncidenceChartRing side) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self k))

theorem bZeroIncidenceChart_sparse (side : BZeroIncidenceSide) :
    bZeroIncidenceSparse (bZeroIncidenceChartCoordinates side) =
      (Ideal.Quotient.mk _ bZeroIncidenceAmbientSparse :
        BZeroIncidenceChartRing side) := by
  exact (MvPolynomial.comp_aeval_apply
    bZeroIncidenceAmbientCoordinates
    (Ideal.Quotient.mkₐ ℂ (bZeroIncidenceIdeal side))
    (originalPencilSmoothSparsePolynomial 3)).symm

theorem bZeroX0Chart_relations :
    bZeroIncidenceSparse (bZeroIncidenceChartCoordinates .x0) -
        bZeroIncidenceChartCoordinates .x0 0 * bZeroIncidenceChartSlope .x0 = 0 ∧
      bZeroIncidenceChartCoordinates .x0 1 * bZeroIncidenceChartCoordinates .x0 2 *
        bZeroIncidenceChartCoordinates .x0 3 +
          bZeroIncidenceChartParameter .x0 * bZeroIncidenceChartSlope .x0 = 0 := by
  constructor
  · rw [bZeroIncidenceChart_sparse]
    simpa [bZeroIncidenceRelations, bZeroIncidenceChartCoordinates,
      bZeroIncidenceChartSlope, bZeroIncidenceAmbientCoordinates, map_sub, map_mul]
      using bZeroIncidenceRelation_vanish .x0 0
  · simpa [bZeroIncidenceRelations, bZeroIncidenceChartCoordinates,
      bZeroIncidenceChartParameter, bZeroIncidenceChartSlope,
      bZeroIncidenceAmbientCoordinates, map_add, map_mul]
      using bZeroIncidenceRelation_vanish .x0 1

theorem bZeroSparseChart_relations :
    bZeroIncidenceChartCoordinates .sparse 0 -
        bZeroIncidenceSparse (bZeroIncidenceChartCoordinates .sparse) *
          bZeroIncidenceChartSlope .sparse = 0 ∧
      bZeroIncidenceChartSlope .sparse * bZeroIncidenceChartCoordinates .sparse 1 *
        bZeroIncidenceChartCoordinates .sparse 2 * bZeroIncidenceChartCoordinates .sparse 3 +
          bZeroIncidenceChartParameter .sparse = 0 := by
  constructor
  · rw [bZeroIncidenceChart_sparse]
    simpa [bZeroIncidenceRelations, bZeroIncidenceChartCoordinates,
      bZeroIncidenceChartSlope, bZeroIncidenceAmbientCoordinates, map_sub, map_mul]
      using bZeroIncidenceRelation_vanish .sparse 0
  · simpa [bZeroIncidenceRelations, bZeroIncidenceChartCoordinates,
      bZeroIncidenceChartParameter, bZeroIncidenceChartSlope,
      bZeroIncidenceAmbientCoordinates, map_add, map_mul]
      using bZeroIncidenceRelation_vanish .sparse 1

theorem bZeroIncidenceChart_equation (side : BZeroIncidenceSide) :
    bZeroIncidenceChartCoordinates side 0 * bZeroIncidenceChartCoordinates side 1 *
      bZeroIncidenceChartCoordinates side 2 * bZeroIncidenceChartCoordinates side 3 +
        bZeroIncidenceChartParameter side *
          bZeroIncidenceSparse (bZeroIncidenceChartCoordinates side) = 0 :=
  match side with
  | .x0 => bZeroX0Incidence_equation
      (bZeroIncidenceChartCoordinates .x0) (bZeroIncidenceChartParameter .x0)
      (bZeroIncidenceChartSlope .x0) bZeroX0Chart_relations.1 bZeroX0Chart_relations.2
  | .sparse => bZeroBIncidence_equation
      (bZeroIncidenceChartCoordinates .sparse) (bZeroIncidenceChartParameter .sparse)
      (bZeroIncidenceChartSlope .sparse) bZeroSparseChart_relations.1
      bZeroSparseChart_relations.2

/-- Concrete maps: the incidence relations are PROVED in the target quotient. -/
def bZeroIncidenceChartPencilHom (side : BZeroIncidenceSide) :
    OriginalPencilSmoothChartAlgebra 3 →+* BZeroIncidenceChartRing side :=
  bZeroIncidencePencilHom (bZeroIncidenceChartCoordinates side)
    (bZeroIncidenceChartParameter side) (bZeroIncidenceChart_equation side)

theorem bZeroIncidenceChartPencilHom_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ Polynomial.X) =
      bZeroIncidenceChartParameter side := by
  exact bZeroIncidencePencilHom_parameter _ _ (bZeroIncidenceChart_equation side)

theorem bZeroIncidenceChartPencilHom_coefficient (side : BZeroIncidenceSide)
    (f : MvPolynomial (Fin 4) ℂ) :
    bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f)) =
      MvPolynomial.eval₂ (algebraMap ℂ (BZeroIncidenceChartRing side))
        (bZeroIncidenceChartCoordinates side) f := by
  exact bZeroIncidencePencilHom_coefficient _ _ (bZeroIncidenceChart_equation side) f

def bZeroIncidenceLiftCoordinates (h : ℂ) : Fin 6 → ℂ :=
  ![0, 0, bZeroRoot, 0, 0, h]

theorem bZeroIncidenceLift_sparse (h : ℂ) :
    MvPolynomial.eval (bZeroIncidenceLiftCoordinates h)
      bZeroIncidenceAmbientSparse = 0 := by
  simp [bZeroIncidenceAmbientSparse, bZeroIncidenceSparse_explicit,
    bZeroIncidenceAmbientCoordinates, bZeroIncidenceLiftCoordinates,
    bZeroRoot_pow_four]

/-- Each concrete chart has an entire family of lifts of the actual B-zero point. -/
def bZeroIncidenceChartPointHom (side : BZeroIncidenceSide) (h : ℂ) :
    BZeroIncidenceChartRing side →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (bZeroIncidenceLiftCoordinates h)) (by
    change bZeroIncidenceIdeal side ≤
      RingHom.ker (MvPolynomial.eval (bZeroIncidenceLiftCoordinates h))
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change MvPolynomial.eval (bZeroIncidenceLiftCoordinates h)
      (bZeroIncidenceRelations side k) = 0
    have hb := bZeroIncidenceLift_sparse h
    simp only [bZeroIncidenceLiftCoordinates] at hb
    cases side <;> fin_cases k <;>
      simp [bZeroIncidenceRelations, bZeroIncidenceLiftCoordinates, hb])

theorem bZeroIncidenceChartPointHom_coordinate (side : BZeroIncidenceSide)
    (h : ℂ) (k : Fin 4) :
    bZeroIncidenceChartPointHom side h (bZeroIncidenceChartCoordinates side k) =
      bZeroPoint k := by
  fin_cases k <;> simp [bZeroIncidenceChartPointHom, bZeroIncidenceChartCoordinates,
    bZeroIncidenceAmbientCoordinates, bZeroIncidenceLiftCoordinates, bZeroPoint]

theorem bZeroIncidenceChartPointHom_parameter (side : BZeroIncidenceSide) (h : ℂ) :
    bZeroIncidenceChartPointHom side h (bZeroIncidenceChartParameter side) = 0 := by
  simp [bZeroIncidenceChartPointHom, bZeroIncidenceChartParameter,
    bZeroIncidenceLiftCoordinates]

theorem bZeroIncidenceChartPointHom_slope (side : BZeroIncidenceSide) (h : ℂ) :
    bZeroIncidenceChartPointHom side h (bZeroIncidenceChartSlope side) = h := by
  simp [bZeroIncidenceChartPointHom, bZeroIncidenceChartSlope,
    bZeroIncidenceLiftCoordinates]

theorem bZeroIncidenceChart_nontrivial (side : BZeroIncidenceSide) :
    Nontrivial (BZeroIncidenceChartRing side) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have heq := congrArg (bZeroIncidenceChartPointHom side 0) h
  simp at heq


theorem bZeroIncidenceChartPencilHom_over_complex_parameter (side : BZeroIncidenceSide) :
    (bZeroIncidenceChartPencilHom side).comp (originalPencilSmoothToParameterHom 3) =
      polynomialParameterValueHom (algebraMap ℂ (BZeroIncidenceChartRing side))
        (bZeroIncidenceChartParameter side) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, originalPencilSmoothToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [bZeroIncidenceChartPencilHom_coefficient]
    simp [polynomialParameterValueHom]
  · simp only [RingHom.comp_apply, originalPencilSmoothToParameterHom,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
    rw [bZeroIncidenceChartPencilHom_parameter]
    simp [polynomialParameterValueHom]

def bZeroIncidenceChartToOriginalHom (side : BZeroIncidenceSide) :
    OriginalPencilChartAlgebra (3 : Fin 10).succ →+* BZeroIncidenceChartRing side :=
  (bZeroIncidenceChartPencilHom side).comp (originalPencilSmoothChartEquiv 3).toRingHom

theorem bZeroIncidenceChartToOriginalHom_over_complex_parameter
    (side : BZeroIncidenceSide) :
    (bZeroIncidenceChartToOriginalHom side).comp
        (originalPencilChartToParameterHom (3 : Fin 10).succ) =
      polynomialParameterValueHom (algebraMap ℂ (BZeroIncidenceChartRing side))
        (bZeroIncidenceChartParameter side) := by
  rw [bZeroIncidenceChartToOriginalHom, RingHom.comp_assoc,
    originalPencilSmoothChartEquiv_over_complex_parameter]
  exact bZeroIncidenceChartPencilHom_over_complex_parameter side

abbrev BZeroIncidenceChartScheme (side : BZeroIncidenceSide) :=
  Spec (CommRingCat.of (BZeroIncidenceChartRing side))

/-- Genuine affine-scheme maps, not assumed modification maps. -/
def bZeroIncidenceChartToOriginalScheme (side : BZeroIncidenceSide) :
    BZeroIncidenceChartScheme side ⟶ OriginalPencilSchemeChart (3 : Fin 10).succ :=
  Spec.map (CommRingCat.ofHom (bZeroIncidenceChartToOriginalHom side))

def bZeroIncidenceChartToGlobal (side : BZeroIncidenceSide) :
    BZeroIncidenceChartScheme side ⟶ OriginalPencilGlobalFamily :=
  bZeroIncidenceChartToOriginalScheme side ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ

theorem bZeroIncidenceChartToGlobal_over_complex_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceChartToGlobal side ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom
        (polynomialParameterValueHom (algebraMap ℂ (BZeroIncidenceChartRing side))
          (bZeroIncidenceChartParameter side))) := by
  rw [bZeroIncidenceChartToGlobal, Category.assoc,
    originalPencilGlobalFamilyChart_over_complex_parameter]
  change Spec.map (CommRingCat.ofHom (bZeroIncidenceChartToOriginalHom side)) ≫
    Spec.map (CommRingCat.ofHom (originalPencilChartToParameterHom (3 : Fin 10).succ)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact bZeroIncidenceChartToOriginalHom_over_complex_parameter side

theorem bZeroIncidenceChartPointHom_complex (side : BZeroIncidenceSide) (h : ℂ) :
    (bZeroIncidenceChartPointHom side h).comp
      (algebraMap ℂ (BZeroIncidenceChartRing side)) = RingHom.id ℂ := by
  apply RingHom.ext
  intro c
  change bZeroIncidenceChartPointHom side h
    (Ideal.Quotient.mk (bZeroIncidenceIdeal side) (MvPolynomial.C c)) = c
  simp [bZeroIncidenceChartPointHom]

theorem bZeroIncidenceChartPointHom_sourceCoefficient (side : BZeroIncidenceSide)
    (h : ℂ) (f : MvPolynomial (Fin 4) ℂ) :
    bZeroIncidenceChartPointHom side h
      (bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f))) =
        MvPolynomial.eval bZeroPoint f := by
  rw [bZeroIncidenceChartPencilHom_coefficient, MvPolynomial.eval₂_comp_left,
    bZeroIncidenceChartPointHom_complex]
  simp only [Function.comp_def, bZeroIncidenceChartPointHom_coordinate]
  rfl

theorem bZeroIncidenceChartPointHom_sourceEvaluation (side : BZeroIncidenceSide) (h : ℂ) :
    (bZeroIncidenceChartPointHom side h).comp
      ((bZeroIncidenceChartPencilHom side).comp
        (Ideal.Quotient.mk (Ideal.span {(rawAffinePencilPolynomial
          (∏ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ))
          (originalPencilSmoothSparsePolynomial 3))}))) = bZeroEval := by
  apply Polynomial.ringHom_ext
  · intro f
    simpa [RingHom.comp_apply, bZeroEval] using
      bZeroIncidenceChartPointHom_sourceCoefficient side h f
  · simp [RingHom.comp_apply, bZeroIncidenceChartPencilHom_parameter,
      bZeroIncidenceChartPointHom_parameter, bZeroEval]

theorem bZeroIncidenceChartPointHom_over_original (side : BZeroIncidenceSide) (h : ℂ) :
    (bZeroIncidenceChartPointHom side h).comp (bZeroIncidenceChartToOriginalHom side) =
      bZeroChartHom := by
  apply RingHom.ext
  intro x
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (originalPencilSmoothChartEquiv 3 x)
  change bZeroIncidenceChartPointHom side h
      (bZeroIncidenceChartPencilHom side (originalPencilSmoothChartEquiv 3 x)) = _
  unfold bZeroChartHom
  simp only [RingHom.comp_apply]
  have hf' := hf
  change Ideal.Quotient.mk _ f =
    (originalPencilSmoothChartEquiv 3).toRingEquiv.toRingHom x at hf'
  rw [← hf, ← hf', Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun (bZeroIncidenceChartPointHom_sourceEvaluation side h) f

def bZeroIncidenceChartPoint (side : BZeroIncidenceSide) (h : ℂ) :
    PrimeSpectrum (BZeroIncidenceChartRing side) :=
  ⟨RingHom.ker (bZeroIncidenceChartPointHom side h), RingHom.ker_isPrime _⟩

theorem bZeroIncidenceChartPoint_original (side : BZeroIncidenceSide) (h : ℂ) :
    PrimeSpectrum.comap (bZeroIncidenceChartToOriginalHom side)
      (bZeroIncidenceChartPoint side h) = bZeroChartPoint := by
  apply PrimeSpectrum.ext
  change RingHom.ker
    ((bZeroIncidenceChartPointHom side h).comp (bZeroIncidenceChartToOriginalHom side)) =
      RingHom.ker bZeroChartHom
  rw [bZeroIncidenceChartPointHom_over_original]

theorem bZeroIncidenceChartPoint_global (side : BZeroIncidenceSide) (h : ℂ) :
    bZeroIncidenceChartToGlobal side (bZeroIncidenceChartPoint side h) = bZeroGlobalPoint := by
  change originalPencilGlobalFamilyChart (3 : Fin 10).succ
    (PrimeSpectrum.comap (bZeroIncidenceChartToOriginalHom side)
      (bZeroIncidenceChartPoint side h)) = _
  rw [bZeroIncidenceChartPoint_original]
  rfl


/-- One consumer on the SAME concrete chart, without externally supplied relations. -/
theorem bZeroIncidenceCharts_consumer (side : BZeroIncidenceSide) :
    Nontrivial (BZeroIncidenceChartRing side) ∧
      bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ Polynomial.X) =
        bZeroIncidenceChartParameter side ∧
      (∀ f : MvPolynomial (Fin 4) ℂ,
        bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f)) =
          MvPolynomial.eval₂ (algebraMap ℂ (BZeroIncidenceChartRing side))
            (bZeroIncidenceChartCoordinates side) f) ∧
      bZeroIncidenceChartToGlobal side ≫ originalPencilGlobalFamilyParameter =
        Spec.map (CommRingCat.ofHom
          (polynomialParameterValueHom (algebraMap ℂ (BZeroIncidenceChartRing side))
            (bZeroIncidenceChartParameter side))) ∧
      ∀ h : ℂ, bZeroIncidenceChartToGlobal side (bZeroIncidenceChartPoint side h) =
        bZeroGlobalPoint :=
  ⟨bZeroIncidenceChart_nontrivial side, bZeroIncidenceChartPencilHom_parameter side,
    bZeroIncidenceChartPencilHom_coefficient side,
    bZeroIncidenceChartToGlobal_over_complex_parameter side,
    bZeroIncidenceChartPoint_global side⟩

end
end E11Paper1.Chart4


module

public import E11Paper1.Chart4.OriginalPencilBZeroIncidenceTransition
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-! Actual principal-open geometry of the two incidence quotients.
This does not identify them with blowup/strict-transform charts or establish
the global modified family, coverage, smoothness or SNC. -/

def bZeroIncidenceOverlapPencilHom (side : BZeroIncidenceSide) :
    OriginalPencilSmoothChartAlgebra 3 →+* BZeroIncidenceOverlapRing side :=
  (bZeroIncidenceOverlapMap side).comp (bZeroIncidenceChartPencilHom side)

theorem bZeroIncidenceOverlapPencilHom_coefficient (side : BZeroIncidenceSide)
    (f : MvPolynomial (Fin 4) ℂ) :
    bZeroIncidenceOverlapPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f)) =
      MvPolynomial.eval₂ (algebraMap ℂ (BZeroIncidenceOverlapRing side))
        (bZeroIncidenceOverlapCoordinates side) f := by
  change bZeroIncidenceOverlapMap side
    (bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f))) = _
  rw [bZeroIncidenceChartPencilHom_coefficient]
  exact MvPolynomial.comp_aeval_apply (bZeroIncidenceChartCoordinates side)
    (IsScalarTower.toAlgHom ℂ (BZeroIncidenceChartRing side)
      (BZeroIncidenceOverlapRing side)) f

theorem bZeroIncidenceOverlapPencilHom_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapPencilHom side (Ideal.Quotient.mk _ Polynomial.X) =
      bZeroIncidenceOverlapParameter side := by
  change bZeroIncidenceOverlapMap side
    (bZeroIncidenceChartPencilHom side (Ideal.Quotient.mk _ Polynomial.X)) = _
  rw [bZeroIncidenceChartPencilHom_parameter]
  rfl

theorem bZeroIncidenceOverlapTransition_complexHom (side : BZeroIncidenceSide) :
    (bZeroIncidenceOverlapTransition side).comp
      (algebraMap ℂ (BZeroIncidenceOverlapRing (bZeroIncidenceOpposite side))) =
        algebraMap ℂ (BZeroIncidenceOverlapRing side) := by
  exact RingHom.ext (bZeroIncidenceOverlapTransition_complex side)

theorem bZeroIncidenceOverlapTransition_over_pencil (side : BZeroIncidenceSide) :
    (bZeroIncidenceOverlapTransition side).comp
      (bZeroIncidenceOverlapPencilHom (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapPencilHom side := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro f
    change bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapPencilHom (bZeroIncidenceOpposite side)
        (Ideal.Quotient.mk _ (Polynomial.C f))) =
          bZeroIncidenceOverlapPencilHom side (Ideal.Quotient.mk _ (Polynomial.C f))
    rw [bZeroIncidenceOverlapPencilHom_coefficient, MvPolynomial.eval₂_comp_left,
      bZeroIncidenceOverlapTransition_complexHom, bZeroIncidenceOverlapPencilHom_coefficient]
    congr 1
    funext k
    exact bZeroIncidenceOverlapTransition_coordinate side k
  · change bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapPencilHom (bZeroIncidenceOpposite side)
        (Ideal.Quotient.mk _ Polynomial.X)) =
          bZeroIncidenceOverlapPencilHom side (Ideal.Quotient.mk _ Polynomial.X)
    rw [bZeroIncidenceOverlapPencilHom_parameter, bZeroIncidenceOverlapPencilHom_parameter,
      bZeroIncidenceOverlapTransition_parameter]

def bZeroIncidenceOverlapToOriginalHom (side : BZeroIncidenceSide) :
    OriginalPencilChartAlgebra (3 : Fin 10).succ →+* BZeroIncidenceOverlapRing side :=
  (bZeroIncidenceOverlapMap side).comp (bZeroIncidenceChartToOriginalHom side)

theorem bZeroIncidenceOverlapTransition_over_original (side : BZeroIncidenceSide) :
    (bZeroIncidenceOverlapTransition side).comp
      (bZeroIncidenceOverlapToOriginalHom (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapToOriginalHom side := by
  change (bZeroIncidenceOverlapTransition side).comp
      ((bZeroIncidenceOverlapPencilHom (bZeroIncidenceOpposite side)).comp
        (originalPencilSmoothChartEquiv 3).toRingHom) =
    (bZeroIncidenceOverlapPencilHom side).comp (originalPencilSmoothChartEquiv 3).toRingHom
  rw [← RingHom.comp_assoc, bZeroIncidenceOverlapTransition_over_pencil]

abbrev BZeroIncidenceOverlapScheme (side : BZeroIncidenceSide) :=
  Spec (CommRingCat.of (BZeroIncidenceOverlapRing side))

def bZeroIncidenceOverlapInclusion (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapScheme side ⟶ BZeroIncidenceChartScheme side :=
  Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapMap side))

instance bZeroIncidenceOverlapInclusion_isOpenImmersion (side : BZeroIncidenceSide) :
    IsOpenImmersion (bZeroIncidenceOverlapInclusion side) := by
  unfold bZeroIncidenceOverlapInclusion bZeroIncidenceOverlapMap
  infer_instance

theorem bZeroIncidenceOverlapInclusion_range (side : BZeroIncidenceSide) :
    Set.range (bZeroIncidenceOverlapInclusion side) =
      (PrimeSpectrum.basicOpen (bZeroIncidenceChartSlope side) :
        Set (PrimeSpectrum (BZeroIncidenceChartRing side))) := by
  exact PrimeSpectrum.localization_away_comap_range (BZeroIncidenceOverlapRing side)
    (bZeroIncidenceChartSlope side)

def bZeroIncidenceOverlapToGlobal (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapScheme side ⟶ OriginalPencilGlobalFamily :=
  bZeroIncidenceOverlapInclusion side ≫ bZeroIncidenceChartToGlobal side

theorem bZeroIncidenceOverlapToGlobal_eq (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapToGlobal side =
      Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapToOriginalHom side)) ≫
        originalPencilGlobalFamilyChart (3 : Fin 10).succ := by
  rw [bZeroIncidenceOverlapToGlobal, bZeroIncidenceChartToGlobal, ← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapMap side)) ≫
    Spec.map (CommRingCat.ofHom (bZeroIncidenceChartToOriginalHom side))) ≫ _ = _
  rw [← Spec.map_comp]
  rfl

def bZeroIncidenceOverlapSchemeTransition (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapScheme side ⟶
      BZeroIncidenceOverlapScheme (bZeroIncidenceOpposite side) :=
  Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapTransition side))

theorem bZeroIncidenceOverlapSchemeTransition_over_global (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapSchemeTransition side ≫
      bZeroIncidenceOverlapToGlobal (bZeroIncidenceOpposite side) =
        bZeroIncidenceOverlapToGlobal side := by
  rw [bZeroIncidenceOverlapToGlobal_eq, bZeroIncidenceOverlapToGlobal_eq,
    ← Category.assoc]
  unfold bZeroIncidenceOverlapSchemeTransition
  rw [← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  exact bZeroIncidenceOverlapTransition_over_original side

def bZeroIncidenceOverlapSchemeIso :
    BZeroIncidenceOverlapScheme .x0 ≅ BZeroIncidenceOverlapScheme .sparse :=
  Scheme.Spec.mapIso bZeroIncidenceOverlapEquiv.toCommRingCatIso.op

theorem bZeroIncidenceOverlapSchemeIso_hom :
    bZeroIncidenceOverlapSchemeIso.hom = bZeroIncidenceOverlapSchemeTransition .x0 := rfl

theorem bZeroIncidenceOverlapSchemeIso_inv :
    bZeroIncidenceOverlapSchemeIso.inv = bZeroIncidenceOverlapSchemeTransition .sparse := rfl

theorem bZeroIncidenceOverlapSchemeIso_over_global :
    bZeroIncidenceOverlapSchemeIso.hom ≫ bZeroIncidenceOverlapToGlobal .sparse =
      bZeroIncidenceOverlapToGlobal .x0 := by
  rw [bZeroIncidenceOverlapSchemeIso_hom]
  exact bZeroIncidenceOverlapSchemeTransition_over_global .x0

theorem bZeroIncidenceOverlapToGlobal_over_complex_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapToGlobal side ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapParameterHom side)) := by
  rw [bZeroIncidenceOverlapToGlobal, Category.assoc,
    bZeroIncidenceChartToGlobal_over_complex_parameter]
  unfold bZeroIncidenceOverlapInclusion
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      bZeroIncidenceOverlapParameterHom, polynomialParameterValueHom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (IsScalarTower.algebraMap_apply ℂ (BZeroIncidenceChartRing side)
      (BZeroIncidenceOverlapRing side) c).symm
  · simp [bZeroIncidenceOverlapParameterHom, polynomialParameterValueHom,
      bZeroIncidenceOverlapParameter, bZeroIncidenceOverlapMap]

/-- Slope ONE gives an actual point above B=0 in BOTH principal overlaps. -/
def bZeroIncidenceOverlapPointHom (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapRing side →+* ℂ :=
  IsLocalization.Away.lift (bZeroIncidenceChartSlope side)
    (g := bZeroIncidenceChartPointHom side 1) (by
      rw [bZeroIncidenceChartPointHom_slope]
      exact isUnit_one)

theorem bZeroIncidenceOverlapPointHom_comp (side : BZeroIncidenceSide) :
    (bZeroIncidenceOverlapPointHom side).comp (bZeroIncidenceOverlapMap side) =
      bZeroIncidenceChartPointHom side 1 := by
  simp [bZeroIncidenceOverlapPointHom, bZeroIncidenceOverlapMap]

theorem bZeroIncidenceOverlap_nontrivial (side : BZeroIncidenceSide) :
    Nontrivial (BZeroIncidenceOverlapRing side) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have heq := congrArg (bZeroIncidenceOverlapPointHom side) h
  simp at heq

def bZeroIncidenceOverlapPoint (side : BZeroIncidenceSide) :
    PrimeSpectrum (BZeroIncidenceOverlapRing side) :=
  ⟨RingHom.ker (bZeroIncidenceOverlapPointHom side), RingHom.ker_isPrime _⟩

theorem bZeroIncidenceOverlapPoint_chart (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapInclusion side (bZeroIncidenceOverlapPoint side) =
      bZeroIncidenceChartPoint side 1 := by
  apply PrimeSpectrum.ext
  change RingHom.ker
    ((bZeroIncidenceOverlapPointHom side).comp (bZeroIncidenceOverlapMap side)) =
      RingHom.ker (bZeroIncidenceChartPointHom side 1)
  rw [bZeroIncidenceOverlapPointHom_comp]

theorem bZeroIncidenceOverlapPoint_global (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapToGlobal side (bZeroIncidenceOverlapPoint side) =
      bZeroGlobalPoint := by
  exact (Scheme.Hom.comp_apply (bZeroIncidenceOverlapInclusion side)
    (bZeroIncidenceChartToGlobal side) (bZeroIncidenceOverlapPoint side)).trans
      ((congrArg (bZeroIncidenceChartToGlobal side) (bZeroIncidenceOverlapPoint_chart side)).trans
        (bZeroIncidenceChartPoint_global side 1))

theorem bZeroIncidenceOverlapGeometry_consumer :
    (∀ side, IsOpenImmersion (bZeroIncidenceOverlapInclusion side)) ∧
    (∀ side, Set.range (bZeroIncidenceOverlapInclusion side) =
      (PrimeSpectrum.basicOpen (bZeroIncidenceChartSlope side) :
        Set (PrimeSpectrum (BZeroIncidenceChartRing side)))) ∧
    bZeroIncidenceOverlapSchemeIso.hom ≫ bZeroIncidenceOverlapToGlobal .sparse =
      bZeroIncidenceOverlapToGlobal .x0 ∧
    (∀ side, bZeroIncidenceOverlapToGlobal side ≫ originalPencilGlobalFamilyParameter =
      Spec.map (CommRingCat.ofHom (bZeroIncidenceOverlapParameterHom side))) ∧
    (∀ side, Nontrivial (BZeroIncidenceOverlapRing side)) ∧
    ∀ side, bZeroIncidenceOverlapToGlobal side (bZeroIncidenceOverlapPoint side) =
      bZeroGlobalPoint :=
  ⟨fun _ => inferInstance, bZeroIncidenceOverlapInclusion_range,
    bZeroIncidenceOverlapSchemeIso_over_global,
    bZeroIncidenceOverlapToGlobal_over_complex_parameter,
    bZeroIncidenceOverlap_nontrivial, bZeroIncidenceOverlapPoint_global⟩

end
end E11Paper1.Chart4


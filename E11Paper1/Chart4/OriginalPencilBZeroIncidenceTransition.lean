module

public import E11Paper1.Chart4.OriginalPencilBZeroIncidenceCharts

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

abbrev bZeroIncidenceOpposite : BZeroIncidenceSide → BZeroIncidenceSide
  | .x0 => .sparse
  | .sparse => .x0

abbrev BZeroIncidenceOverlapRing (side : BZeroIncidenceSide) :=
  Localization.Away (bZeroIncidenceChartSlope side)

def bZeroIncidenceOverlapMap (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing side →+* BZeroIncidenceOverlapRing side :=
  algebraMap _ _

def bZeroIncidenceOverlapCoordinates (side : BZeroIncidenceSide) :
    Fin 4 → BZeroIncidenceOverlapRing side :=
  fun k => bZeroIncidenceOverlapMap side (bZeroIncidenceChartCoordinates side k)

def bZeroIncidenceOverlapParameter (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapRing side :=
  bZeroIncidenceOverlapMap side (bZeroIncidenceChartParameter side)

def bZeroIncidenceOverlapSlope (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapRing side :=
  bZeroIncidenceOverlapMap side (bZeroIncidenceChartSlope side)

def bZeroIncidenceOverlapInverse (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapRing side :=
  IsLocalization.Away.invSelf (bZeroIncidenceChartSlope side)

theorem bZeroIncidenceOverlap_inverse (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapSlope side * bZeroIncidenceOverlapInverse side = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem bZeroIncidenceOverlap_inverse_isUnit (side : BZeroIncidenceSide) :
    IsUnit (bZeroIncidenceOverlapInverse side) := by
  have h := bZeroIncidenceOverlap_inverse side
  exact isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one)

theorem bZeroIncidenceOverlap_sparse (side : BZeroIncidenceSide) :
    bZeroIncidenceSparse (bZeroIncidenceOverlapCoordinates side) =
      bZeroIncidenceOverlapMap side
        (bZeroIncidenceSparse (bZeroIncidenceChartCoordinates side)) := by
  exact (MvPolynomial.comp_aeval_apply (bZeroIncidenceChartCoordinates side)
    (IsScalarTower.toAlgHom ℂ (BZeroIncidenceChartRing side)
      (BZeroIncidenceOverlapRing side))
    (originalPencilSmoothSparsePolynomial 3)).symm

def bZeroIncidenceAmbientTransition (side : BZeroIncidenceSide) :
    BZeroIncidenceAmbient →+* BZeroIncidenceOverlapRing side :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (BZeroIncidenceOverlapRing side))
    ![bZeroIncidenceOverlapCoordinates side 0, bZeroIncidenceOverlapCoordinates side 1,
      bZeroIncidenceOverlapCoordinates side 2, bZeroIncidenceOverlapCoordinates side 3,
      bZeroIncidenceOverlapParameter side, bZeroIncidenceOverlapInverse side]

theorem bZeroIncidenceAmbientTransition_X (side : BZeroIncidenceSide) (k : Fin 6) :
    bZeroIncidenceAmbientTransition side (MvPolynomial.X k) =
      ![bZeroIncidenceOverlapCoordinates side 0, bZeroIncidenceOverlapCoordinates side 1,
        bZeroIncidenceOverlapCoordinates side 2, bZeroIncidenceOverlapCoordinates side 3,
        bZeroIncidenceOverlapParameter side, bZeroIncidenceOverlapInverse side] k := by
  simp [bZeroIncidenceAmbientTransition]

theorem bZeroIncidenceAmbientTransition_coordinate (side : BZeroIncidenceSide) (k : Fin 4) :
    bZeroIncidenceAmbientTransition side (bZeroIncidenceAmbientCoordinates k) =
      bZeroIncidenceOverlapCoordinates side k := by
  fin_cases k <;> simp [bZeroIncidenceAmbientTransition, bZeroIncidenceAmbientCoordinates]

theorem bZeroIncidenceAmbientTransition_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceAmbientTransition side (MvPolynomial.X 4) =
      bZeroIncidenceOverlapParameter side := by
  simp [bZeroIncidenceAmbientTransition]

theorem bZeroIncidenceAmbientTransition_slope (side : BZeroIncidenceSide) :
    bZeroIncidenceAmbientTransition side (MvPolynomial.X 5) =
      bZeroIncidenceOverlapInverse side := by
  simp [bZeroIncidenceAmbientTransition]

theorem bZeroIncidenceAmbientTransition_sparse (side : BZeroIncidenceSide) :
    bZeroIncidenceAmbientTransition side bZeroIncidenceAmbientSparse =
      bZeroIncidenceSparse (bZeroIncidenceOverlapCoordinates side) := by
  simp [bZeroIncidenceAmbientSparse, bZeroIncidenceSparse_explicit,
    bZeroIncidenceAmbientCoordinates, bZeroIncidenceAmbientTransition]

/-- Opposite-chart relations hold on the ACTUAL slope overlap, without inverting B or x0. -/
theorem bZeroIncidenceAmbientTransition_relations (side : BZeroIncidenceSide) :
    ∀ k : Fin 2, bZeroIncidenceAmbientTransition side
      (bZeroIncidenceRelations (bZeroIncidenceOpposite side) k) = 0 := by
  have hi := bZeroIncidenceOverlap_inverse side
  cases side
  · have hB := congrArg (bZeroIncidenceOverlapMap .x0) bZeroX0Chart_relations.1
    have hP := congrArg (bZeroIncidenceOverlapMap .x0) bZeroX0Chart_relations.2
    simp only [map_sub, map_mul, map_add, map_zero] at hB hP
    rw [← bZeroIncidenceOverlap_sparse] at hB
    change bZeroIncidenceSparse (bZeroIncidenceOverlapCoordinates .x0) -
      bZeroIncidenceOverlapCoordinates .x0 0 * bZeroIncidenceOverlapSlope .x0 = 0 at hB
    change bZeroIncidenceOverlapCoordinates .x0 1 * bZeroIncidenceOverlapCoordinates .x0 2 *
      bZeroIncidenceOverlapCoordinates .x0 3 +
        bZeroIncidenceOverlapParameter .x0 * bZeroIncidenceOverlapSlope .x0 = 0 at hP
    intro k
    fin_cases k
    · change bZeroIncidenceAmbientTransition .x0
        (bZeroIncidenceAmbientCoordinates 0 - bZeroIncidenceAmbientSparse * X 5) = 0
      simp only [map_sub, map_mul, bZeroIncidenceAmbientTransition_coordinate,
        bZeroIncidenceAmbientTransition_sparse, bZeroIncidenceAmbientTransition_slope]
      linear_combination -bZeroIncidenceOverlapInverse .x0 * hB -
        bZeroIncidenceOverlapCoordinates .x0 0 * hi
    · change bZeroIncidenceAmbientTransition .x0
        (X 5 * bZeroIncidenceAmbientCoordinates 1 * bZeroIncidenceAmbientCoordinates 2 *
          bZeroIncidenceAmbientCoordinates 3 + X 4) = 0
      simp only [map_add, map_mul, bZeroIncidenceAmbientTransition_coordinate,
        bZeroIncidenceAmbientTransition_slope, bZeroIncidenceAmbientTransition_parameter]
      linear_combination bZeroIncidenceOverlapInverse .x0 * hP -
        bZeroIncidenceOverlapParameter .x0 * hi
  · have hB := congrArg (bZeroIncidenceOverlapMap .sparse) bZeroSparseChart_relations.1
    have hP := congrArg (bZeroIncidenceOverlapMap .sparse) bZeroSparseChart_relations.2
    simp only [map_sub, map_mul, map_add, map_zero] at hB hP
    rw [← bZeroIncidenceOverlap_sparse] at hB
    change bZeroIncidenceOverlapCoordinates .sparse 0 -
      bZeroIncidenceSparse (bZeroIncidenceOverlapCoordinates .sparse) *
        bZeroIncidenceOverlapSlope .sparse = 0 at hB
    change bZeroIncidenceOverlapSlope .sparse * bZeroIncidenceOverlapCoordinates .sparse 1 *
      bZeroIncidenceOverlapCoordinates .sparse 2 * bZeroIncidenceOverlapCoordinates .sparse 3 +
        bZeroIncidenceOverlapParameter .sparse = 0 at hP
    intro k
    fin_cases k
    · change bZeroIncidenceAmbientTransition .sparse
        (bZeroIncidenceAmbientSparse - bZeroIncidenceAmbientCoordinates 0 * X 5) = 0
      simp only [map_sub, map_mul, bZeroIncidenceAmbientTransition_sparse,
        bZeroIncidenceAmbientTransition_coordinate, bZeroIncidenceAmbientTransition_slope]
      linear_combination -bZeroIncidenceOverlapInverse .sparse * hB -
        bZeroIncidenceSparse (bZeroIncidenceOverlapCoordinates .sparse) * hi
    · change bZeroIncidenceAmbientTransition .sparse
        (bZeroIncidenceAmbientCoordinates 1 * bZeroIncidenceAmbientCoordinates 2 *
          bZeroIncidenceAmbientCoordinates 3 + X 4 * X 5) = 0
      simp only [map_add, map_mul, bZeroIncidenceAmbientTransition_coordinate,
        bZeroIncidenceAmbientTransition_parameter, bZeroIncidenceAmbientTransition_slope]
      linear_combination bZeroIncidenceOverlapInverse .sparse * hP -
        (bZeroIncidenceOverlapCoordinates .sparse 1 * bZeroIncidenceOverlapCoordinates .sparse 2 *
          bZeroIncidenceOverlapCoordinates .sparse 3) * hi

def bZeroIncidenceOppositeChartHom (side : BZeroIncidenceSide) :
    BZeroIncidenceChartRing (bZeroIncidenceOpposite side) →+* BZeroIncidenceOverlapRing side :=
  Ideal.Quotient.lift _ (bZeroIncidenceAmbientTransition side) (by
    change bZeroIncidenceIdeal (bZeroIncidenceOpposite side) ≤
      RingHom.ker (bZeroIncidenceAmbientTransition side)
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact bZeroIncidenceAmbientTransition_relations side k)

theorem bZeroIncidenceOppositeChartHom_slope (side : BZeroIncidenceSide) :
    bZeroIncidenceOppositeChartHom side
      (bZeroIncidenceChartSlope (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapInverse side := by
  exact bZeroIncidenceAmbientTransition_slope side

def bZeroIncidenceOverlapTransition (side : BZeroIncidenceSide) :
    BZeroIncidenceOverlapRing (bZeroIncidenceOpposite side) →+*
      BZeroIncidenceOverlapRing side :=
  IsLocalization.Away.lift (bZeroIncidenceChartSlope (bZeroIncidenceOpposite side))
    (g := bZeroIncidenceOppositeChartHom side) (by
      rw [bZeroIncidenceOppositeChartHom_slope]
      exact bZeroIncidenceOverlap_inverse_isUnit side)

theorem bZeroIncidenceOverlapTransition_algebraMap (side : BZeroIncidenceSide)
    (q : BZeroIncidenceChartRing (bZeroIncidenceOpposite side)) :
    bZeroIncidenceOverlapTransition side
      (algebraMap _ (BZeroIncidenceOverlapRing (bZeroIncidenceOpposite side)) q) =
        bZeroIncidenceOppositeChartHom side q :=
  IsLocalization.Away.lift_eq _ _ _

theorem bZeroIncidenceOverlapTransition_coordinate (side : BZeroIncidenceSide) (k : Fin 4) :
    bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapCoordinates (bZeroIncidenceOpposite side) k) =
        bZeroIncidenceOverlapCoordinates side k := by
  rw [bZeroIncidenceOverlapCoordinates, bZeroIncidenceOverlapMap,
    bZeroIncidenceOverlapTransition_algebraMap]
  simp [bZeroIncidenceOppositeChartHom, bZeroIncidenceChartCoordinates,
    bZeroIncidenceAmbientTransition_coordinate]

theorem bZeroIncidenceOverlapTransition_parameter (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapParameter (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapParameter side := by
  rw [bZeroIncidenceOverlapParameter, bZeroIncidenceOverlapMap,
    bZeroIncidenceOverlapTransition_algebraMap]
  simp [bZeroIncidenceOppositeChartHom, bZeroIncidenceChartParameter,
    bZeroIncidenceAmbientTransition_parameter]

theorem bZeroIncidenceOverlapTransition_slope (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapSlope (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapInverse side := by
  rw [bZeroIncidenceOverlapSlope, bZeroIncidenceOverlapMap,
    bZeroIncidenceOverlapTransition_algebraMap]
  exact bZeroIncidenceOppositeChartHom_slope side

theorem bZeroIncidenceOverlapTransition_inverse (side : BZeroIncidenceSide) :
    bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapInverse (bZeroIncidenceOpposite side)) =
        bZeroIncidenceOverlapSlope side := by
  have h := congrArg (bZeroIncidenceOverlapTransition side)
    (bZeroIncidenceOverlap_inverse (bZeroIncidenceOpposite side))
  rw [map_mul, map_one, bZeroIncidenceOverlapTransition_slope] at h
  have hi := bZeroIncidenceOverlap_inverse side
  linear_combination bZeroIncidenceOverlapSlope side * h -
    bZeroIncidenceOverlapTransition side
      (bZeroIncidenceOverlapInverse (bZeroIncidenceOpposite side)) * hi


theorem bZeroIncidenceOverlapTransition_complex (side : BZeroIncidenceSide) (c : ℂ) :
    bZeroIncidenceOverlapTransition side
      (algebraMap ℂ (BZeroIncidenceOverlapRing (bZeroIncidenceOpposite side)) c) =
        algebraMap ℂ (BZeroIncidenceOverlapRing side) c := by
  change bZeroIncidenceOverlapTransition side
    (algebraMap (BZeroIncidenceChartRing (bZeroIncidenceOpposite side))
      (BZeroIncidenceOverlapRing (bZeroIncidenceOpposite side))
      (Ideal.Quotient.mk (bZeroIncidenceIdeal (bZeroIncidenceOpposite side))
        (MvPolynomial.C c))) = _
  rw [bZeroIncidenceOverlapTransition_algebraMap]
  simp [bZeroIncidenceOppositeChartHom, bZeroIncidenceAmbientTransition]

theorem bZeroIncidenceOverlapTransition_x0_comp_sparse :
    (bZeroIncidenceOverlapTransition .x0).comp (bZeroIncidenceOverlapTransition .sparse) =
      RingHom.id (BZeroIncidenceOverlapRing .x0) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (bZeroIncidenceChartSlope .x0))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change bZeroIncidenceOverlapTransition .x0
      (bZeroIncidenceOverlapTransition .sparse (algebraMap ℂ (BZeroIncidenceOverlapRing .x0) c)) =
        algebraMap ℂ (BZeroIncidenceOverlapRing .x0) c
    rw [bZeroIncidenceOverlapTransition_complex, bZeroIncidenceOverlapTransition_complex]
  · intro k
    fin_cases k
    all_goals simp only [RingHom.comp_apply, RingHom.id_apply]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapCoordinates .x0 0)) = bZeroIncidenceOverlapCoordinates .x0 0
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapCoordinates .x0 1)) = bZeroIncidenceOverlapCoordinates .x0 1
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapCoordinates .x0 2)) = bZeroIncidenceOverlapCoordinates .x0 2
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapCoordinates .x0 3)) = bZeroIncidenceOverlapCoordinates .x0 3
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapParameter .x0)) = bZeroIncidenceOverlapParameter .x0
      rw [bZeroIncidenceOverlapTransition_parameter, bZeroIncidenceOverlapTransition_parameter]
    · change bZeroIncidenceOverlapTransition .x0
        (bZeroIncidenceOverlapTransition .sparse (bZeroIncidenceOverlapSlope .x0)) = bZeroIncidenceOverlapSlope .x0
      rw [bZeroIncidenceOverlapTransition_slope, bZeroIncidenceOverlapTransition_inverse]

theorem bZeroIncidenceOverlapTransition_sparse_comp_x0 :
    (bZeroIncidenceOverlapTransition .sparse).comp (bZeroIncidenceOverlapTransition .x0) =
      RingHom.id (BZeroIncidenceOverlapRing .sparse) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (bZeroIncidenceChartSlope .sparse))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change bZeroIncidenceOverlapTransition .sparse
      (bZeroIncidenceOverlapTransition .x0
        (algebraMap ℂ (BZeroIncidenceOverlapRing .sparse) c)) =
          algebraMap ℂ (BZeroIncidenceOverlapRing .sparse) c
    rw [bZeroIncidenceOverlapTransition_complex, bZeroIncidenceOverlapTransition_complex]
  · intro k
    fin_cases k
    all_goals simp only [RingHom.comp_apply, RingHom.id_apply]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapCoordinates .sparse 0)) = bZeroIncidenceOverlapCoordinates .sparse 0
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapCoordinates .sparse 1)) = bZeroIncidenceOverlapCoordinates .sparse 1
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapCoordinates .sparse 2)) = bZeroIncidenceOverlapCoordinates .sparse 2
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapCoordinates .sparse 3)) = bZeroIncidenceOverlapCoordinates .sparse 3
      rw [bZeroIncidenceOverlapTransition_coordinate, bZeroIncidenceOverlapTransition_coordinate]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapParameter .sparse)) = bZeroIncidenceOverlapParameter .sparse
      rw [bZeroIncidenceOverlapTransition_parameter, bZeroIncidenceOverlapTransition_parameter]
    · change bZeroIncidenceOverlapTransition .sparse
        (bZeroIncidenceOverlapTransition .x0 (bZeroIncidenceOverlapSlope .sparse)) = bZeroIncidenceOverlapSlope .sparse
      rw [bZeroIncidenceOverlapTransition_slope, bZeroIncidenceOverlapTransition_inverse]

/-- Reciprocal slope transition on the two actual principal overlaps. -/
def bZeroIncidenceOverlapEquiv :
    BZeroIncidenceOverlapRing .sparse ≃+* BZeroIncidenceOverlapRing .x0 :=
  RingEquiv.ofRingHom (bZeroIncidenceOverlapTransition .x0)
    (bZeroIncidenceOverlapTransition .sparse)
    bZeroIncidenceOverlapTransition_x0_comp_sparse
    bZeroIncidenceOverlapTransition_sparse_comp_x0

def bZeroIncidenceOverlapParameterHom (side : BZeroIncidenceSide) :
    Polynomial ℂ →+* BZeroIncidenceOverlapRing side :=
  polynomialParameterValueHom (algebraMap ℂ (BZeroIncidenceOverlapRing side))
    (bZeroIncidenceOverlapParameter side)

theorem bZeroIncidenceOverlapEquiv_over_complex_parameter :
    bZeroIncidenceOverlapEquiv.toRingHom.comp
      (bZeroIncidenceOverlapParameterHom .sparse) =
        bZeroIncidenceOverlapParameterHom .x0 := by
  apply Polynomial.ringHom_ext
  · intro c
    simpa [bZeroIncidenceOverlapParameterHom, polynomialParameterValueHom,
      RingHom.comp_apply, bZeroIncidenceOverlapEquiv] using
      bZeroIncidenceOverlapTransition_complex .x0 c
  · simpa [bZeroIncidenceOverlapParameterHom, polynomialParameterValueHom,
      RingHom.comp_apply, bZeroIncidenceOverlapEquiv] using
      bZeroIncidenceOverlapTransition_parameter .x0

theorem bZeroIncidenceOverlap_consumer :
    (∀ k : Fin 4, bZeroIncidenceOverlapEquiv (bZeroIncidenceOverlapCoordinates .sparse k) =
      bZeroIncidenceOverlapCoordinates .x0 k) ∧
    bZeroIncidenceOverlapEquiv (bZeroIncidenceOverlapSlope .sparse) =
      bZeroIncidenceOverlapInverse .x0 ∧
    bZeroIncidenceOverlapEquiv.toRingHom.comp (bZeroIncidenceOverlapParameterHom .sparse) =
      bZeroIncidenceOverlapParameterHom .x0 :=
  ⟨bZeroIncidenceOverlapTransition_coordinate .x0,
    bZeroIncidenceOverlapTransition_slope .x0,
    bZeroIncidenceOverlapEquiv_over_complex_parameter⟩

end
end E11Paper1.Chart4


module

public import E11Paper1.E11ToricCharacterGluing
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R]

/-- Character multiplication scales a coordinate by an actual coefficient unit. -/
def e11AffineChartCoordinateCharacterUnit (i : E11AffineChartIndex) (w : Rˣ) (k : Fin 4) :
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))ˣ :=
  Units.map ((unimodularAffineToricCoordinateRingEquiv R _ _).symm.toRingHom.comp
    MvPolynomial.C).toMonoidHom (w ^ e11ChartExponentCharacterDegree i (Finsupp.single k 1))

theorem e11ChartCharacterTwist_coordinate (i : E11AffineChartIndex) (w : Rˣ) (k : Fin 4) :
    e11ChartCharacterTwist R i w (e11AffineChartCoordinate R i k) =
      (e11AffineChartCoordinateCharacterUnit R i w k : _) * e11AffineChartCoordinate R i k := by
  unfold e11AffineChartCoordinate
  rw [show (MvPolynomial.X k : MvPolynomial (Fin 4) R) =
    MvPolynomial.monomial (Finsupp.single k 1) 1 from rfl, e11ChartCharacterTwist_monomial]
  change (unimodularAffineToricCoordinateRingEquiv R _ _).symm
      (MvPolynomial.monomial (Finsupp.single k 1)
        (1 * (w ^ e11ChartExponentCharacterDegree i (Finsupp.single k 1) : Rˣ))) =
    (unimodularAffineToricCoordinateRingEquiv R _ _).symm
      (MvPolynomial.C (w ^ e11ChartExponentCharacterDegree i (Finsupp.single k 1) : Rˣ)) *
    (unimodularAffineToricCoordinateRingEquiv R _ _).symm
      (MvPolynomial.monomial (Finsupp.single k 1) 1)
  rw [← map_mul, MvPolynomial.C_mul_monomial, one_mul, mul_one]

/-- Ideal of a labelled coordinate divisor, not only the full product boundary. -/
def e11AffineChartCoordinateComponentIdeal (i : E11AffineChartIndex) (k : Fin 4) :
    Ideal (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :=
  Ideal.span {e11AffineChartCoordinate R i k}

/-- Every individual coordinate divisor is fixed; no permutation of labels
is allowed by this conclusion. -/
theorem e11ChartCharacterTwist_componentIdeal (i : E11AffineChartIndex) (w : Rˣ) (k : Fin 4) :
    Ideal.map (e11ChartCharacterTwist R i w).toRingHom
      (e11AffineChartCoordinateComponentIdeal R i k) =
        e11AffineChartCoordinateComponentIdeal R i k := by
  unfold e11AffineChartCoordinateComponentIdeal
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {e11ChartCharacterTwist R i w (e11AffineChartCoordinate R i k)} = _
  rw [e11ChartCharacterTwist_coordinate]
  exact Ideal.span_singleton_mul_left_unit
    (e11AffineChartCoordinateCharacterUnit R i w k).isUnit _

/-- Ideal of the intersection of a chosen collection of coordinate divisors. -/
def e11AffineChartCoordinateStratumIdeal (i : E11AffineChartIndex) (T : Finset (Fin 4)) :
    Ideal (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :=
  ⨆ k ∈ T, e11AffineChartCoordinateComponentIdeal R i k

theorem e11ChartCharacterTwist_stratumIdeal (i : E11AffineChartIndex) (w : Rˣ)
    (T : Finset (Fin 4)) :
    Ideal.map (e11ChartCharacterTwist R i w).toRingHom
      (e11AffineChartCoordinateStratumIdeal R i T) =
        e11AffineChartCoordinateStratumIdeal R i T := by
  simp only [e11AffineChartCoordinateStratumIdeal, Ideal.map_iSup,
    e11ChartCharacterTwist_componentIdeal]

end
end E11Paper1

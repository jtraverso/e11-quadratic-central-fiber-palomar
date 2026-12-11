module

public import E11Paper1.Chart4.OriginalPencilBZeroIncidenceCharts
public import E11Paper1.Chart4.OriginalPencilBZeroTransversality
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

namespace E11Paper1.Chart4.BZeroSaturationTask
noncomputable section
open MvPolynomial Polynomial

abbrev Source := OriginalPencilSmoothChartAlgebra 3

def sourceCoordinate (k : Fin 4) : Source :=
  Ideal.Quotient.mk _ (Polynomial.C (MvPolynomial.X k))

def sourceSparse : Source :=
  Ideal.Quotient.mk _ (Polynomial.C (originalPencilSmoothSparsePolynomial 3))

def sourceParameter : Source := Ideal.Quotient.mk _ Polynomial.X

def ambientDenominator (side : BZeroIncidenceSide) : BZeroIncidenceAmbient :=
  match side with
  | .x0 => MvPolynomial.X 0
  | .sparse => bZeroIncidenceAmbientSparse

def chartDenominator (side : BZeroIncidenceSide) : BZeroIncidenceChartRing side :=
  Ideal.Quotient.mk _ (ambientDenominator side)

def sourceDenominator (side : BZeroIncidenceSide) : Source :=
  match side with
  | .x0 => sourceCoordinate 0
  | .sparse => sourceSparse

def sourceNumerator (side : BZeroIncidenceSide) : Source :=
  match side with
  | .x0 => sourceSparse
  | .sparse => sourceCoordinate 0

abbrev GraphAmbient (side : BZeroIncidenceSide) :=
  Localization.Away (sourceDenominator side)

def graphCoordinate (side : BZeroIncidenceSide) (k : Fin 4) : GraphAmbient side :=
  algebraMap Source (GraphAmbient side) (sourceCoordinate k)

def graphParameter (side : BZeroIncidenceSide) : GraphAmbient side :=
  algebraMap Source (GraphAmbient side) sourceParameter

def graphSlope (side : BZeroIncidenceSide) : GraphAmbient side :=
  algebraMap Source (GraphAmbient side) (sourceNumerator side) *
    IsLocalization.Away.invSelf (sourceDenominator side)

/-- The fixed actual ratio subalgebra in the localized ORIGINAL pencil,
generated over C by the four original coordinates, original t, and B/x0
(respectively x0/B). It is NOT the whole localization. -/
def GraphRing (side : BZeroIncidenceSide) : Subalgebra ℂ (GraphAmbient side) :=
  Algebra.adjoin ℂ (Set.range (graphCoordinate side) ∪
    {graphParameter side, graphSlope side})

/-- Cancellation in the UNLOCALIZED concrete incidence quotient. -/
def RegularGoal (side : BZeroIncidenceSide) : Prop :=
  ∀ y : BZeroIncidenceChartRing side, chartDenominator side * y = 0 → y = 0

/-- Saturation of the precise TWO-generator incidence ideal, for every power. -/
def SaturationGoal (side : BZeroIncidenceSide) : Prop :=
  ∀ (n : ℕ) (f : BZeroIncidenceAmbient),
    ambientDenominator side ^ n * f ∈ bZeroIncidenceIdeal side →
      f ∈ bZeroIncidenceIdeal side

/-- A full concrete identification with the actual ratio-chart ring,
including its exact kernel. Do not postulate this structure as a hypothesis. -/
structure ChartGraphPresentation (side : BZeroIncidenceSide) where
  ambientMap : BZeroIncidenceAmbient →+* GraphAmbient side
  on_scalars : ∀ c : ℂ,
    ambientMap (MvPolynomial.C c) = algebraMap ℂ (GraphAmbient side) c
  on_coordinates : ∀ k : Fin 4,
    ambientMap (bZeroIncidenceAmbientCoordinates k) = graphCoordinate side k
  on_parameter : ambientMap (MvPolynomial.X 4) = graphParameter side
  on_slope : ambientMap (MvPolynomial.X 5) = graphSlope side
  kernel_eq : RingHom.ker ambientMap = bZeroIncidenceIdeal side
  equiv : BZeroIncidenceChartRing side ≃+* GraphRing side
  equiv_mk : ∀ f : BZeroIncidenceAmbient,
    (equiv (Ideal.Quotient.mk _ f) : GraphAmbient side) = ambientMap f

def GraphGoal (side : BZeroIncidenceSide) : Prop :=
  Nonempty (ChartGraphPresentation side)

def CompleteGate : Prop :=
  (∀ side : BZeroIncidenceSide, RegularGoal side) ∧
    (∀ side : BZeroIncidenceSide, SaturationGoal side) ∧
    (∀ side : BZeroIncidenceSide, GraphGoal side)

#check RegularGoal
#check SaturationGoal
#check GraphGoal
#check CompleteGate
end
end E11Paper1.Chart4.BZeroSaturationTask


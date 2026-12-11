module

public import E11Paper1.E11DescendedCoordinateRegularSequences
public import E11Paper1.E11DescendedExceptionalSmoothness
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.KrullDimension.Regular

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] [IsNoetherianRing K] [Invertible (2 : K)]
  {B : Type} [CommRing B] [Invertible (2 : B)] (u : Bˣ)
  (φ : E11EvenBaseAlgebra K →+* B) [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedExceptionalCoordinateRing_noetherian (i : Fin 16) :
    IsNoetherianRing (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) := by
  letI := e11UnitDescendedExceptionalChartGroundMap_smooth K u φ i
  have hn := LocallyOfFiniteType.isLocallyNoetherian
    (e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ)
  exact isLocallyNoetherian_Spec.mp hn

/-- The local quotient has EXACTLY one dimension drop per distinct equation.
Both rings are the actual descended chart localized at a point of the actual
stratum. This is not a dimension assigned to an abstract numeric model. -/
theorem e11UnitDescendedExceptionalCoordinateStratum_local_dimension_drop
    (i : Fin 16) (ks : List (Fin 4)) (hks : ks.Nodup)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime]
    (hp : e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i ks.toFinset ≤ p) :
    ringKrullDim ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i ks.toFinset)) +
      ks.length = ringKrullDim (Localization.AtPrime p) := by
  letI := e11UnitDescendedExceptionalCoordinateRing_noetherian K u φ i
  have hr := e11UnitDescendedExceptionalCoordinateGenerators_regular_atPrime K u φ i ks hks p hp
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
  rw [← Ideal.map_ofList, ← e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList] at hd
  simpa only [List.length_map] using hd

end
end E11Paper1

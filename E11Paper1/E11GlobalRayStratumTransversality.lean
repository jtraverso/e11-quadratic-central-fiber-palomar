module

public import E11Paper1.E11DescendedCoordinateCodimension
public import E11Paper1.E11GlobalRayStratumIdeals
public import E11Paper1.E11DescendedCartierComponentAtlas

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem e11ChartRayStratumCoordinateLabels_card (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    (e11ChartRayStratumCoordinateLabels i S).card = S.card := by
  have hc := Finset.card_image_of_injective (e11ChartRayStratumCoordinateLabels i S)
    (e11AffineChartGlobalCell_injective (e11ExceptionalChartIndex i))
  rw [e11ChartRayStratumCoordinateLabels_image i S hS] at hc
  exact hc.symm

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

theorem e11UnitDescendedChartRayStratumIdeal_eq_ofList
    (i : Fin 16) (rs : List RefinedRay) :
    e11UnitDescendedChartRayStratumIdeal K u φ i rs.toFinset =
      Ideal.ofList (rs.map (e11UnitDescendedChartRayComponentGenerator K u φ i)) := by
  rw [ideal_ofList_map_eq_finset_sup]
  unfold e11UnitDescendedChartRayStratumIdeal
  apply congrArg rs.toFinset.sup
  funext r
  exact e11UnitDescendedChartRayComponentIdeal_span K u φ i r

omit [Invertible (2 : B)] in
theorem e11UnitDescendedChartRayStratum_labels_present_atPrime
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)) := by
  intro r hr
  by_contra hnot
  have ht := e11UnitDescendedChartRayStratumIdeal_absent K u φ i S r hr hnot
  rw [ht] at hp
  exact (Ideal.IsPrime.ne_top (inferInstance : p.IsPrime)) (top_le_iff.mp hp)

/-- Connect the real GLOBAL ideal-sheaf intersection to the list of literal
equations on its chart. Present labels are selected by the cell, not by
matching coordinate indices across different charts. -/
theorem e11UnitDescendedGlobalRayStratum_chart_equations
    (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    (e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
    specIdealSheafOfIdeal (Ideal.ofList
      ((e11ChartRayStratumCoordinateLabels i S).toList.map
        (e11UnitDescendedExceptionalCoordinateGenerator K u φ i))) := by
  have hI := e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList
    K u φ i (e11ChartRayStratumCoordinateLabels i S).toList
  rw [Finset.toList_toFinset] at hI
  rw [e11UnitDescendedGlobalRayStratumIdealSheaf_chart,
    e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS, hI]

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartRayGenerators_weaklyRegular
    (i : Fin 16) (ks : List (Fin 4)) (hks : ks.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular
      (quadraticFixedSubring
        (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)))
      ((ks.map (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))).map
        (e11UnitDescendedChartRayComponentGenerator K u φ i)) := by
  simpa only [List.map_map, Function.comp_def,
    e11UnitDescendedChartRayComponentGenerator_present] using
    e11UnitDescendedExceptionalCoordinateGenerators_weaklyRegular K u φ i ks hks

theorem e11UnitDescendedChartRayStratum_regular_atPrime
    (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)))
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime p)
      (((e11ChartRayStratumCoordinateLabels i S).toList.map
        (e11UnitDescendedExceptionalCoordinateGenerator K u φ i)).map
          (algebraMap _ (Localization.AtPrime p))) := by
  apply e11UnitDescendedExceptionalCoordinateGenerators_regular_atPrime K u φ i _
    (Finset.nodup_toList _) p
  simpa only [Finset.toList_toFinset,
    ← e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS] using hp

variable [IsNoetherianRing K] [Invertible (2 : K)]

/-- Exact local dimension drop by the number of GLOBAL component labels.
The quotient ideal is the actual chart restriction of their scheme-theoretic
intersection. Empty intersections have no primes and require no artificial
nonemptiness hypothesis. -/
theorem e11UnitDescendedChartRayStratum_local_dimension_drop
    (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)))
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    ringKrullDim ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedChartRayStratumIdeal K u φ i S)) + S.card =
      ringKrullDim (Localization.AtPrime p) := by
  have hpc : e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i
      (e11ChartRayStratumCoordinateLabels i S).toList.toFinset ≤ p := by
    simpa only [Finset.toList_toFinset,
      ← e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS] using hp
  have hd := e11UnitDescendedExceptionalCoordinateStratum_local_dimension_drop
    K u φ i (e11ChartRayStratumCoordinateLabels i S).toList (Finset.nodup_toList _) p hpc
  rw [Finset.toList_toFinset, Finset.length_toList,
    e11ChartRayStratumCoordinateLabels_card i S hS,
    ← e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS] at hd
  exact hd

/-- The dimension theorem for EVERY finite global-ray intersection at
EVERY one of its primes. No local-presence premise remains: it is derived
from being a point of the actual scheme-theoretic intersection. -/
theorem e11UnitDescendedChartRayStratum_atPrime_dimension_drop
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayStratumIdeal K u φ i S ≤ p) :
    ringKrullDim ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedChartRayStratumIdeal K u φ i S)) + S.card =
      ringKrullDim (Localization.AtPrime p) :=
  e11UnitDescendedChartRayStratum_local_dimension_drop K u φ i S
    (e11UnitDescendedChartRayStratum_labels_present_atPrime K u φ i S p hp) p hp

end
end E11Paper1

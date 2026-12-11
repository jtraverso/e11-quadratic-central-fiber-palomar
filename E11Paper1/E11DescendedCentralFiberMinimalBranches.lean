module

public import E11Paper1.RegularPrincipalProductMinimalPrimes
public import E11Paper1.E11GlobalRayStratumTransversality

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
  [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartRayGenerator_regular_mod_other
    (i : Fin 16) (r s : RefinedRay) (hrs : r ≠ s) :
    IsRegular (Ideal.Quotient.mk
      (Ideal.span {e11UnitDescendedChartRayComponentGenerator K u φ i r})
      (e11UnitDescendedChartRayComponentGenerator K u φ i s)) := by
  by_cases hr : r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    by_cases hs : s ∈ globalRefinedCellVertices
        (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hs
      rw [e11UnitDescendedChartRayComponentGenerator_present,
        e11UnitDescendedChartRayComponentGenerator_present]
      have hkl : k ≠ l := fun h => hrs (congrArg
        (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)) h)
      have h := e11UnitDescendedExceptionalCoordinateGenerator_regular_mod_stratum
        K u φ i {k} l (by simpa using Ne.symm hkl)
      have hI : e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i {k} =
          Ideal.span {e11UnitDescendedExceptionalCoordinateGenerator K u φ i k} := by
        rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_generatorSup,
          Finset.sup_singleton]
      rw [hI] at h
      exact h
    · rw [e11UnitDescendedChartRayComponentGenerator_absent K u φ i s hs, map_one]
      exact isRegular_one
  · rw [e11UnitDescendedChartRayComponentGenerator_absent K u φ i r hr,
      Ideal.span_singleton_one]
    constructor <;> intro x y h <;> exact Subsingleton.elim _ _

/-- Minimal primes of the LITERAL central generator are classified by a
UNIQUE global ray label. This does not assert irreducibility of each labelled
component, which can split under an etale coefficient specialization. -/
theorem e11UnitDescendedChartCentralFiber_minimalPrimes_iff_unique_ray
    (i : Fin 16) (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)))) :
    p ∈ (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}).minimalPrimes ↔
      ∃! r, r ∈ e11ExceptionalRayLabels ∧
        p ∈ (e11UnitDescendedChartRayComponentIdeal K u φ i r).minimalPrimes := by
  have h := mem_minimalPrimes_span_prod_iff_existsUnique_factor
    e11ExceptionalRayLabels (e11UnitDescendedChartRayComponentGenerator K u φ i)
    (e11UnitDescendedChartRayGenerator_regular_mod_other K u φ i) p
  simpa only [e11UnitDescendedChartCentralFiberGenerator,
    ← e11UnitDescendedChartRayComponentIdeal_span] using h

theorem e11UnitDescendedChartRayBranch_avoids_other_ray
    (i : Fin 16) (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    (r s : RefinedRay) (hrs : r ≠ s)
    (hp : p ∈ (e11UnitDescendedChartRayComponentIdeal K u φ i r).minimalPrimes) :
    e11UnitDescendedChartRayComponentGenerator K u φ i s ∉ p := by
  rw [e11UnitDescendedChartRayComponentIdeal_span] at hp
  exact regular_quotient_not_mem_minimalPrimes _ _
    (e11UnitDescendedChartRayGenerator_regular_mod_other K u φ i r s hrs) p hp

end
end E11Paper1

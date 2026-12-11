module

public import E11Paper1.E11DescendedCoordinateTransversality
public import Mathlib.RingTheory.Regular.Flat

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
  [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- Every ordering of distinct ACTUAL descended coordinates is weakly
regular. Empty strata are allowed; proper regularity is proved separately. -/
theorem e11UnitDescendedExceptionalCoordinateGenerators_weaklyRegular
    (i : Fin 16) (ks : List (Fin 4)) (hks : ks.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular
      (quadraticFixedSubring
        (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)))
      (ks.map (e11UnitDescendedExceptionalCoordinateGenerator K u φ i)) := by
  apply isWeaklyRegular_of_regular_quotient_prefixes
  intro n hn
  have hn' : n < ks.length := by simpa using hn
  have hk : ks[n] ∉ (ks.take n).toFinset := by
    rw [List.mem_toFinset]
    intro hmem
    have ht := (List.mem_take_iff_idxOf_lt (List.getElem_mem hn')).mp hmem
    rw [hks.idxOf_getElem n hn'] at ht
    exact (Nat.lt_irrefl n) ht
  have h := e11UnitDescendedExceptionalCoordinateGenerator_regular_mod_stratum
    K u φ i (ks.take n).toFinset ks[n] hk
  rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList] at h
  simp only [List.getElem_map]
  rw [← List.map_take]
  exact h

theorem e11UnitDescendedExceptionalCoordinateGenerators_regular_of_proper
    (i : Fin 16) (ks : List (Fin 4)) (hks : ks.Nodup)
    (hproper : e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i ks.toFinset ≠ ⊤) :
    RingTheory.Sequence.IsRegular
      (quadraticFixedSubring
        (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)))
      (ks.map (e11UnitDescendedExceptionalCoordinateGenerator K u φ i)) := by
  refine ⟨e11UnitDescendedExceptionalCoordinateGenerators_weaklyRegular K u φ i ks hks, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top,
    ← e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList]
  exact Ne.symm hproper

/-- At any prime of the literal intersection, the images of its equations
form a regular sequence in the LOCAL RING, using Mathlib's localization
theorem. Properness follows from the point, rather than being assumed. -/
theorem e11UnitDescendedExceptionalCoordinateGenerators_regular_atPrime
    (i : Fin 16) (ks : List (Fin 4)) (hks : ks.Nodup)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime]
    (hp : e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i ks.toFinset ≤ p) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime p)
      ((ks.map (e11UnitDescendedExceptionalCoordinateGenerator K u φ i)).map
        (algebraMap _ (Localization.AtPrime p))) := by
  have hw := e11UnitDescendedExceptionalCoordinateGenerators_weaklyRegular K u φ i ks hks
  apply hw.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p
  intro r hr
  apply hp
  rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList]
  exact Ideal.subset_span hr

end
end E11Paper1

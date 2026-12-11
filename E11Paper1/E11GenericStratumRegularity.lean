module

public import E11Paper1.LocalCotangentDimension
public import E11Paper1.RadicalPrincipalBranchLocalization
public import E11Paper1.E11GlobalRayStratumTransversality
public import E11Paper1.E11GlobalRayStratumReducedness
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] [IsDomain K] [IsNoetherianRing K] [Invertible (2 : K)]
  {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

omit [IsNoetherianRing K] [Invertible (2 : K)] in
/-- At the generic point of any real ray intersection, the localized
intersection ideal is the ambient maximal ideal. Empty intersections
have no minimal primes, so no nonemptiness assumption is added. -/
theorem e11UnitDescendedChartRayStratum_minimalPrime_localized_eq_maximal
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : p ∈ (e11UnitDescendedChartRayStratumIdeal K u φ i S).minimalPrimes) :
    Ideal.map (algebraMap _ (Localization.AtPrime p))
      (e11UnitDescendedChartRayStratumIdeal K u φ i S) =
        IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
  localized_radical_minimal_ideal_eq_maximal _
    (e11UnitDescendedChartRayStratumIdeal_radical K u φ i S) p hp

/-- Exact ambient local dimension at the generic point of every actual
ray stratum, including crossings of two, three or four distinct labels. -/
theorem e11UnitDescendedChartRayStratum_minimalPrime_local_dimension
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : p ∈ (e11UnitDescendedChartRayStratumIdeal K u φ i S).minimalPrimes) :
    ringKrullDim (Localization.AtPrime p) = (S.card : WithBot ℕ∞) := by
  have hm := e11UnitDescendedChartRayStratum_minimalPrime_localized_eq_maximal K u φ i S p hp
  have hz : ringKrullDim ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedChartRayStratumIdeal K u φ i S)) = 0 := by
    rw [hm]
    exact ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField (Localization.AtPrime p))
  have hd := e11UnitDescendedChartRayStratum_atPrime_dimension_drop K u φ i S p hp.1.2
  rw [hz, zero_add] at hd
  exact hd.symm

/-- Equality of Krull and cotangent dimensions at EVERY generic stratum
point. This is the regular-local equality, not merely Cohen--Macaulayness
or a dimension drop. It includes generic multiple crossings. -/
theorem e11UnitDescendedChartRayStratum_minimalPrime_cotangent_dimension
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : p ∈ (e11UnitDescendedChartRayStratumIdeal K u φ i S).minimalPrimes) :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
      (IsLocalRing.CotangentSpace (Localization.AtPrime p)) = S.card := by
  classical
  letI := e11UnitDescendedExceptionalCoordinateRing_noetherian K u φ i
  let T := e11ChartRayStratumCoordinateLabels i S
  let a := fun k => algebraMap _ (Localization.AtPrime p)
    (e11UnitDescendedExceptionalCoordinateGenerator K u φ i k)
  have hS := e11UnitDescendedChartRayStratum_labels_present_atPrime K u φ i S p hp.1.2
  have hlist : Ideal.map (algebraMap _ (Localization.AtPrime p))
      (e11UnitDescendedChartRayStratumIdeal K u φ i S) =
        Ideal.ofList (T.toList.map a) := by
    rw [e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS]
    conv_lhs => arg 2; rw [← Finset.toList_toFinset (e11ChartRayStratumCoordinateLabels i S)]
    rw [e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_ofList, Ideal.map_ofList,
      List.map_map]
    rfl
  have hset : {x | x ∈ T.toList.map a} = Set.range (fun k : T => a k) := by
    ext x
    simp only [Set.mem_setOf_eq, List.mem_map, Finset.mem_toList, Set.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      exact ⟨k, hk, rfl⟩
  have hm : Ideal.span (Set.range (fun k : T => a k)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [← hset]
    exact hlist.symm.trans
      (e11UnitDescendedChartRayStratum_minimalPrime_localized_eq_maximal K u φ i S p hp)
  let v : T → IsLocalRing.maximalIdeal (Localization.AtPrime p) := fun k =>
    ⟨a k, hm ▸ Ideal.subset_span (Set.mem_range_self k)⟩
  have hupper := cotangent_finrank_le_of_maximal_generators v hm
  have hcard : Fintype.card T = S.card := by
    simpa only [T, Fintype.card_coe] using e11ChartRayStratumCoordinateLabels_card i S hS
  rw [hcard] at hupper
  have hlower := local_krullDim_le_cotangent_finrank (A := Localization.AtPrime p)
  rw [e11UnitDescendedChartRayStratum_minimalPrime_local_dimension K u φ i S p hp] at hlower
  exact le_antisymm hupper (by exact_mod_cast hlower)

theorem e11UnitDescendedChartRayStratum_minimalPrime_regularLocal_equality
    (i : Fin 16) (S : Finset RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : p ∈ (e11UnitDescendedChartRayStratumIdeal K u φ i S).minimalPrimes) :
    ringKrullDim (Localization.AtPrime p) =
      (Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p))
        (IsLocalRing.CotangentSpace (Localization.AtPrime p)) : WithBot ℕ∞) := by
  rw [e11UnitDescendedChartRayStratum_minimalPrime_cotangent_dimension K u φ i S p hp]
  exact e11UnitDescendedChartRayStratum_minimalPrime_local_dimension K u φ i S p hp

end
end E11Paper1

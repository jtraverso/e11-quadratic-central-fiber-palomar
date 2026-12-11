module

public import Mathlib

@[expose] public section

/-!
# Separation of irreducible components through domain local rings

General commutative-algebra/topology input for same-label separation.
-/

namespace E11Paper1

/-- Inside a local ring where `R_p ⧸ I R_p` is a domain, at most one minimal prime of `I`
lies below `p`. -/
theorem minimalPrimes_eq_of_isDomain_localization {R : Type*} [CommRing R] (I p : Ideal R)
    [p.IsPrime] (h : IsDomain (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p))))
    {P₁ P₂ : Ideal R} (h₁ : P₁ ∈ I.minimalPrimes) (h₂ : P₂ ∈ I.minimalPrimes)
    (hp₁ : P₁ ≤ p) (hp₂ : P₂ ≤ p) : P₁ = P₂ := by
  have hIp : (I.map (algebraMap R (Localization.AtPrime p))).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp h
  set J := (I.map (algebraMap R (Localization.AtPrime p))).comap (algebraMap R _) with hJ
  haveI : J.IsPrime := Ideal.comap_isPrime _ _
  have hIJ : I ≤ J := Ideal.le_comap_map
  have key : ∀ P ∈ I.minimalPrimes, P ≤ p → P = J := by
    intro P hP hPp
    haveI := hP.1.1
    have hdisj : Disjoint (p.primeCompl : Set R) P := by
      rw [Set.disjoint_left]
      intro a ha haP
      exact ha (hPp haP)
    have hJP : J ≤ P := by
      have h1 : I.map (algebraMap R (Localization.AtPrime p)) ≤
          P.map (algebraMap R (Localization.AtPrime p)) := Ideal.map_mono hP.1.2
      have h2 := Ideal.comap_mono (f := algebraMap R (Localization.AtPrime p)) h1
      change J ≤ Ideal.under R (P.map (algebraMap R (Localization.AtPrime p))) at h2
      rwa [IsLocalization.comap_map_of_isPrime_disjoint p.primeCompl _ ‹_› hdisj] at h2
    exact le_antisymm (hP.2 ⟨inferInstance, hIJ⟩ hJP) hJP
  rw [key P₁ h₁ hp₁, key P₂ h₂ hp₂]


open Topology

/-- Two irreducible components meeting an open chart and having the same trace on it
coincide. -/
theorem irreducibleComponent_eq_of_preimage_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) {C D : Set X}
    (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (hCm : (C ∩ Set.range f).Nonempty) (hDm : (D ∩ Set.range f).Nonempty)
    (h : f ⁻¹' C = f ⁻¹' D) : C = D := by
  have key : ∀ Z ∈ irreducibleComponents X, (Z ∩ Set.range f).Nonempty →
      Z = closure (f '' (f ⁻¹' Z)) := by
    intro Z hZ hZm
    rw [Set.image_preimage_eq_inter_range]
    exact le_antisymm (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.2
      hf.isOpen_range hZm)
      (closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents Z hZ))
  rw [key C hC hCm, key D hD hDm, h]

/-- Local separation on a chart `Spec (D ⧸ (g))`: two irreducible components inside
`V(I)` (with `g ∈ I`) that share a point coincide, provided all localized quotients by
`I` are domains. -/
theorem primeSpectrum_components_eq_of_localization_domain {A : Type*} [CommRing A]
    (g : A) (I : Ideal A) (hgI : g ∈ I)
    (hdom : ∀ (p : Ideal A) [p.IsPrime], I ≤ p →
      IsDomain (Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))))
    {C D : Set (PrimeSpectrum (A ⧸ Ideal.span {g}))}
    (hC : C ∈ irreducibleComponents _) (hD : D ∈ irreducibleComponents _)
    (hCI : ∀ w ∈ C, I ≤ w.asIdeal.comap (Ideal.Quotient.mk _))
    (hDI : ∀ w ∈ D, I ≤ w.asIdeal.comap (Ideal.Quotient.mk _))
    {z : PrimeSpectrum (A ⧸ Ideal.span {g})} (hzC : z ∈ C) (hzD : z ∈ D) : C = D := by
  classical
  let κ := Ideal.Quotient.mk (Ideal.span {g})
  have gen : ∀ Z ∈ irreducibleComponents (PrimeSpectrum (A ⧸ Ideal.span {g})),
      (∀ w ∈ Z, I ≤ w.asIdeal.comap κ) → z ∈ Z →
      PrimeSpectrum.vanishingIdeal Z ∈ minimalPrimes (A ⧸ Ideal.span {g}) ∧
      Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z) ∧
      (PrimeSpectrum.vanishingIdeal Z).comap κ ∈ I.minimalPrimes ∧
      (PrimeSpectrum.vanishingIdeal Z).comap κ ≤ z.asIdeal.comap κ := by
    intro Z hZ hZI hzZ
    have hclosed := isClosed_of_mem_irreducibleComponents Z hZ
    have hmin : PrimeSpectrum.vanishingIdeal Z ∈ minimalPrimes (A ⧸ Ideal.span {g}) := by
      rw [PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, hclosed.closure_eq]; exact hZ
    have hZeq : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z) := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hclosed.closure_eq]
    haveI : (PrimeSpectrum.vanishingIdeal Z).IsPrime := hmin.1.1
    let ξ : PrimeSpectrum (A ⧸ Ideal.span {g}) := ⟨PrimeSpectrum.vanishingIdeal Z, hmin.1.1⟩
    have hξ : ξ ∈ Z := by
      rw [hZeq]; exact fun x hx => hx
    have hspan : (PrimeSpectrum.vanishingIdeal Z).comap κ ∈ (Ideal.span {g}).minimalPrimes := by
      rw [Ideal.minimalPrimes_eq_comap]; exact ⟨_, hmin, rfl⟩
    refine ⟨hmin, hZeq, ⟨⟨Ideal.comap_isPrime _ _, hZI ξ hξ⟩, ?_⟩, ?_⟩
    · intro J hJ hJle
      exact hspan.2 ⟨hJ.1, (Ideal.span_le.mpr (by simpa using hgI)).trans hJ.2⟩ hJle
    · apply Ideal.comap_mono
      have : z ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z) := hZeq ▸ hzZ
      exact this
  obtain ⟨hCmin, hCeq, hCI', hCz⟩ := gen C hC hCI hzC
  obtain ⟨hDmin, hDeq, hDI', hDz⟩ := gen D hD hDI hzD
  haveI : (z.asIdeal.comap κ).IsPrime := Ideal.comap_isPrime _ _
  have hIz : I ≤ z.asIdeal.comap κ := hCI z hzC
  have heq := minimalPrimes_eq_of_isDomain_localization I (z.asIdeal.comap κ) (hdom _ hIz)
    hCI' hDI' hCz hDz
  have hv : PrimeSpectrum.vanishingIdeal C = PrimeSpectrum.vanishingIdeal D := by
    have := congrArg (Ideal.map κ) heq
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  rw [hCeq, hDeq, hv]

end E11Paper1

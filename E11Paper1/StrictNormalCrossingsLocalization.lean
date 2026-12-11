module

public import E11Paper1.StrictNormalCrossings
public import Mathlib.RingTheory.Localization.LocalizationLocalization

@[expose] public section

/-!
# Strict normal crossings is inherited by localizations

Let `A` be a Noetherian ring whose labelled divisor `∏_{r ∈ L} g r` is strict normal
crossings at EVERY prime.  For any submonoid `M`, the images of the same equations in
the actual localization `Localization M` are strict normal crossings at every prime `p`
of `Localization M`, and every stratum through `p` is a regular local domain of
codimension exactly the number of labels.

The proof uses the canonical `A`-algebra isomorphism `A_{p ∩ A} ≃ (M⁻¹A)_p` of Mathlib
(`IsLocalization.localizationLocalizationAtPrimeIsoLocalization`); no local-ring
isomorphism is assumed as an input.
-/

namespace E11Paper1

noncomputable section

open IsLocalRing

universe u

/-- A ring isomorphism of local rings carries the maximal ideal onto the maximal ideal. -/
theorem map_maximalIdeal_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R ≃+* S) :
    (maximalIdeal R).map (φ : R →+* S) = maximalIdeal S := by
  ext x
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal,
    mem_nonunits_iff, mem_nonunits_iff]
  simp

/-- The maximal ideal needs the same number of generators on both sides of a ring
isomorphism of Noetherian local rings. -/
theorem maximalIdeal_spanFinrank_eq_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] (φ : R ≃+* S) :
    (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  haveI : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R φ
  apply le_antisymm
  · have := Ideal.spanFinrank_map_le_of_fg (φ : R →+* S)
      (IsNoetherian.noetherian (maximalIdeal R))
    rwa [map_maximalIdeal_of_ringEquiv φ] at this
  · have := Ideal.spanFinrank_map_le_of_fg (φ.symm : S →+* R)
      (IsNoetherian.noetherian (maximalIdeal S))
    rwa [map_maximalIdeal_of_ringEquiv φ.symm] at this

variable {A : Type u} {ι : Type*} [CommRing A] (M : Submonoid A)

/-- Strict normal crossings at all primes of `A` gives strict normal crossings, for the
images of the same equations, at all primes of the actual localization `M⁻¹A`. -/
theorem isStrictNormalCrossingsAt_localization [IsNoetherianRing A]
    {L : Finset ι} {g : ι → A}
    (hA : ∀ (q : Ideal A) [q.IsPrime], IsStrictNormalCrossingsAt L g q)
    (p : Ideal (Localization M)) [p.IsPrime] :
    IsStrictNormalCrossingsAt L (fun r => algebraMap A (Localization M) (g r)) p := by
  set q := p.comap (algebraMap A (Localization M))
  have h := hA q
  let φ := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p
  have hφ : ∀ a : A, φ (algebraMap A (Localization.AtPrime q) a) =
      algebraMap (Localization M) (Localization.AtPrime p)
        (algebraMap A (Localization M) a) :=
    fun a => φ.commutes a
  have hdim : ringKrullDim (Localization.AtPrime p) =
      ringKrullDim (Localization.AtPrime q) :=
    (ringKrullDim_eq_of_ringEquiv φ.toRingEquiv).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hdim, ← h.regular, maximalIdeal_spanFinrank_eq_of_ringEquiv φ.toRingEquiv]
  · intro r hr hrp
    have hu := h.unit_of_notMem r hr hrp
    rw [← hφ]
    exact hu.map φ
  · obtain ⟨n, y, hd, hs⟩ := h.parameters
    refine ⟨n, fun j => φ (y j), ?_, ?_⟩
    · rw [hdim]; exact hd
    · have hrange : Set.range (Sum.elim
          (fun r : {r // r ∈ L ∧ algebraMap A (Localization M) (g r) ∈ p} =>
            algebraMap (Localization M) (Localization.AtPrime p)
              (algebraMap A (Localization M) (g r)))
          (fun j => φ (y j))) =
          (φ.toRingEquiv : Localization.AtPrime q →+* Localization.AtPrime p) ''
            Set.range (Sum.elim
              (fun r : {r // r ∈ L ∧ g r ∈ q} => algebraMap A (Localization.AtPrime q) (g r))
              y) := by
        rw [← Set.range_comp]
        congr 1
        funext x
        rcases x with r | j
        · exact (hφ _).symm
        · rfl
      rw [hrange, ← Ideal.map_span, hs, map_maximalIdeal_of_ringEquiv]

/-- Every actual localized stratum through a prime of `M⁻¹A` is locally a regular local
domain of codimension exactly the number of labels. -/
theorem stratum_regular_localization [IsNoetherianRing A]
    {L : Finset ι} {g : ι → A}
    (hA : ∀ (q : Ideal A) [q.IsPrime], IsStrictNormalCrossingsAt L g q)
    (S : Finset ι) (hSL : S ⊆ L) (p : Ideal (Localization M)) [p.IsPrime]
    (hp : (S.sup fun r => Ideal.span {g r}).map (algebraMap A (Localization M)) ≤ p) :
    IsRegularLocalDomainQuotient
      (((S.sup fun r => Ideal.span {g r}).map (algebraMap A (Localization M))).map
        (algebraMap _ (Localization.AtPrime p))) ∧
    ringKrullDim (Localization.AtPrime p ⧸
      ((S.sup fun r => Ideal.span {g r}).map (algebraMap A (Localization M))).map
        (algebraMap _ (Localization.AtPrime p))) + S.card =
      ringKrullDim (Localization.AtPrime p) := by
  have hSNC := isStrictNormalCrossingsAt_localization M hA p
  have hmem : ∀ r ∈ S, algebraMap A (Localization M) (g r) ∈ p := by
    intro r hr
    apply hp
    exact Ideal.mem_map_of_mem _ ((Finset.le_sup (f := fun r => Ideal.span {g r}) hr)
      (Ideal.mem_span_singleton_self _))
  obtain ⟨hreg, hdim, _⟩ := hSNC.stratum_regular S hSL hmem
  have hideal : ((S.sup fun r => Ideal.span {g r}).map (algebraMap A (Localization M))).map
        (algebraMap _ (Localization.AtPrime p)) =
      Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘
        (fun r => algebraMap A (Localization M) (g r))) '' S) := by
    rw [finset_sup_span_singleton, Ideal.map_span, Ideal.map_span, ← Set.image_comp,
      ← Set.image_comp]
    rfl
  rw [hideal]
  exact ⟨hreg, hdim⟩

end

end E11Paper1

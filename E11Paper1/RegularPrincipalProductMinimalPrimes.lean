module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Regular.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A ι : Type} [CommRing A]

/-- A nonzerodivisor in the literal quotient belongs to no minimal prime
of its defining ideal. No domain or prime-ideal premise is required. -/
theorem regular_quotient_not_mem_minimalPrimes (I : Ideal A) (b : A)
    (hb : IsRegular (Ideal.Quotient.mk I b)) (p : Ideal A)
    (hp : p ∈ I.minimalPrimes) : b ∉ p := by
  intro hbp
  obtain ⟨y, hy, hby⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hbp
  apply hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hb.left
  change Ideal.Quotient.mk I b * Ideal.Quotient.mk I y = Ideal.Quotient.mk I b * 0
  rw [← map_mul, mul_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hby

theorem span_finset_prod_le_factor (S : Finset ι) (a : ι → A) (r : ι) (hr : r ∈ S) :
    Ideal.span {∏ k ∈ S, a k} ≤ Ideal.span {a r} := by
  rw [← Ideal.prod_span_singleton]
  exact Ideal.prod_le_inf.trans (Finset.inf_le hr)

theorem mem_minimalPrimes_span_prod_of_mem_factor (S : Finset ι) (a : ι → A)
    (hreg : ∀ r s, r ≠ s → IsRegular (Ideal.Quotient.mk (Ideal.span {a r}) (a s)))
    (p : Ideal A) (r : ι) (hr : r ∈ S) (hp : p ∈ (Ideal.span {a r}).minimalPrimes) :
    p ∈ (Ideal.span {∏ k ∈ S, a k}).minimalPrimes := by
  refine ⟨⟨hp.1.1, (span_finset_prod_le_factor S a r hr).trans hp.1.2⟩, ?_⟩
  intro q hq hqp
  letI := hq.1
  have hprod : ∏ k ∈ S, a k ∈ q := hq.2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨s, hs, has⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  have hsr : s = r := by
    by_contra hne
    exact regular_quotient_not_mem_minimalPrimes (Ideal.span {a r}) (a s)
      (hreg r s (Ne.symm hne)) p hp (hqp has)
  subst s
  exact hp.2 ⟨hq.1, Ideal.span_le.mpr (by simpa using has)⟩ hqp

/-- Each irreducible branch of a transverse principal product has exactly
one factor label, even when a factor itself has several irreducible branches.
Unit factors contribute no minimal primes and require no separate omission. -/
theorem mem_minimalPrimes_span_prod_iff_existsUnique_factor
    (S : Finset ι) (a : ι → A)
    (hreg : ∀ r s, r ≠ s → IsRegular (Ideal.Quotient.mk (Ideal.span {a r}) (a s)))
    (p : Ideal A) :
    p ∈ (Ideal.span {∏ k ∈ S, a k}).minimalPrimes ↔
      ∃! r, r ∈ S ∧ p ∈ (Ideal.span {a r}).minimalPrimes := by
  constructor
  · intro hp
    letI := hp.1.1
    have hprod : ∏ k ∈ S, a k ∈ p := hp.1.2 (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨r, hr, har⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    have hpr : p ∈ (Ideal.span {a r}).minimalPrimes := by
      refine ⟨⟨hp.1.1, Ideal.span_le.mpr (by simpa using har)⟩, ?_⟩
      intro q hq hqp
      exact hp.2 ⟨hq.1, (span_finset_prod_le_factor S a r hr).trans hq.2⟩ hqp
    refine ⟨r, ⟨hr, hpr⟩, ?_⟩
    intro s hs
    by_contra hne
    exact regular_quotient_not_mem_minimalPrimes (Ideal.span {a r}) (a s)
      (hreg r s (Ne.symm hne)) p hpr (hs.2.1.2 (Ideal.subset_span (Set.mem_singleton _)))
  · rintro ⟨r, ⟨hr, hp⟩, _⟩
    exact mem_minimalPrimes_span_prod_of_mem_factor S a hreg p r hr hp

end
end E11Paper1

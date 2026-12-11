module

public import E11Paper1.RegularPrincipalMaximalIdeal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Regular.Flat

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A : Type*} [CommRing A]

/-- A radical ideal becomes the maximal ideal at each of its minimal
primes. This is an equality of actual localized ideals. -/
theorem localized_radical_minimal_ideal_eq_maximal
    (I : Ideal A) (hI : I.IsRadical) (p : Ideal A) [p.IsPrime]
    (hp : p ∈ I.minimalPrimes) :
    Ideal.map (algebraMap A (Localization.AtPrime p)) I =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have hrad : (I.map (algebraMap A (Localization.AtPrime p))).radical =
      I.map (algebraMap A (Localization.AtPrime p)) := by
    rw [← IsLocalization.map_radical p.primeCompl (Localization.AtPrime p) I, hI.radical]
  have hle : p.map (algebraMap A (Localization.AtPrime p)) ≤
      (I.map (algebraMap A (Localization.AtPrime p))).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq', hq⟩
    obtain ⟨h₁, h₂⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ p) ⟨q, hq⟩).2
    rw [Ideal.map_le_iff_le_comap] at hq' ⊢
    exact hp.2 ⟨h₁, hq'⟩ h₂
  rw [hrad, Localization.AtPrime.map_eq_maximalIdeal] at hle
  refine le_antisymm ?_ hle
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono hp.1.2

/-- Localization preserves the nonzerodivisor property without assuming
the original ring is a domain. -/
theorem regular_atPrime_of_regular (a : A) (ha : IsRegular a)
    (p : Ideal A) [p.IsPrime] :
    IsRegular (algebraMap A (Localization.AtPrime p) a) := by
  have h : RingTheory.Sequence.IsWeaklyRegular A [a] :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff A a).mpr ha.left
  have hloc := h.of_isLocalization (Localization.AtPrime p) p.primeCompl
  have hl : IsLeftRegular (algebraMap A (Localization.AtPrime p) a) :=
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff
      (R := Localization.AtPrime p) (Localization.AtPrime p) _).mp
        (by simpa only [List.map_cons, List.map_nil] using hloc)).isLeftRegular
  exact (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr hl

/-- The two local inputs needed for the domain/DVR proof are derived
from radicality and regularity, not postulated as geometric hypotheses. -/
theorem radical_principal_minimalPrime_local_regular
    (a : A) (ha : IsRegular a) (hrad : (Ideal.span {a}).IsRadical)
    (p : Ideal A) [p.IsPrime] (hp : p ∈ (Ideal.span {a}).minimalPrimes) :
    IsRegular (algebraMap A (Localization.AtPrime p) a) ∧
      IsLocalRing.maximalIdeal (Localization.AtPrime p) =
        Ideal.span {algebraMap A (Localization.AtPrime p) a} := by
  refine ⟨regular_atPrime_of_regular a ha p, ?_⟩
  have hm := localized_radical_minimal_ideal_eq_maximal _ hrad p hp
  rw [Ideal.map_span, Set.image_singleton] at hm
  exact hm.symm

end
end E11Paper1

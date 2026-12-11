module

public import E11Paper1.CoordinateChartStrictSNC
public import E11Paper1.SmoothPatternRayGeneratorTransition

@[expose] public section

namespace E11Paper1

noncomputable section

open MvPolynomial

/-!
# Intrinsic strict normal crossings for the ray generators of a smooth chart

For an injective smooth cell `c`, the intrinsic ray generators
`∏_{c k = r} X_k` satisfy the standard local strict-normal-crossings condition
at every prime of the polynomial chart, and every actual ray stratum ideal
through a prime is, locally, a regular local domain of codimension exactly the
number of rays.
-/

variable (K : Type) [Field K]

/-- A ray stratum ideal of the chart, as the finite supremum of the principal
ray ideals. -/
abbrev smoothCellRayStratumIdeal (c : SmoothCell) (S : Finset SmoothRay) :
    Ideal (MvPolynomial (Fin 4) K) :=
  S.sup (fun r => Ideal.span {smoothCellRayGenerator K c r})

theorem smoothCellRayStratumIdeal_eq_top_of_absent (c : SmoothCell) {S : Finset SmoothRay}
    {r : SmoothRay} (hr : r ∈ S) (habs : ∀ k, c k ≠ r) :
    smoothCellRayStratumIdeal K c S = ⊤ := by
  rw [eq_top_iff]
  calc (⊤ : Ideal (MvPolynomial (Fin 4) K)) = Ideal.span {smoothCellRayGenerator K c r} := by
        rw [smoothCellRayGen_eq_one habs, Ideal.span_singleton_one]
    _ ≤ _ := Finset.le_sup (f := fun r => Ideal.span {smoothCellRayGenerator K c r}) hr

theorem smoothCellRayStratum_present_of_le_prime (c : SmoothCell) (S : Finset SmoothRay)
    (p : Ideal (MvPolynomial (Fin 4) K)) [p.IsPrime]
    (hp : smoothCellRayStratumIdeal K c S ≤ p) : ∀ r ∈ S, ∃ k, c k = r := by
  intro r hr
  by_contra h
  push_neg at h
  rw [smoothCellRayStratumIdeal_eq_top_of_absent K c hr h, top_le_iff] at hp
  exact Ideal.IsPrime.ne_top ‹_› hp

/-- A ray stratum whose rays all occur is the coordinate stratum of their
positions, with the same number of equations. -/
theorem smoothCellRayStratumIdeal_eq_coordinate {c : SmoothCell} (hc : Function.Injective c)
    (S : Finset SmoothRay) (hS : ∀ r ∈ S, ∃ k, c k = r) :
    smoothCellRayStratumIdeal K c S =
        coordinateStratumIdeal K (AlgEquiv.refl : MvPolynomial (Fin 4) K ≃ₐ[K] _)
          (Finset.univ.filter (fun k => c k ∈ S)) ∧
      (Finset.univ.filter (fun k => c k ∈ S)).card = S.card := by
  classical
  have hSimg : (Finset.univ.filter (fun k => c k ∈ S)).image c = S := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hr
      obtain ⟨k, rfl⟩ := hS r hr
      exact ⟨k, hr, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [coordinateStratumIdeal_eq_sup, smoothCellRayStratumIdeal]
    conv_lhs => rw [← hSimg]
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl fun k _ => by
      simp only [Function.comp_apply, smoothCellRayGen_eq_X hc rfl]
      rfl
  · conv_rhs => rw [← hSimg]
    rw [Finset.card_image_of_injective _ hc]

/-- Intrinsic strict normal crossings of the ray generators at every prime. -/
theorem smoothCellChart_isStrictNormalCrossingsAt {c : SmoothCell} (hc : Function.Injective c)
    (p : Ideal (MvPolynomial (Fin 4) K)) [p.IsPrime] :
    IsStrictNormalCrossingsAt Finset.univ (smoothCellRayGenerator K c) p := by
  letI : Algebra.Smooth K (MvPolynomial (Fin 4) K) := ⟨inferInstance, inferInstance⟩
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap K (MvPolynomial (Fin 4) K))
    (RingHom.smooth_algebraMap.mpr inferInstance) Finset.univ _ ?_ ?_ p
  · intro S _ q _ hq
    obtain ⟨heq, -⟩ := smoothCellRayStratumIdeal_eq_coordinate K hc S
      (smoothCellRayStratum_present_of_le_prime K c S q hq)
    have heq' : (S.sup fun r => Ideal.span {smoothCellRayGenerator K c r}) = _ := heq
    rw [heq']
    haveI := coordinateStratumQuotient_smooth K
      (AlgEquiv.refl : MvPolynomial (Fin 4) K ≃ₐ[K] _) (Finset.univ.filter (fun k => c k ∈ S))
    change (algebraMap K (MvPolynomial (Fin 4) K ⧸ _)).Smooth
    exact RingHom.smooth_algebraMap.mpr inferInstance
  · intro S _ q _ hq
    obtain ⟨heq, hcard⟩ := smoothCellRayStratumIdeal_eq_coordinate K hc S
      (smoothCellRayStratum_present_of_le_prime K c S q hq)
    have heq' : (S.sup fun r => Ideal.span {smoothCellRayGenerator K c r}) = _ := heq
    rw [heq'] at hq ⊢
    rw [← hcard]
    exact coordinateChartStratum_atPrime_dimension_drop K _ _ q hq

/-- Every actual ray stratum through a prime is locally a regular local domain
of codimension exactly the number of rays. -/
theorem smoothCellChart_actualStrata_regular {c : SmoothCell} (hc : Function.Injective c)
    (S : Finset SmoothRay) (p : Ideal (MvPolynomial (Fin 4) K)) [p.IsPrime]
    (hp : smoothCellRayStratumIdeal K c S ≤ p) :
    IsRegularLocalDomainQuotient
      ((smoothCellRayStratumIdeal K c S).map (algebraMap _ (Localization.AtPrime p))) ∧
    ringKrullDim (Localization.AtPrime p ⧸
      (smoothCellRayStratumIdeal K c S).map (algebraMap _ (Localization.AtPrime p))) +
        S.card = ringKrullDim (Localization.AtPrime p) := by
  have hSNC := smoothCellChart_isStrictNormalCrossingsAt K hc p
  have hmem : ∀ r ∈ S, smoothCellRayGenerator K c r ∈ p := by
    intro r hr
    apply hp
    exact (Finset.le_sup (f := fun r => Ideal.span {smoothCellRayGenerator K c r}) hr)
      (Ideal.mem_span_singleton_self _)
  obtain ⟨hreg, hdim, _⟩ := hSNC.stratum_regular S (Finset.subset_univ _) hmem
  have hideal : (smoothCellRayStratumIdeal K c S).map (algebraMap _ (Localization.AtPrime p)) =
      Ideal.span ((algebraMap _ (Localization.AtPrime p) ∘ smoothCellRayGenerator K c) '' S) := by
    rw [smoothCellRayStratumIdeal, finset_sup_span_singleton, Ideal.map_span, Set.image_comp]
  rw [hideal]
  exact ⟨hreg, hdim⟩

end

end E11Paper1

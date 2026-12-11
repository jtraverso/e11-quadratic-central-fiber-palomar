module

public import E11Paper1.SmoothPolynomialActions
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Normality of fixed subalgebras

This file proves directly that the fixed subalgebra of an integrally closed
domain under a group action by ring automorphisms is integrally closed.  The
proof embeds the fraction field of the fixed algebra in the ambient fraction
field, uses ambient integral closedness, and then cancels an invariant
denominator to recover fixedness of the resulting numerator.
-/

/-- A fixed subalgebra of an integrally closed domain is integrally closed.
No finiteness assumption on the acting group is required. -/
theorem fixedPointsSubalgebra_isIntegrallyClosed
    (k B G : Type*) [Field k] [CommRing B] [IsDomain B]
    [Group G] [MulSemiringAction G B] [Algebra k B]
    [SMulCommClass G k B] [IsIntegrallyClosed B] :
    IsIntegrallyClosed (FixedPoints.subalgebra k B G) := by
  let A := FixedPoints.subalgebra k B G
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  let g : A →+* FractionRing B :=
    (algebraMap B (FractionRing B)).comp (Subalgebra.val A).toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective B (FractionRing B)).comp Subtype.val_injective
  let ψRing : FractionRing A →+* FractionRing B := IsFractionRing.lift hg
  let ψ : FractionRing A →ₐ[A] FractionRing B :=
    { ψRing with
      commutes' := fun a => IsFractionRing.lift_algebraMap hg a }
  have hxA : IsIntegral A (ψ x) := hx.map ψ
  have hxB : IsIntegral B (ψ x) := hxA.tower_top
  obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hxB
  obtain ⟨a, s, hxs⟩ :=
    IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  have hsB : (s.val.val : B) ≠ 0 := by
    intro hs
    apply mem_nonZeroDivisors_iff_ne_zero.mp s.prop
    apply Subtype.ext
    exact hs
  have habFrac : algebraMap B (FractionRing B) b =
      algebraMap B (FractionRing B) a.val /
        algebraMap B (FractionRing B) s.val.val := by
    calc
      _ = ψ x := hb
      _ = ψ (IsLocalization.mk' (FractionRing A) a s) := by rw [hxs]
      _ = _ := by exact IsFractionRing.lift_mk' hg a s
  have hab : b * s.val.val = a.val := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, habFrac]
    field_simp
  have hbFixed : b ∈ A := by
    intro q
    apply mul_right_cancel₀ hsB
    calc
      (q • b) * s.val.val = (q • b) * (q • s.val.val) := by
        rw [s.val.prop q]
      _ = q • (b * s.val.val) := (smul_mul' q b s.val.val).symm
      _ = q • a.val := by rw [hab]
      _ = a.val := a.prop q
      _ = b * s.val.val := hab.symm
  refine ⟨⟨b, hbFixed⟩, ?_⟩
  apply ψ.injective
  change ψRing (algebraMap A (FractionRing A) ⟨b, hbFixed⟩) = ψRing x
  rw [IsFractionRing.lift_algebraMap hg]
  change algebraMap B (FractionRing B) b = ψ x
  exact hb

theorem smoothPolynomialInvariantSubalgebra_isIntegrallyClosed (r : ℕ) :
    IsIntegrallyClosed (smoothPolynomialInvariantSubalgebra r) := by
  exact fixedPointsSubalgebra_isIntegrallyClosed ℂ
    (MvPolynomial (Fin r) ℂ)
    (Multiplicative (smoothPolynomialPhaseGroup r))

theorem e11PolynomialInvariantSubalgebra_isIntegrallyClosed :
    IsIntegrallyClosed e11PolynomialInvariantSubalgebra := by
  exact fixedPointsSubalgebra_isIntegrallyClosed ℂ
    (MvPolynomial (Fin 4) ℂ)
    (Multiplicative e11DiagonalPhaseGroup)

/-- Normality of every smooth principal-binomial presentation follows by
transport from its literal fixed-ring realization. -/
theorem smoothQuadraticBinomialQuotient_isIntegrallyClosed {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
        smoothQuadraticBinomialIdeal ℂ r) := by
  letI : IsIntegrallyClosed (smoothPolynomialInvariantSubalgebra r) :=
    smoothPolynomialInvariantSubalgebra_isIntegrallyClosed r
  exact IsIntegrallyClosed.of_equiv
    (smoothQuadraticBinomialQuotientEquivFixed hcharacter).symm.toRingEquiv

theorem e11QuadraticBinomialQuotient_isIntegrallyClosed :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal ℂ) := by
  letI : IsIntegrallyClosed e11PolynomialInvariantSubalgebra :=
    e11PolynomialInvariantSubalgebra_isIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv
    e11QuadraticBinomialQuotientEquivFixed.symm.toRingEquiv

theorem smoothQuadraticBinomialQuotientOne_isIntegrallyClosed :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid 1)) ⧸
        smoothQuadraticBinomialIdeal ℂ 1) :=
  smoothQuadraticBinomialQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_one

theorem smoothQuadraticBinomialQuotientTwo_isIntegrallyClosed :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid 2)) ⧸
        smoothQuadraticBinomialIdeal ℂ 2) :=
  smoothQuadraticBinomialQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_two

theorem smoothQuadraticBinomialQuotientThree_isIntegrallyClosed :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid 3)) ⧸
        smoothQuadraticBinomialIdeal ℂ 3) :=
  smoothQuadraticBinomialQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_three

theorem smoothQuadraticBinomialQuotientFour_isIntegrallyClosed :
    IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid 4)) ⧸
        smoothQuadraticBinomialIdeal ℂ 4) :=
  smoothQuadraticBinomialQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_four

end

end E11Paper1

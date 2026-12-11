module

public import E11Paper1.E11ExceptionalCharacterEquivariance
public import E11Paper1.QuadraticRootChoiceCocycle

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R]

/-- Two unit roots of the same unit have a ratio in mu_2, over any commutative
ring. No cancellation by the possibly vanishing branch monomial is used. -/
theorem unit_root_ratio_sq_one (w₁ w₂ : Rˣ) (h : w₁ ^ 2 = w₂ ^ 2) :
    (w₁⁻¹ * w₂) ^ 2 = 1 := by
  rw [mul_pow, inv_pow, ← h, inv_mul_cancel]

theorem e11OriginalLocalConeBinomialAlgebraEquiv_symm_monomial
    (u : E11QuadraticFreeMonoid) (r : R) :
    (e11OriginalLocalConeBinomialAlgebraEquiv R).symm
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R) (AddMonoidAlgebra.single u r)) =
    AddMonoidAlgebra.single
      (e11OriginalLocalDualInvariantEquiv.symm (e11FreeInvariantExponentHom u)) r := by
  change (e11OriginalLocalConeAlgebraEquiv R).symm
    (e11QuadraticBinomialQuotientEquiv R
      (Ideal.Quotient.mk _ (AddMonoidAlgebra.single u r))) = _
  rw [e11QuadraticBinomialQuotientEquiv_mk]
  change (AddMonoidAlgebra.domCongr R R e11OriginalLocalDualInvariantEquiv).symm
    (AddMonoidAlgebra.mapDomain e11FreeInvariantExponentHom
      (AddMonoidAlgebra.single u r)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.domCongr R R e11OriginalLocalDualInvariantEquiv.symm
    (AddMonoidAlgebra.single (e11FreeInvariantExponentHom u) r) = _
  rw [AddMonoidAlgebra.domCongr_single]

theorem e11OriginalCharacterDegree_free (a : e11EvenExponentSubmonoid) (n : ℕ) :
    e11OriginalCharacterDegree
      (e11OriginalLocalDualInvariantEquiv.symm (e11FreeInvariantExponentHom (a, n))) =
      2 * (a.val 0 : ℤ) + n := by
  change ((2 * (a.val 0 + n / 2) + n % 2 : ℕ) : ℤ) = _
  omega

theorem unit_zpow_even_add (w : Rˣ) (hw : w ^ 2 = 1) (a n : ℕ) :
    w ^ (2 * (a : ℤ) + n) = w ^ n := by
  rw [zpow_add, zpow_mul, zpow_ofNat, hw, one_zpow, one_mul, zpow_natCast]

/-- On the actual quadratic presentation, a mu_2 character fixes all base
monomials and scales the parameter exponent by the character. -/
theorem e11CharacterTwist_quadratic_monomial (w : Rˣ) (hw : w ^ 2 = 1)
    (a : e11EvenExponentSubmonoid) (n : ℕ) (r : R) :
    gradedMonoidTwist e11OriginalCharacterDegree w
      ((e11OriginalLocalConeBinomialAlgebraEquiv R).symm
        (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
          (AddMonoidAlgebra.single (a, n) r))) =
    (e11OriginalLocalConeBinomialAlgebraEquiv R).symm
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
        (AddMonoidAlgebra.single (a, n) (r * (w ^ n : Rˣ)))) := by
  rw [e11OriginalLocalConeBinomialAlgebraEquiv_symm_monomial,
    gradedMonoidTwist_single, e11OriginalCharacterDegree_free,
    unit_zpow_even_add R w hw,
    e11OriginalLocalConeBinomialAlgebraEquiv_symm_monomial]

/-- Literal coefficient monomials of the E11 quadratic base are fixed. -/
theorem e11CharacterTwist_quadratic_coefficient (w : Rˣ) (hw : w ^ 2 = 1)
    (a : e11EvenExponentSubmonoid) (r : R) :
    gradedMonoidTwist e11OriginalCharacterDegree w
      ((e11OriginalLocalConeBinomialAlgebraEquiv R).symm
        (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
          (AddMonoidAlgebra.single (a, 0) r))) =
    (e11OriginalLocalConeBinomialAlgebraEquiv R).symm
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
        (AddMonoidAlgebra.single (a, 0) r)) := by
  simpa using e11CharacterTwist_quadratic_monomial R w hw a 0 r

theorem e11CharacterTwist_parameter (w : Rˣ) :
    gradedMonoidTwist e11OriginalCharacterDegree w (e11OriginalLocalBaseMonomial R) =
      algebraMap R _ (w : R) * e11OriginalLocalBaseMonomial R := by
  change gradedMonoidTwist e11OriginalCharacterDegree w
    (AddMonoidAlgebra.single e11OriginalLocalHeightCharacter 1) =
      AddMonoidAlgebra.single 0 (w : R) *
        AddMonoidAlgebra.single e11OriginalLocalHeightCharacter 1
  rw [gradedMonoidTwist_single, AddMonoidAlgebra.single_mul_single]
  change AddMonoidAlgebra.single e11OriginalLocalHeightCharacter
    (1 * (↑(w ^ (1 : ℤ)) : R)) = _
  simp

end
end E11Paper1

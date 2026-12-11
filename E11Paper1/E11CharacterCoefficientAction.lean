module

public import E11Paper1.E11CharacterQuadraticBridge
public import E11Paper1.QuadraticChartEquations

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R]

def e11OriginalLocalConeEquationEquiv :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup ≃ₐ[R]
      QuadraticEquationAlgebra (e11BaseQuarticMonomial R) :=
  (e11OriginalLocalConeBinomialAlgebraEquiv R).trans (e11QuadraticEquationQuotientEquiv R)

theorem e11OriginalLocalConeEquationEquiv_symm_monomial
    (a : e11EvenExponentSubmonoid) (n : ℕ) (r : R) :
    (e11OriginalLocalConeEquationEquiv R).symm
      (AdjoinRoot.mk _ (Polynomial.monomial n (AddMonoidAlgebra.single a r))) =
    (e11OriginalLocalConeBinomialAlgebraEquiv R).symm
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
        (AddMonoidAlgebra.single (a, n) r)) := by
  apply (e11OriginalLocalConeEquationEquiv R).injective
  rw [AlgEquiv.apply_symm_apply]
  change _ = e11QuadraticEquationQuotientEquiv R
    (e11OriginalLocalConeBinomialAlgebraEquiv R
      ((e11OriginalLocalConeBinomialAlgebraEquiv R).symm _))
  rw [AlgEquiv.apply_symm_apply]
  change _ = Ideal.Quotient.mk (e11ChartEquationIdeal R)
    (e11FreeAlgebraEquivPolynomial R (AddMonoidAlgebra.single (a, n) r))
  rw [e11FreeAlgebraEquivPolynomial_single]
  rfl

/-- The coefficient map obtained from the existing literal quadratic equation. -/
def e11QuadraticCoefficientToConeHom :
    E11EvenBaseAlgebra R →+* AddMonoidAlgebra R E11OriginalLocalDualSemigroup :=
  (e11OriginalLocalConeEquationEquiv R).symm.toRingHom.comp
    (algebraMap (E11EvenBaseAlgebra R) _)

theorem e11QuadraticCoefficientToConeHom_single (a : e11EvenExponentSubmonoid) (r : R) :
    e11QuadraticCoefficientToConeHom R (AddMonoidAlgebra.single a r) =
    (e11OriginalLocalConeBinomialAlgebraEquiv R).symm
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R)
        (AddMonoidAlgebra.single (a, 0) r)) := by
  change (e11OriginalLocalConeEquationEquiv R).symm
    (AdjoinRoot.mk _ (Polynomial.C (AddMonoidAlgebra.single a r))) = _
  exact (congrArg (fun p => (e11OriginalLocalConeEquationEquiv R).symm
    (AdjoinRoot.mk _ p))
    (Polynomial.monomial_zero_left (a := AddMonoidAlgebra.single a r)).symm).trans
      (e11OriginalLocalConeEquationEquiv_symm_monomial R a 0 r)

/-- The mu_2 action fixes the entire coefficient algebra, not only its generators. -/
theorem e11CharacterTwist_fixes_coefficientHom (w : Rˣ) (hw : w ^ 2 = 1) :
    (gradedMonoidTwist e11OriginalCharacterDegree w).toRingHom.comp
      (e11QuadraticCoefficientToConeHom R) = e11QuadraticCoefficientToConeHom R := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    change gradedMonoidTwist e11OriginalCharacterDegree w
      (e11QuadraticCoefficientToConeHom R (AddMonoidAlgebra.single 0 r)) = _
    rw [e11QuadraticCoefficientToConeHom_single, e11CharacterTwist_quadratic_coefficient R w hw]
    exact (e11QuadraticCoefficientToConeHom_single R 0 r).symm
  · intro a
    change gradedMonoidTwist e11OriginalCharacterDegree w
      (e11QuadraticCoefficientToConeHom R (AddMonoidAlgebra.single a 1)) = _
    rw [e11QuadraticCoefficientToConeHom_single, e11CharacterTwist_quadratic_coefficient R w hw]
    exact (e11QuadraticCoefficientToConeHom_single R a 1).symm

def e11EquationCharacterRingEquiv (w : Rˣ) :
    QuadraticEquationAlgebra (e11BaseQuarticMonomial R) ≃+*
      QuadraticEquationAlgebra (e11BaseQuarticMonomial R) :=
  (e11OriginalLocalConeEquationEquiv R).symm.toRingEquiv.trans
    ((gradedMonoidTwist e11OriginalCharacterDegree w).toRingEquiv.trans
      (e11OriginalLocalConeEquationEquiv R).toRingEquiv)

/-- Transport of the toric character is an algebra automorphism over the
literal even coefficient ring when the character has square one. -/
def e11EquationCharacterAlgEquiv (w : Rˣ) (hw : w ^ 2 = 1) :
    QuadraticEquationAlgebra (e11BaseQuarticMonomial R) ≃ₐ[E11EvenBaseAlgebra R]
      QuadraticEquationAlgebra (e11BaseQuarticMonomial R) :=
  { e11EquationCharacterRingEquiv R w with
    commutes' := fun a => by
      have h := RingHom.congr_fun (e11CharacterTwist_fixes_coefficientHom R w hw) a
      change gradedMonoidTwist e11OriginalCharacterDegree w
        ((e11OriginalLocalConeEquationEquiv R).symm (algebraMap _ _ a)) =
          (e11OriginalLocalConeEquationEquiv R).symm (algebraMap _ _ a) at h
      change (e11OriginalLocalConeEquationEquiv R)
        (gradedMonoidTwist e11OriginalCharacterDegree w
          ((e11OriginalLocalConeEquationEquiv R).symm (algebraMap _ _ a))) = _
      rw [h, AlgEquiv.apply_symm_apply] }

theorem e11OriginalLocalConeEquationEquiv_baseMonomial :
    e11OriginalLocalConeEquationEquiv R (e11OriginalLocalBaseMonomial R) =
      AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (e11BaseQuarticMonomial R)) := by
  change e11QuadraticEquationQuotientEquiv R
    (e11OriginalLocalConeBinomialAlgebraEquiv R (e11OriginalLocalBaseMonomial R)) = _
  erw [e11OriginalLocalConeBinomialAlgebraEquiv_baseMonomial]
  change AdjoinRoot.mk _
    (e11FreeAlgebraEquivPolynomial R (AddMonoidAlgebra.single (0, 1) 1)) = _
  rw [e11FreeAlgebraEquivPolynomial_single]
  simp only [← AddMonoidAlgebra.one_def, ← Polynomial.X_pow_eq_monomial, pow_one]
  rfl

theorem e11EquationCharacterAlgEquiv_root (w : Rˣ) (hw : w ^ 2 = 1) :
    e11EquationCharacterAlgEquiv R w hw (AdjoinRoot.root _) =
      algebraMap R _ (w : R) * AdjoinRoot.root _ := by
  change e11OriginalLocalConeEquationEquiv R
    (gradedMonoidTwist e11OriginalCharacterDegree w
      ((e11OriginalLocalConeEquationEquiv R).symm (AdjoinRoot.root _))) = _
  rw [← e11OriginalLocalConeEquationEquiv_baseMonomial R, AlgEquiv.symm_apply_apply,
    e11CharacterTwist_parameter, map_mul, AlgEquiv.commutes]

theorem e11CharacterScaleCondition (w : Rˣ) (hw : w ^ 2 = 1) :
    (algebraMap R (E11EvenBaseAlgebra R) (w : R)) ^ 2 *
      e11BaseQuarticMonomial R = e11BaseQuarticMonomial R := by
  have h : (w : R) ^ 2 = 1 := congrArg Units.val hw
  rw [← map_pow, h, map_one, one_mul]

/-- Exact identification with the root-scaling isomorphism already used for
quadratic normalization, not just agreement of exponent counts. -/
theorem e11EquationCharacterAlgEquiv_eq_scale (w : Rˣ) (hw : w ^ 2 = 1) :
    e11EquationCharacterAlgEquiv R w hw =
      quadraticEquationScaleEquiv (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w)
        (e11BaseQuarticMonomial R) (e11BaseQuarticMonomial R)
          (e11CharacterScaleCondition R w hw) := by
  apply AlgEquiv.coe_algHom_injective
  apply AdjoinRoot.algHom_ext
  change e11EquationCharacterAlgEquiv R w hw (AdjoinRoot.root _) =
    quadraticEquationScaleEquiv _ _ _ (e11CharacterScaleCondition R w hw) (AdjoinRoot.root _)
  exact (e11EquationCharacterAlgEquiv_root R w hw).trans <|
    Eq.trans rfl <| (quadraticEquationScaleEquiv_root
      (Units.map (algebraMap R (E11EvenBaseAlgebra R)).toMonoidHom w)
      (e11BaseQuarticMonomial R) (e11BaseQuarticMonomial R)
      (e11CharacterScaleCondition R w hw)).symm

end
end E11Paper1

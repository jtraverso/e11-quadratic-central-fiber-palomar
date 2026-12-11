module

public import E11Paper1.QuadraticFixedRingSpectra
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Literal equations of the smooth quadratic charts

The free monoid `(Fin r → ℕ) × ℕ` is the exponent monoid for the variables
`xᵢ` and one additional variable `s`.  This file identifies its monoid
algebra with the corresponding multivariate polynomial ring and proves that
the certified defining binomial is literally `s² - ∏ i, xᵢ`.
-/

noncomputable def smoothFreeMonoidOptionFinsuppEquiv (r : ℕ) :
    SmoothQuadraticFreeMonoid r ≃+ (Option (Fin r) →₀ ℕ) where
  toFun u := Finsupp.equivFunOnFinite.symm fun o =>
    match o with
    | none => u.2
    | some i => u.1 i
  invFun b := (fun i => b (some i), b none)
  left_inv u := by
    apply Prod.ext
    · funext i
      rfl
    · rfl
  right_inv b := by
    apply Finsupp.ext
    intro o
    cases o <;> rfl
  map_add' u v := by
    apply Finsupp.ext
    intro o
    cases o <;> rfl

noncomputable def smoothFreeAlgebraEquivPolynomial
    (R : Type*) [CommRing R] (r : ℕ) :
    AddMonoidAlgebra R (SmoothQuadraticFreeMonoid r) ≃ₐ[R]
      MvPolynomial (Option (Fin r)) R :=
  AddMonoidAlgebra.domCongr R R (smoothFreeMonoidOptionFinsuppEquiv r)

def smoothChartEquationPolynomial
    (R : Type*) [CommRing R] (r : ℕ) :
    MvPolynomial (Option (Fin r)) R :=
  MvPolynomial.X none ^ 2 - ∏ i : Fin r, MvPolynomial.X (some i)

theorem smoothFreeMonoidOptionFinsuppEquiv_relationRight (r : ℕ) :
    smoothFreeMonoidOptionFinsuppEquiv r (smoothFreeRelationRight r) =
      Finsupp.single none 2 := by
  apply Finsupp.ext
  intro o
  cases o <;> simp [smoothFreeMonoidOptionFinsuppEquiv,
    smoothFreeRelationRight]

theorem smoothFreeMonoidOptionFinsuppEquiv_relationLeft (r : ℕ) :
    smoothFreeMonoidOptionFinsuppEquiv r (smoothFreeRelationLeft r) =
      ∑ i : Fin r, Finsupp.single (some i) 1 := by
  apply Finsupp.ext
  intro o
  cases o with
  | none => simp [smoothFreeMonoidOptionFinsuppEquiv, smoothFreeRelationLeft]
  | some j =>
      classical
      simp [smoothFreeMonoidOptionFinsuppEquiv, smoothFreeRelationLeft,
        Finsupp.single_apply]

theorem smoothFreeAlgebraEquivPolynomial_definingBinomial
    (R : Type*) [CommRing R] (r : ℕ) :
    smoothFreeAlgebraEquivPolynomial R r
        (smoothQuadraticDefiningBinomial R r) =
      smoothChartEquationPolynomial R r := by
  rw [smoothQuadraticDefiningBinomial, map_sub]
  change (AddMonoidAlgebra.domCongr R R
      (smoothFreeMonoidOptionFinsuppEquiv r))
        (AddMonoidAlgebra.single (smoothFreeRelationRight r) (1 : R)) -
      (AddMonoidAlgebra.domCongr R R
      (smoothFreeMonoidOptionFinsuppEquiv r))
        (AddMonoidAlgebra.single (smoothFreeRelationLeft r) (1 : R)) = _
  rw [AddMonoidAlgebra.domCongr_single,
    AddMonoidAlgebra.domCongr_single]
  change MvPolynomial.monomial
      (smoothFreeMonoidOptionFinsuppEquiv r (smoothFreeRelationRight r)) (1 : R) -
    MvPolynomial.monomial
      (smoothFreeMonoidOptionFinsuppEquiv r (smoothFreeRelationLeft r)) (1 : R) = _
  rw [smoothFreeMonoidOptionFinsuppEquiv_relationRight,
    smoothFreeMonoidOptionFinsuppEquiv_relationLeft]
  rw [← MvPolynomial.X_pow_eq_monomial]
  rw [MvPolynomial.monomial_sum_one]
  rfl

def smoothChartEquationIdeal
    (R : Type*) [CommRing R] (r : ℕ) :
    Ideal (MvPolynomial (Option (Fin r)) R) :=
  Ideal.span {smoothChartEquationPolynomial R r}

theorem smoothChartEquationIdeal_eq_map_binomialIdeal
    (R : Type*) [CommRing R] (r : ℕ) :
    smoothChartEquationIdeal R r =
      (smoothQuadraticBinomialIdeal R r).map
        (smoothFreeAlgebraEquivPolynomial R r).toRingHom := by
  rw [smoothChartEquationIdeal, smoothQuadraticBinomialIdeal, Ideal.map_span]
  congr 1
  ext p
  simp [smoothFreeAlgebraEquivPolynomial_definingBinomial]

noncomputable def smoothQuadraticEquationQuotientEquiv
    (R : Type*) [CommRing R] (r : ℕ) :
    ((AddMonoidAlgebra R (SmoothQuadraticFreeMonoid r)) ⧸
        smoothQuadraticBinomialIdeal R r) ≃ₐ[R]
      (MvPolynomial (Option (Fin r)) R ⧸
        smoothChartEquationIdeal R r) :=
  Ideal.quotientEquivAlg
    (smoothQuadraticBinomialIdeal R r)
    (smoothChartEquationIdeal R r)
    (smoothFreeAlgebraEquivPolynomial R r)
    (smoothChartEquationIdeal_eq_map_binomialIdeal R r)

/-- The literal hypersurface equation from Section 12 of the manuscript is
the fixed ring of the determinant-one sign action. -/
noncomputable def smoothChartEquationQuotientEquivFixed {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    (MvPolynomial (Option (Fin r)) ℂ ⧸
        smoothChartEquationIdeal ℂ r) ≃ₐ[ℂ]
      smoothPolynomialInvariantSubalgebra r :=
  (smoothQuadraticEquationQuotientEquiv ℂ r).symm.trans
    (smoothQuadraticBinomialQuotientEquivFixed hcharacter)

theorem smoothChartEquationQuotient_isIntegrallyClosed {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    IsIntegrallyClosed
      (MvPolynomial (Option (Fin r)) ℂ ⧸
        smoothChartEquationIdeal ℂ r) := by
  letI : IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ (SmoothQuadraticFreeMonoid r)) ⧸
        smoothQuadraticBinomialIdeal ℂ r) :=
    smoothQuadraticBinomialQuotient_isIntegrallyClosed hcharacter
  exact IsIntegrallyClosed.of_equiv
    (smoothQuadraticEquationQuotientEquiv ℂ r).toRingEquiv

noncomputable def smoothChartEquationQuotientEquivFixedOne :=
  smoothChartEquationQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_one

noncomputable def smoothChartEquationQuotientEquivFixedTwo :=
  smoothChartEquationQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_two

noncomputable def smoothChartEquationQuotientEquivFixedThree :=
  smoothChartEquationQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_three

noncomputable def smoothChartEquationQuotientEquivFixedFour :=
  smoothChartEquationQuotientEquivFixed
    smooth_invariant_action_iff_common_parity_four

theorem smoothChartEquationQuotientOne_isIntegrallyClosed :
    IsIntegrallyClosed
      (MvPolynomial (Option (Fin 1)) ℂ ⧸
        smoothChartEquationIdeal ℂ 1) :=
  smoothChartEquationQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_one

theorem smoothChartEquationQuotientTwo_isIntegrallyClosed :
    IsIntegrallyClosed
      (MvPolynomial (Option (Fin 2)) ℂ ⧸
        smoothChartEquationIdeal ℂ 2) :=
  smoothChartEquationQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_two

theorem smoothChartEquationQuotientThree_isIntegrallyClosed :
    IsIntegrallyClosed
      (MvPolynomial (Option (Fin 3)) ℂ ⧸
        smoothChartEquationIdeal ℂ 3) :=
  smoothChartEquationQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_three

theorem smoothChartEquationQuotientFour_isIntegrallyClosed :
    IsIntegrallyClosed
      (MvPolynomial (Option (Fin 4)) ℂ ⧸
        smoothChartEquationIdeal ℂ 4) :=
  smoothChartEquationQuotient_isIntegrallyClosed
    smooth_invariant_action_iff_common_parity_four

noncomputable def smoothChartEquationFixedSpecIso {r : ℕ}
    [Nonempty (Fin r)]
    (hcharacter : ∀ b : Fin r → Fin 2,
      SmoothInvariantResidueByAction b ↔ SmoothKummerResidue r b) :
    AlgebraicGeometry.Scheme.Spec.obj
        (Opposite.op (CommRingCat.of
          (MvPolynomial (Option (Fin r)) ℂ ⧸
            smoothChartEquationIdeal ℂ r))) ≅
      AlgebraicGeometry.Scheme.Spec.obj
        (Opposite.op (CommRingCat.of
          (smoothPolynomialInvariantSubalgebra r))) :=
  (AlgebraicGeometry.Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (smoothChartEquationQuotientEquivFixed hcharacter).toRingEquiv).op).symm

noncomputable def smoothChartEquationFixedSpecIsoOne :=
  smoothChartEquationFixedSpecIso
    smooth_invariant_action_iff_common_parity_one

noncomputable def smoothChartEquationFixedSpecIsoTwo :=
  smoothChartEquationFixedSpecIso
    smooth_invariant_action_iff_common_parity_two

noncomputable def smoothChartEquationFixedSpecIsoThree :=
  smoothChartEquationFixedSpecIso
    smooth_invariant_action_iff_common_parity_three

noncomputable def smoothChartEquationFixedSpecIsoFour :=
  smoothChartEquationFixedSpecIso
    smooth_invariant_action_iff_common_parity_four

/-! ## The E11 equation over the even invariant base -/

local instance : DecidableEq e11EvenExponentSubmonoid := Classical.decEq _

def E11EvenBaseAlgebra (R : Type*) [CommRing R] :=
  AddMonoidAlgebra R e11EvenExponentSubmonoid

instance (R : Type*) [CommRing R] : CommRing (E11EvenBaseAlgebra R) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra R e11EvenExponentSubmonoid))

instance (R : Type*) [CommRing R] : Algebra R (E11EvenBaseAlgebra R) :=
  inferInstanceAs (Algebra R (AddMonoidAlgebra R e11EvenExponentSubmonoid))

noncomputable def e11FreeAlgebraEquivPolynomial
    (R : Type*) [CommRing R] :
    AddMonoidAlgebra R E11QuadraticFreeMonoid ≃ₐ[R]
      Polynomial (E11EvenBaseAlgebra R) :=
  ((AddMonoidAlgebra.domCongr R R
      (AddEquiv.prodComm :
        (e11EvenExponentSubmonoid × ℕ) ≃+
          (ℕ × e11EvenExponentSubmonoid))).trans
    (AddMonoidAlgebra.curryAlgEquiv R)).trans
      ((Polynomial.toFinsuppIsoAlg
        (E11EvenBaseAlgebra R)).symm.restrictScalars R)

theorem e11FreeAlgebraEquivPolynomial_single
    (R : Type*) [CommRing R]
    (a : e11EvenExponentSubmonoid) (n : ℕ) (c : R) :
    e11FreeAlgebraEquivPolynomial R (AddMonoidAlgebra.single (a, n) c) =
      Polynomial.monomial n
        (AddMonoidAlgebra.single a c : E11EvenBaseAlgebra R) := by
  change (Polynomial.toFinsuppIsoAlg (E11EvenBaseAlgebra R)).symm
    (AddMonoidAlgebra.curryAlgEquiv R
      (AddMonoidAlgebra.domCongr R R
        (AddEquiv.prodComm : (e11EvenExponentSubmonoid × ℕ) ≃+
          (ℕ × e11EvenExponentSubmonoid))
        (AddMonoidAlgebra.single (a, n) c))) = _
  rw [AddMonoidAlgebra.domCongr_single, AddEquiv.coe_prodComm,
    Prod.swap_prod_mk, AddMonoidAlgebra.curryAlgEquiv_single]
  change (⟨AddMonoidAlgebra.single n
      (AddMonoidAlgebra.single a c : E11EvenBaseAlgebra R)⟩ :
        Polynomial (E11EvenBaseAlgebra R)) = _
  exact Polynomial.ofFinsupp_single n
    (AddMonoidAlgebra.single a c : E11EvenBaseAlgebra R)

def e11BaseQuarticMonomial (R : Type*) [CommRing R] :
    E11EvenBaseAlgebra R :=
  AddMonoidAlgebra.single e11EvenAllOne 1

def e11ChartEquationPolynomial (R : Type*) [CommRing R] :
    Polynomial (E11EvenBaseAlgebra R) :=
  Polynomial.X ^ 2 - Polynomial.C (e11BaseQuarticMonomial R)

theorem e11FreeAlgebraEquivPolynomial_definingBinomial
    (R : Type*) [CommRing R] :
    e11FreeAlgebraEquivPolynomial R
        (e11QuadraticDefiningBinomial R) =
      e11ChartEquationPolynomial R := by
  rw [e11QuadraticDefiningBinomial, map_sub]
  rw [e11FreeAlgebraEquivPolynomial_single,
    e11FreeAlgebraEquivPolynomial_single]
  change Polynomial.monomial 2
      (AddMonoidAlgebra.single 0 (1 : R) : E11EvenBaseAlgebra R) -
    Polynomial.monomial 0
      (AddMonoidAlgebra.single e11EvenAllOne (1 : R) : E11EvenBaseAlgebra R) = _
  rw [← AddMonoidAlgebra.one_def]
  simp [e11BaseQuarticMonomial, e11ChartEquationPolynomial,
    Polynomial.X_pow_eq_monomial]
  rfl

def e11ChartEquationIdeal (R : Type*) [CommRing R] :
    Ideal (Polynomial (E11EvenBaseAlgebra R)) :=
  Ideal.span {e11ChartEquationPolynomial R}

theorem e11ChartEquationIdeal_eq_map_binomialIdeal
    (R : Type*) [CommRing R] :
    e11ChartEquationIdeal R =
      (e11QuadraticBinomialIdeal R).map
        (e11FreeAlgebraEquivPolynomial R).toRingHom := by
  rw [e11ChartEquationIdeal, e11QuadraticBinomialIdeal, Ideal.map_span]
  congr 1
  ext p
  simp [e11FreeAlgebraEquivPolynomial_definingBinomial]

noncomputable def e11QuadraticEquationQuotientEquiv
    (R : Type*) [CommRing R] :
    ((AddMonoidAlgebra R E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal R) ≃ₐ[R]
      (Polynomial (E11EvenBaseAlgebra R) ⧸
        e11ChartEquationIdeal R) :=
  Ideal.quotientEquivAlg
    (e11QuadraticBinomialIdeal R)
    (e11ChartEquationIdeal R)
    (e11FreeAlgebraEquivPolynomial R)
    (e11ChartEquationIdeal_eq_map_binomialIdeal R)

/-- The literal equation `A_E[s]/(s²-q)` from Section 13 is the fixed ring
of the certified sixteen-element E11 action. -/
noncomputable def e11ChartEquationQuotientEquivFixed :
    (Polynomial (E11EvenBaseAlgebra ℂ) ⧸
        e11ChartEquationIdeal ℂ) ≃ₐ[ℂ]
      e11PolynomialInvariantSubalgebra :=
  (e11QuadraticEquationQuotientEquiv ℂ).symm.trans
    e11QuadraticBinomialQuotientEquivFixed

theorem e11ChartEquationQuotient_isIntegrallyClosed :
    IsIntegrallyClosed
      (Polynomial (E11EvenBaseAlgebra ℂ) ⧸
        e11ChartEquationIdeal ℂ) := by
  letI : IsIntegrallyClosed
      ((AddMonoidAlgebra ℂ E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal ℂ) :=
    e11QuadraticBinomialQuotient_isIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv
    (e11QuadraticEquationQuotientEquiv ℂ).toRingEquiv

noncomputable def e11ChartEquationFixedSpecIso :
    AlgebraicGeometry.Scheme.Spec.obj
        (Opposite.op (CommRingCat.of
          (Polynomial (E11EvenBaseAlgebra ℂ) ⧸
            e11ChartEquationIdeal ℂ))) ≅
      AlgebraicGeometry.Scheme.Spec.obj
        (Opposite.op (CommRingCat.of
          e11PolynomialInvariantSubalgebra)) :=
  (AlgebraicGeometry.Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      e11ChartEquationQuotientEquivFixed.toRingEquiv).op).symm

end

end E11Paper1

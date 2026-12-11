module

public import E11Paper1.D1RawPencilSource
public import Mathlib.RingTheory.Localization.LocalizationLocalization

@[expose] public section

namespace E11Paper1
noncomputable section

set_option synthInstance.maxHeartbeats 200000

/-- Evaluation at the actual origin extends because the sparse coefficient is 1 there. -/
def e11RawOpenOriginHom : E11RawSparseCoefficientOpen →+* ℂ :=
  IsLocalization.Away.lift e11RawSparseLocalCoefficient
    (show IsUnit (e11RawOriginHom e11RawSparseLocalCoefficient) by
      rw [e11RawSparseLocalCoefficient_origin]; exact isUnit_one)

theorem e11RawOpenOriginHom_coeff (a : E11EvenBaseAlgebra ℂ) :
    e11RawOpenOriginHom
      (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen a) =
      e11RawOriginHom a :=
  IsLocalization.Away.lift_eq _ _ a

def e11RawOriginPrime : Ideal (E11EvenBaseAlgebra ℂ) :=
  RingHom.ker e11RawOriginHom

instance e11RawOriginPrime_isPrime : e11RawOriginPrime.IsPrime :=
  RingHom.ker_isPrime e11RawOriginHom

def e11RawOpenOriginPrime : Ideal E11RawSparseCoefficientOpen :=
  RingHom.ker e11RawOpenOriginHom

instance e11RawOpenOriginPrime_isPrime : e11RawOpenOriginPrime.IsPrime :=
  RingHom.ker_isPrime e11RawOpenOriginHom

theorem e11RawOpenOriginPrime_comap :
    e11RawOpenOriginPrime.comap
      (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen) =
      e11RawOriginPrime := by
  ext a
  change e11RawOpenOriginHom (algebraMap _ _ a) = 0 ↔ e11RawOriginHom a = 0
  rw [e11RawOpenOriginHom_coeff]

def e11RawPencilOriginHom : E11RawSparsePencilChart →+* ℂ :=
  e11RawOpenOriginHom.comp e11RawSparsePencilGraphEquiv.toRingHom

def e11RawPencilOriginPrime : Ideal E11RawSparsePencilChart :=
  e11RawOpenOriginPrime.comap e11RawSparsePencilGraphEquiv.toRingHom

instance e11RawPencilOriginPrime_isPrime : e11RawPencilOriginPrime.IsPrime :=
  Ideal.comap_isPrime _ _

theorem e11RawPencilOriginPrime_eq_ker :
    e11RawPencilOriginPrime = RingHom.ker e11RawPencilOriginHom := rfl

theorem e11RawPencilOrigin_parameter :
    e11RawPencilOriginHom (Ideal.Quotient.mk _ Polynomial.X) = 0 := by
  change e11RawOpenOriginHom
    (e11RawSparsePencilGraphEquiv (Ideal.Quotient.mk _ Polynomial.X)) = 0
  rw [e11RawSparsePencilGraphEquiv_parameter, map_neg, map_mul]
  have hq : e11RawOpenOriginHom e11RawLocalizedQuartic = 0 := by
    rw [e11RawLocalizedQuartic, e11RawOpenOriginHom_coeff, e11RawQuartic_origin]
  rw [hq, mul_zero, neg_zero]

theorem e11RawPencilOrigin_quartic :
    e11RawPencilOriginHom
      (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart
        e11RawLocalizedQuartic) = 0 := by
  change e11RawOpenOriginHom (e11RawSparsePencilGraphEquiv _) = 0
  rw [e11RawSparsePencilGraphEquiv_quartic,
    e11RawLocalizedQuartic, e11RawOpenOriginHom_coeff, e11RawQuartic_origin]

/-- Localization of a ring isomorphism at the corresponding actual prime. -/
def rawPointedRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : Ideal S) [p.IsPrime] :
    Localization.AtPrime (p.comap e.toRingHom) ≃+* Localization.AtPrime p :=
  IsLocalization.ringEquivOfRingEquiv
    (M := (p.comap e.toRingHom).primeCompl) (T := p.primeCompl) _ _ e (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change e (e.symm y) ∉ p
      simpa using hy)

theorem rawPointedRingEquiv_coeff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (p : Ideal S) [p.IsPrime] (a : R) :
    rawPointedRingEquiv e p
      (algebraMap R (Localization.AtPrime (p.comap e.toRingHom)) a) =
      algebraMap S (Localization.AtPrime p) (e a) :=
  by unfold rawPointedRingEquiv; exact IsLocalization.ringEquivOfRingEquiv_eq _ a

abbrev E11RawPencilOriginLocalRing := Localization.AtPrime e11RawPencilOriginPrime
abbrev E11RawOpenOriginLocalRing := Localization.AtPrime e11RawOpenOriginPrime
abbrev E11RawOriginLocalRing := Localization.AtPrime e11RawOriginPrime

def e11RawPencilPointedGraphEquiv :
    E11RawPencilOriginLocalRing ≃+* E11RawOpenOriginLocalRing :=
  rawPointedRingEquiv e11RawSparsePencilGraphEquiv.toRingEquiv e11RawOpenOriginPrime

theorem e11RawPencilPointedGraphEquiv_coeff (a : E11RawSparsePencilChart) :
    e11RawPencilPointedGraphEquiv
      (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing a) =
      algebraMap E11RawSparseCoefficientOpen E11RawOpenOriginLocalRing
        (e11RawSparsePencilGraphEquiv a) :=
  rawPointedRingEquiv_coeff e11RawSparsePencilGraphEquiv.toRingEquiv
    e11RawOpenOriginPrime a

instance e11RawOpenOriginLocalRing_isLocalization :
    IsLocalization.AtPrime E11RawOpenOriginLocalRing e11RawOriginPrime := by
  have h : (e11RawOpenOriginPrime.comap
      (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen)).primeCompl =
      e11RawOriginPrime.primeCompl := by
    ext a
    change a ∉ e11RawOpenOriginPrime.comap
      (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen) ↔
      a ∉ e11RawOriginPrime
    rw [e11RawOpenOriginPrime_comap]
  change IsLocalization e11RawOriginPrime.primeCompl E11RawOpenOriginLocalRing
  rw [← h]
  infer_instance

/-- Inverting the sparse coefficient does not change the stalk at the origin. -/
def e11RawOpenOriginLocalEquiv :
    E11RawOpenOriginLocalRing ≃+* E11RawOriginLocalRing :=
  (IsLocalization.algEquiv e11RawOriginPrime.primeCompl
    E11RawOpenOriginLocalRing E11RawOriginLocalRing).toRingEquiv

theorem e11RawOpenOriginLocalEquiv_coeff (a : E11EvenBaseAlgebra ℂ) :
    e11RawOpenOriginLocalEquiv
      (algebraMap E11RawSparseCoefficientOpen E11RawOpenOriginLocalRing
        (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen a)) =
      algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing a := by
  rw [← IsScalarTower.algebraMap_apply]
  exact (IsLocalization.algEquiv e11RawOriginPrime.primeCompl
    E11RawOpenOriginLocalRing E11RawOriginLocalRing).commutes a

def e11RawPencilOriginLocalEquiv :
    E11RawPencilOriginLocalRing ≃+* E11RawOriginLocalRing :=
  e11RawPencilPointedGraphEquiv.trans e11RawOpenOriginLocalEquiv

def e11RawOriginParameterUnit : E11RawOriginLocalRingˣ :=
  e11RawSparseCoefficientUnit.map
    (e11RawOpenOriginLocalEquiv.toMonoidHom.comp
      (algebraMap E11RawSparseCoefficientOpen E11RawOpenOriginLocalRing).toMonoidHom)

theorem e11RawPencilOriginLocalEquiv_quartic :
    e11RawPencilOriginLocalEquiv
      (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart
          e11RawLocalizedQuartic)) =
      algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing
        (e11BaseQuarticMonomial ℂ) := by
  change e11RawOpenOriginLocalEquiv (e11RawPencilPointedGraphEquiv _) = _
  rw [e11RawPencilPointedGraphEquiv_coeff, e11RawSparsePencilGraphEquiv_quartic]
  exact e11RawOpenOriginLocalEquiv_coeff _

theorem e11RawPencilOriginLocalEquiv_parameter :
    e11RawPencilOriginLocalEquiv
      (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (Ideal.Quotient.mk _ Polynomial.X)) =
      -((↑e11RawOriginParameterUnit⁻¹ : E11RawOriginLocalRing) *
        algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing
          (e11BaseQuarticMonomial ℂ)) := by
  change e11RawOpenOriginLocalEquiv (e11RawPencilPointedGraphEquiv _) = _
  rw [e11RawPencilPointedGraphEquiv_coeff, e11RawSparsePencilGraphEquiv_parameter,
    map_neg, map_mul, map_neg, map_mul]
  rw [e11RawLocalizedQuartic, e11RawOpenOriginLocalEquiv_coeff]
  rfl

def e11RawFixedOriginHom : e11EvenPolynomialInvariantSubalgebra →+* ℂ :=
  MvPolynomial.constantCoeff.comp e11EvenPolynomialInvariantSubalgebra.val.toRingHom

def e11RawFixedOriginPrime : Ideal e11EvenPolynomialInvariantSubalgebra :=
  RingHom.ker e11RawFixedOriginHom

instance e11RawFixedOriginPrime_isPrime : e11RawFixedOriginPrime.IsPrime :=
  RingHom.ker_isPrime e11RawFixedOriginHom

abbrev E11RawFixedOriginLocalRing := Localization.AtPrime e11RawFixedOriginPrime

/-- The target is the stalk of the literal simultaneous-sign invariant ring. -/
def e11RawOriginFixedLocalEquiv : E11RawOriginLocalRing ≃+* E11RawFixedOriginLocalRing :=
  rawPointedRingEquiv e11EvenBaseAlgebraEquivFixed.toRingEquiv e11RawFixedOriginPrime

theorem e11RawOriginFixedLocalEquiv_coeff (a : E11EvenBaseAlgebra ℂ) :
    e11RawOriginFixedLocalEquiv
      (algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing a) =
      algebraMap e11EvenPolynomialInvariantSubalgebra E11RawFixedOriginLocalRing
        (e11EvenBaseAlgebraEquivFixed a) :=
  rawPointedRingEquiv_coeff e11EvenBaseAlgebraEquivFixed.toRingEquiv
    e11RawFixedOriginPrime a

def e11RawPencilOriginFixedLocalEquiv :
    E11RawPencilOriginLocalRing ≃+* E11RawFixedOriginLocalRing :=
  e11RawPencilOriginLocalEquiv.trans e11RawOriginFixedLocalEquiv

theorem e11RawPencilOriginFixedLocalEquiv_quartic :
    e11RawPencilOriginFixedLocalEquiv
      (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart
          e11RawLocalizedQuartic)) =
      algebraMap e11EvenPolynomialInvariantSubalgebra E11RawFixedOriginLocalRing
        (e11EvenBaseAlgebraEquivFixed (e11BaseQuarticMonomial ℂ)) := by
  change e11RawOriginFixedLocalEquiv (e11RawPencilOriginLocalEquiv _) = _
  rw [e11RawPencilOriginLocalEquiv_quartic, e11RawOriginFixedLocalEquiv_coeff]

/-- Pointed local source, with the original parameter, not an abstract occurrence assumption. -/
theorem e11RawSparsePencil_pointed_local_source_complete :
    e11RawPencilOriginPrime = RingHom.ker e11RawPencilOriginHom ∧
    e11RawPencilOriginHom (Ideal.Quotient.mk _ Polynomial.X) = 0 ∧
    Nonempty (E11RawPencilOriginLocalRing ≃+* E11RawFixedOriginLocalRing) ∧
    e11RawPencilOriginLocalEquiv
      (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (Ideal.Quotient.mk _ Polynomial.X)) =
      -((↑e11RawOriginParameterUnit⁻¹ : E11RawOriginLocalRing) *
        algebraMap (E11EvenBaseAlgebra ℂ) E11RawOriginLocalRing
          (e11BaseQuarticMonomial ℂ)) :=
  ⟨e11RawPencilOriginPrime_eq_ker, e11RawPencilOrigin_parameter,
    ⟨e11RawPencilOriginFixedLocalEquiv⟩, e11RawPencilOriginLocalEquiv_parameter⟩

end
end E11Paper1


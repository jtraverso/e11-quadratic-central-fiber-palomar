module

public import E11Paper1.D1PointedLocalSource
public import E11Paper1.LocalizationQuotientCommutation
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
attribute [local instance] Polynomial.algebra
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/- This is the UNLOCALIZED pencil on the original E11 affine cone.
   The complete global toric pencil is not constructed or assumed here. -/

def rawAffinePencilPolynomial {R : Type} [CommRing R] (a b : R) : R[X] :=
  C a + X * C b

abbrev RawAffinePencilAlgebra {R : Type} [CommRing R] (a b : R) :=
  R[X] ⧸ Ideal.span {rawAffinePencilPolynomial a b}

def rawAffinePencilCoefficient {R : Type} [CommRing R] (a b : R) :
    RawAffinePencilAlgebra a b := Ideal.Quotient.mk _ (C b)

abbrev RawAffinePencilCoefficientOpen {R : Type} [CommRing R] (a b : R) :=
  Localization.Away (rawAffinePencilCoefficient a b)

def rawAwayCoefficientUnit {R : Type} [CommRing R] (b : R) :
    (Localization.Away b)ˣ where
  val := algebraMap R (Localization.Away b) b
  inv := IsLocalization.Away.invSelf b
  val_inv := IsLocalization.Away.mul_invSelf b
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf b

instance rawPencilPolynomial_isLocalization (R : Type) [CommRing R] (b : R) :
    IsLocalization (Submonoid.powers (C b)) (Polynomial (Localization.Away b)) := by
  simpa only [Submonoid.map_powers] using
    (Polynomial.isLocalization (Submonoid.powers b) (Localization.Away b))

def rawPencilAmbientEquiv {R : Type} [CommRing R] (b : R) :
    Localization.Away (C b) ≃ₐ[R[X]] Polynomial (Localization.Away b) :=
  IsLocalization.algEquiv (Submonoid.powers (C b)) _ _

theorem rawPencilAmbientEquiv_map {R : Type} [CommRing R] (b : R) (f : R[X]) :
    rawPencilAmbientEquiv b (algebraMap R[X] (Localization.Away (C b)) f) =
      f.map (algebraMap R (Localization.Away b)) :=
  (rawPencilAmbientEquiv b).commutes f

theorem rawPencilAmbientIdeal_map {R : Type} [CommRing R] (a b : R) :
    Ideal.span (Set.singleton (rawPencilGraphPolynomial
      (algebraMap R (Localization.Away b) a) (rawAwayCoefficientUnit b))) =
      ((Ideal.span (Set.singleton (rawAffinePencilPolynomial a b))).map
        (algebraMap R[X] (Localization.Away (C b)))).map
          (rawPencilAmbientEquiv b).toRingHom := by
  rw [Ideal.map_span, Ideal.map_span]
  let p := rawAffinePencilPolynomial a b
  let f := algebraMap R[X] (Localization.Away (C b))
  let g := (rawPencilAmbientEquiv b).toRingHom
  have hg : g (f p) = rawPencilGraphPolynomial
      (algebraMap R (Localization.Away b) a) (rawAwayCoefficientUnit b) := by
    change rawPencilAmbientEquiv b (f p) = _
    dsimp only [f, p]
    rw [rawPencilAmbientEquiv_map]
    simp [rawAffinePencilPolynomial, rawPencilGraphPolynomial, rawAwayCoefficientUnit]
  apply congrArg Ideal.span
  calc
    _ = {g (f p)} := congrArg Set.singleton hg.symm
    _ = Set.image g {f p} := Set.image_singleton.symm
    _ = Set.image g (Set.image f {p}) := congrArg (Set.image g) Set.image_singleton.symm

/-- The localized ORIGINAL quotient is the already-certified graph chart. -/
def rawAffinePencilOpenGraphEquiv {R : Type} [CommRing R] (a b : R) :
    RawAffinePencilCoefficientOpen a b ≃+*
      RawPencilGraphAlgebra (algebraMap R (Localization.Away b) a)
        (rawAwayCoefficientUnit b) :=
  (localizationQuotientRingEquiv R[X]
    (Ideal.span {rawAffinePencilPolynomial a b}) (C b)).trans
      (Ideal.quotientEquivAlg _ _ (rawPencilAmbientEquiv b)
        (rawPencilAmbientIdeal_map a b)).toRingEquiv

theorem rawAffinePencilOpenGraphEquiv_mk {R : Type} [CommRing R]
    (a b : R) (f : R[X]) :
    rawAffinePencilOpenGraphEquiv a b
      (algebraMap (RawAffinePencilAlgebra a b) (RawAffinePencilCoefficientOpen a b)
        (Ideal.Quotient.mk _ f)) =
      Ideal.Quotient.mk _ (f.map (algebraMap R (Localization.Away b))) := by
  change Ideal.quotientEquivAlg _ _ (rawPencilAmbientEquiv b)
    (rawPencilAmbientIdeal_map a b)
    (localizationQuotientRingEquiv R[X] (Ideal.span {rawAffinePencilPolynomial a b})
      (C b) (algebraMap (RawAffinePencilAlgebra a b)
        (RawAffinePencilCoefficientOpen a b) (Ideal.Quotient.mk _ f))) = _
  have h := localizationQuotientRingEquiv_mk R[X]
    (Ideal.span {rawAffinePencilPolynomial a b}) (C b) f
  dsimp only [RawAffinePencilAlgebra, RawAffinePencilCoefficientOpen,
    rawAffinePencilCoefficient, LocalizedOriginalQuotient] at h ⊢
  exact (congrArg (fun z => Ideal.quotientEquivAlg _ _ (rawPencilAmbientEquiv b)
    (rawPencilAmbientIdeal_map a b) z) h).trans <|
      (Ideal.quotientEquivAlg_mk _ (rawPencilAmbientEquiv b)
        (rawPencilAmbientIdeal_map a b) _).trans <|
          congrArg (Ideal.Quotient.mk _) (rawPencilAmbientEquiv_map b f)

theorem rawAffinePencilOpenGraphEquiv_parameter {R : Type} [CommRing R] (a b : R) :
    rawAffinePencilOpenGraphEquiv a b
      (algebraMap (RawAffinePencilAlgebra a b) (RawAffinePencilCoefficientOpen a b)
        (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X := by
  rw [rawAffinePencilOpenGraphEquiv_mk, Polynomial.map_X]

theorem rawAffinePencilOpenGraphEquiv_coeff {R : Type} [CommRing R]
    (a b c : R) :
    rawAffinePencilOpenGraphEquiv a b
      (algebraMap (RawAffinePencilAlgebra a b) (RawAffinePencilCoefficientOpen a b)
        (Ideal.Quotient.mk _ (C c))) =
      algebraMap (Localization.Away b)
        (RawPencilGraphAlgebra (algebraMap R (Localization.Away b) a)
          (rawAwayCoefficientUnit b)) (algebraMap R (Localization.Away b) c) := by
  rw [rawAffinePencilOpenGraphEquiv_mk, Polynomial.map_C]
  rfl

abbrev E11RawAffinePencilAlgebra :=
  RawAffinePencilAlgebra (e11BaseQuarticMonomial ℂ) e11RawSparseLocalCoefficient

def e11RawAffinePencilCoefficient : E11RawAffinePencilAlgebra :=
  rawAffinePencilCoefficient (e11BaseQuarticMonomial ℂ) e11RawSparseLocalCoefficient

abbrev E11RawAffinePencilCoefficientOpen :=
  Localization.Away e11RawAffinePencilCoefficient

def e11RawAffinePencilOpenGraphEquiv :
    E11RawAffinePencilCoefficientOpen ≃+* E11RawSparsePencilChart :=
  rawAffinePencilOpenGraphEquiv (e11BaseQuarticMonomial ℂ) e11RawSparseLocalCoefficient

theorem e11RawAffinePencilOpenGraphEquiv_parameter :
    e11RawAffinePencilOpenGraphEquiv
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
        (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X :=
  rawAffinePencilOpenGraphEquiv_parameter _ _

theorem e11RawAffinePencilOpenGraphEquiv_coeff (c : E11EvenBaseAlgebra ℂ) :
    e11RawAffinePencilOpenGraphEquiv
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
        (Ideal.Quotient.mk _ (C c))) =
      algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart
        (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen c) :=
  rawAffinePencilOpenGraphEquiv_coeff _ _ c

def e11RawAffinePencilToGraphHom : E11RawAffinePencilAlgebra →+* E11RawSparsePencilChart :=
  e11RawAffinePencilOpenGraphEquiv.toRingHom.comp
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen)

def e11RawAffinePencilOriginHom : E11RawAffinePencilAlgebra →+* ℂ :=
  e11RawPencilOriginHom.comp e11RawAffinePencilToGraphHom

theorem e11RawAffinePencilOrigin_coefficient :
    e11RawAffinePencilOriginHom e11RawAffinePencilCoefficient = 1 := by
  change e11RawPencilOriginHom (e11RawAffinePencilOpenGraphEquiv
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
      (Ideal.Quotient.mk _ (C e11RawSparseLocalCoefficient)))) = 1
  rw [e11RawAffinePencilOpenGraphEquiv_coeff]
  change e11RawOpenOriginHom (e11RawSparsePencilGraphEquiv
    (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart _)) = 1
  rw [e11RawSparsePencilGraphEquiv.commutes]
  change e11RawOpenOriginHom
    (algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen
      e11RawSparseLocalCoefficient) = 1
  rw [e11RawOpenOriginHom_coeff,
    e11RawSparseLocalCoefficient_origin]

theorem e11RawAffinePencilOrigin_parameter :
    e11RawAffinePencilOriginHom (Ideal.Quotient.mk _ X) = 0 := by
  change e11RawPencilOriginHom (e11RawAffinePencilOpenGraphEquiv
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen
      (Ideal.Quotient.mk _ X))) = 0
  rw [e11RawAffinePencilOpenGraphEquiv_parameter, e11RawPencilOrigin_parameter]

def e11RawAffinePencilBasicOpen :
    Spec (CommRingCat.of E11RawAffinePencilCoefficientOpen) ⟶
      Spec (CommRingCat.of E11RawAffinePencilAlgebra) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen))

instance e11RawAffinePencilBasicOpen_isOpenImmersion :
    IsOpenImmersion e11RawAffinePencilBasicOpen := by
  unfold e11RawAffinePencilBasicOpen
  infer_instance

def e11RawAffinePencilGraphSpecIso :
    Spec (CommRingCat.of E11RawSparsePencilChart) ≅
      Spec (CommRingCat.of E11RawAffinePencilCoefficientOpen) :=
  Scheme.Spec.mapIso e11RawAffinePencilOpenGraphEquiv.toCommRingCatIso.op

def e11RawAffinePencilGraphOpen :
    Spec (CommRingCat.of E11RawSparsePencilChart) ⟶
      Spec (CommRingCat.of E11RawAffinePencilAlgebra) :=
  e11RawAffinePencilGraphSpecIso.hom ≫ e11RawAffinePencilBasicOpen

instance e11RawAffinePencilGraphOpen_isOpenImmersion :
    IsOpenImmersion e11RawAffinePencilGraphOpen := by
  unfold e11RawAffinePencilGraphOpen
  infer_instance

theorem e11RawAffinePencilGraphOpen_eq :
    e11RawAffinePencilGraphOpen =
      Spec.map (CommRingCat.ofHom e11RawAffinePencilToGraphHom) := by
  change Spec.map (CommRingCat.ofHom e11RawAffinePencilOpenGraphEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen)) = _
  rw [← Spec.map_comp]
  rfl

def e11RawAffinePencilOriginPrime : Ideal E11RawAffinePencilAlgebra :=
  RingHom.ker e11RawAffinePencilOriginHom

instance e11RawAffinePencilOriginPrime_isPrime : e11RawAffinePencilOriginPrime.IsPrime :=
  RingHom.ker_isPrime e11RawAffinePencilOriginHom

theorem e11RawAffinePencilOriginPrime_comap :
    e11RawPencilOriginPrime.comap e11RawAffinePencilToGraphHom =
      e11RawAffinePencilOriginPrime := rfl

theorem e11RawAffinePencilCoefficient_notMem_origin :
    e11RawAffinePencilCoefficient ∉ e11RawAffinePencilOriginPrime := by
  change e11RawAffinePencilOriginHom e11RawAffinePencilCoefficient ≠ 0
  rw [e11RawAffinePencilOrigin_coefficient]
  exact one_ne_zero

def e11RawPencilGraphOriginPoint : Spec (CommRingCat.of E11RawSparsePencilChart) :=
  ⟨e11RawPencilOriginPrime, e11RawPencilOriginPrime_isPrime⟩

def e11RawAffinePencilOriginPoint : Spec (CommRingCat.of E11RawAffinePencilAlgebra) :=
  ⟨e11RawAffinePencilOriginPrime, e11RawAffinePencilOriginPrime_isPrime⟩

theorem e11RawAffinePencilGraphOpen_origin :
    e11RawAffinePencilGraphOpen e11RawPencilGraphOriginPoint =
      e11RawAffinePencilOriginPoint := by
  rw [e11RawAffinePencilGraphOpen_eq]
  rfl

abbrev E11RawAffinePencilOriginLocalRing :=
  Localization.AtPrime e11RawAffinePencilOriginPrime

def e11RawAffinePencilOriginLocalToGraphEquiv :
    E11RawAffinePencilOriginLocalRing ≃+* E11RawPencilOriginLocalRing :=
  (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers e11RawAffinePencilCoefficient)
    (e11RawPencilOriginPrime.comap e11RawAffinePencilOpenGraphEquiv.toRingHom)).toRingEquiv.trans
      (rawPointedRingEquiv e11RawAffinePencilOpenGraphEquiv
        e11RawPencilOriginPrime)

theorem e11RawAffinePencilOriginLocalToGraphEquiv_coeff (a : E11RawAffinePencilAlgebra) :
    e11RawAffinePencilOriginLocalToGraphEquiv
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilOriginLocalRing a) =
      algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (e11RawAffinePencilToGraphHom a) := by
  let d := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers e11RawAffinePencilCoefficient)
    (e11RawPencilOriginPrime.comap e11RawAffinePencilOpenGraphEquiv.toRingHom)
  exact (congrArg (rawPointedRingEquiv e11RawAffinePencilOpenGraphEquiv
    e11RawPencilOriginPrime) (d.commutes a)).trans
      (rawPointedRingEquiv_coeff e11RawAffinePencilOpenGraphEquiv
        e11RawPencilOriginPrime
        (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilCoefficientOpen a))

def e11RawAffinePencilOriginFixedLocalEquiv :
    E11RawAffinePencilOriginLocalRing ≃+* E11RawFixedOriginLocalRing :=
  e11RawAffinePencilOriginLocalToGraphEquiv.trans e11RawPencilOriginFixedLocalEquiv

theorem e11RawAffinePencilOriginLocalToGraphEquiv_parameter :
    e11RawAffinePencilOriginLocalToGraphEquiv
      (algebraMap E11RawAffinePencilAlgebra E11RawAffinePencilOriginLocalRing
        (Ideal.Quotient.mk _ X)) =
      algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing
        (Ideal.Quotient.mk _ X) := by
  rw [e11RawAffinePencilOriginLocalToGraphEquiv_coeff]
  exact congrArg (algebraMap E11RawSparsePencilChart E11RawPencilOriginLocalRing)
    e11RawAffinePencilOpenGraphEquiv_parameter

/-- Genuine affine attachment, with the actual point and original parameter. -/
theorem e11RawAffinePencil_open_attachment_complete :
    IsOpenImmersion e11RawAffinePencilGraphOpen ∧
    e11RawAffinePencilOriginHom e11RawAffinePencilCoefficient = 1 ∧
    e11RawAffinePencilOriginHom (Ideal.Quotient.mk _ X) = 0 ∧
    e11RawAffinePencilToGraphHom (Ideal.Quotient.mk _ X) = Ideal.Quotient.mk _ X ∧
    e11RawAffinePencilGraphOpen e11RawPencilGraphOriginPoint =
      e11RawAffinePencilOriginPoint ∧
    Nonempty (E11RawAffinePencilOriginLocalRing ≃+* E11RawFixedOriginLocalRing) :=
  ⟨e11RawAffinePencilGraphOpen_isOpenImmersion, e11RawAffinePencilOrigin_coefficient,
    e11RawAffinePencilOrigin_parameter, e11RawAffinePencilOpenGraphEquiv_parameter,
    e11RawAffinePencilGraphOpen_origin, ⟨e11RawAffinePencilOriginFixedLocalEquiv⟩⟩

end
end E11Paper1

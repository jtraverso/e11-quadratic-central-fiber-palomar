module

public import E11Paper1.E11BaseInvariantRing
public import E11Paper1.HodgeSparseAnticanonical
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial

/- D1 local source identification only. No full global-pencil attachment
   or degree-one resolution/localization theorem is assumed or claimed. -/

def rawPencilGraphPolynomial {R : Type*} [CommRing R] (a : R) (b : Rˣ) :
    Polynomial R := C a + X * C (b : R)

def rawPencilGraphRoot {R : Type*} [CommRing R] (a : R) (b : Rˣ) : R :=
  -((↑b⁻¹ : R) * a)

theorem rawPencilGraphPolynomial_eq_unit_mul {R : Type*} [CommRing R]
    (a : R) (b : Rˣ) :
    rawPencilGraphPolynomial a b =
      C (b : R) * (X - C (rawPencilGraphRoot a b)) := by
  dsimp [rawPencilGraphPolynomial, rawPencilGraphRoot]
  rw [map_neg, map_mul, sub_neg_eq_add, mul_add, ← mul_assoc,
    ← C_mul, Units.mul_inv, C_1, one_mul]
  ring

theorem rawPencilGraphIdeal_eq {R : Type*} [CommRing R] (a : R) (b : Rˣ) :
    Ideal.span {rawPencilGraphPolynomial a b} =
      Ideal.span {X - C (rawPencilGraphRoot a b)} := by
  rw [rawPencilGraphPolynomial_eq_unit_mul,
    Ideal.span_singleton_mul_left_unit (b.isUnit.map C)]

abbrev RawPencilGraphAlgebra {R : Type*} [CommRing R] (a : R) (b : Rˣ) :=
  Polynomial R ⧸ Ideal.span {rawPencilGraphPolynomial a b}

def rawPencilGraphEquiv {R : Type*} [CommRing R] (a : R) (b : Rˣ) :
    RawPencilGraphAlgebra a b ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (rawPencilGraphIdeal_eq a b)).trans
    (quotientSpanXSubCAlgEquiv (rawPencilGraphRoot a b))

theorem rawPencilGraphEquiv_mk {R : Type*} [CommRing R] (a : R) (b : Rˣ)
    (f : Polynomial R) :
    rawPencilGraphEquiv a b (Ideal.Quotient.mk _ f) =
      f.eval (rawPencilGraphRoot a b) := by
  simp [rawPencilGraphEquiv, Ideal.quotientEquivAlgOfEq_mk]

theorem rawPencilGraphEquiv_coeff {R : Type*} [CommRing R]
    (a : R) (b : Rˣ) (c : R) :
    rawPencilGraphEquiv a b (algebraMap R (RawPencilGraphAlgebra a b) c) = c :=
  (rawPencilGraphEquiv a b).commutes c

theorem rawPencilGraphEquiv_parameter {R : Type*} [CommRing R] (a : R) (b : Rˣ) :
    rawPencilGraphEquiv a b (Ideal.Quotient.mk _ X) = rawPencilGraphRoot a b := by
  rw [rawPencilGraphEquiv_mk, eval_X]

def e11RawSparseLocalExponentVector : DeltaVertex → Fin 4 → ℕ
  | 0 => ![0, 0, 0, 0]
  | 1 => ![4, 4, 4, 0]
  | 2 => ![0, 4, 0, 0]
  | 3 => ![0, 0, 0, 4]
  | 4 => ![0, 0, 4, 0]
  | 5 => ![4, 0, 0, 0]

def e11RawSparseLocalExponent (v : DeltaVertex) : e11EvenExponentSubmonoid :=
  ⟨e11RawSparseLocalExponentVector v, by
    change e11ExponentSum (e11RawSparseLocalExponentVector v) % 2 = 0
    fin_cases v <;> decide⟩

/-- The exponents are derived from the EXISTING sparse section and the
actual four original E11 cone rays, with local anticanonical shift. -/
theorem e11RawSparseLocalExponent_formula (v : DeltaVertex) (i : Fin 4) :
    ((e11RawSparseLocalExponent v).val i : ℤ) =
      globalPairing (deltaVertexCoord v + ![1, 0, 0, 0])
        (globalRayCoord (Fin.castLE (by decide : 4 ≤ 7) i)) := by
  fin_cases v <;> fin_cases i <;> decide

theorem e11RawSparseLocalExponent_zero_iff (v : DeltaVertex) :
    (e11RawSparseLocalExponent v).val = 0 ↔ v = 0 := by
  fin_cases v <;> decide

theorem e11RawSparseLocalExponent_eq_zero_iff (v : DeltaVertex) :
    e11RawSparseLocalExponent v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply (e11RawSparseLocalExponent_zero_iff v).mp
    rw [h]
    rfl
  · intro h
    apply Subtype.ext
    exact (e11RawSparseLocalExponent_zero_iff v).mpr h

/-- Actual local expression of the certified six-monomial sparse section. -/
def e11RawSparseLocalCoefficient : E11EvenBaseAlgebra ℂ :=
  ∑ v : DeltaVertex, AddMonoidAlgebra.single (e11RawSparseLocalExponent v) 1

def e11RawOriginHom : E11EvenBaseAlgebra ℂ →+* ℂ :=
  MvPolynomial.constantCoeff.comp
    (e11EvenPolynomialInvariantSubalgebra.val.toRingHom.comp
      e11EvenBaseAlgebraEquivFixed.toRingHom)

theorem e11RawOriginHom_single (a : e11EvenExponentSubmonoid) (c : ℂ) :
    e11RawOriginHom (AddMonoidAlgebra.single a c) =
      if a.val = 0 then c else 0 := by
  change MvPolynomial.constantCoeff
    (e11EvenBaseAlgebraEquivFixed (AddMonoidAlgebra.single a c)).val = _
  rw [e11EvenBaseAlgebraEquivFixed_single, MvPolynomial.constantCoeff_monomial]
  have hz : Finsupp.equivFunOnFinite.symm a.val = 0 ↔ a.val = 0 := by
    constructor
    · intro h
      simpa using congrArg (fun f : Fin 4 →₀ ℕ => (f : Fin 4 → ℕ)) h
    · intro h
      ext i
      simp [h]
  simp only [hz]

theorem e11RawSparseLocalCoefficient_origin :
    e11RawOriginHom e11RawSparseLocalCoefficient = 1 := by
  unfold e11RawSparseLocalCoefficient
  refine (map_sum e11RawOriginHom _ _).trans ?_
  simp [e11RawOriginHom_single, e11RawSparseLocalExponent_eq_zero_iff]

theorem e11RawQuartic_origin :
    e11RawOriginHom (e11BaseQuarticMonomial ℂ) = 0 := by
  change MvPolynomial.constantCoeff
    (e11EvenBaseAlgebraEquivFixed (e11BaseQuarticMonomial ℂ)).val = 0
  rw [e11EvenBaseQuartic_maps_to_coordinateProduct, map_prod]
  simp

theorem e11RawSparseLocalCoefficient_notMem_origin :
    e11RawSparseLocalCoefficient ∉ RingHom.ker e11RawOriginHom := by
  simp [RingHom.mem_ker, e11RawSparseLocalCoefficient_origin]

abbrev E11RawSparseCoefficientOpen :=
  Localization.Away e11RawSparseLocalCoefficient

def e11RawSparseCoefficientUnit : E11RawSparseCoefficientOpenˣ where
  val := algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen
    e11RawSparseLocalCoefficient
  inv := IsLocalization.Away.invSelf e11RawSparseLocalCoefficient
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _

def e11RawLocalizedQuartic : E11RawSparseCoefficientOpen :=
  algebraMap (E11EvenBaseAlgebra ℂ) E11RawSparseCoefficientOpen (e11BaseQuarticMonomial ℂ)

abbrev E11RawSparsePencilChart :=
  RawPencilGraphAlgebra e11RawLocalizedQuartic e11RawSparseCoefficientUnit

def e11RawSparsePencilGraphEquiv :
    E11RawSparsePencilChart ≃ₐ[E11RawSparseCoefficientOpen] E11RawSparseCoefficientOpen :=
  rawPencilGraphEquiv e11RawLocalizedQuartic e11RawSparseCoefficientUnit

theorem e11RawSparsePencilGraphEquiv_parameter :
    e11RawSparsePencilGraphEquiv (Ideal.Quotient.mk _ X) =
      -((↑e11RawSparseCoefficientUnit⁻¹ : E11RawSparseCoefficientOpen) *
        e11RawLocalizedQuartic) :=
  rawPencilGraphEquiv_parameter _ _

theorem e11RawSparsePencilGraphEquiv_quartic :
    e11RawSparsePencilGraphEquiv
      (algebraMap E11RawSparseCoefficientOpen E11RawSparsePencilChart e11RawLocalizedQuartic) =
      e11RawLocalizedQuartic :=
  rawPencilGraphEquiv_coeff _ _ _

/-- All monomials come from the actual certified sparse anticanonical support;
the coefficient is nonzero at the E11 origin and the exact local raw-pencil
algebra is its graph over the invariant coefficient open. -/
theorem e11RawSparsePencil_local_source_complete :
    (∀ v i, ((e11RawSparseLocalExponent v).val i : ℤ) =
      globalPairing (deltaVertexCoord v + ![1, 0, 0, 0])
        (globalRayCoord (Fin.castLE (by decide : 4 ≤ 7) i))) ∧
    e11RawOriginHom e11RawSparseLocalCoefficient = 1 ∧
    e11RawOriginHom (e11BaseQuarticMonomial ℂ) = 0 ∧
    Nonempty (E11RawSparsePencilChart ≃ₐ[E11RawSparseCoefficientOpen]
      E11RawSparseCoefficientOpen) :=
  ⟨e11RawSparseLocalExponent_formula, e11RawSparseLocalCoefficient_origin,
    e11RawQuartic_origin, ⟨e11RawSparsePencilGraphEquiv⟩⟩

end
end E11Paper1

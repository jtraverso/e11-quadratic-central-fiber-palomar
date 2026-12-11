module

public import E11Paper1.E11ToricFaceSemigroupCoordinates
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section

namespace E11Paper1

noncomputable section

universe u

/-!
# Polynomial localization and partial orthant algebras

This is the purely algebraic half of the toric overlap calculation.  A
partial orthant allows negative exponents precisely in coordinates outside a
chosen face.  Those coordinate monomials are therefore units, so the
polynomial map factors canonically through localization at their product.
-/

/-- The positive unit exponent in one coordinate, viewed in a partial
orthant. -/
def faceIntegralOrthantGenerator
    (face : Finset (Fin 4)) (k : Fin 4) : faceIntegralOrthant face :=
  ⟨Pi.single k 1, by
    intro j hj
    simp only [Pi.single_apply]
    split_ifs <;> omega⟩

/-- Outside the face, the negative unit exponent also belongs to the partial
orthant. -/
def faceIntegralOrthantNegativeGenerator
    (face : Finset (Fin 4)) (k : Fin 4) (hk : k ∉ face) :
    faceIntegralOrthant face :=
  ⟨Pi.single k (-1), by
    intro j hj
    simp only [Pi.single_apply]
    split_ifs with h
    · subst j
      exact (hk hj).elim
    · simp⟩

/-- The monomial of a complementary coordinate is a unit in the partial-
orthant monoid algebra. -/
def faceIntegralOrthantGeneratorUnit
    (R : Type u) [CommRing R] (face : Finset (Fin 4))
    (k : Fin 4) (hk : k ∉ face) :
    (AddMonoidAlgebra R (faceIntegralOrthant face))ˣ where
  val := AddMonoidAlgebra.single
    (faceIntegralOrthantGenerator face k) 1
  inv := AddMonoidAlgebra.single
    (faceIntegralOrthantNegativeGenerator face k hk) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    have hsum : faceIntegralOrthantGenerator face k +
        faceIntegralOrthantNegativeGenerator face k hk = 0 := by
      apply Subtype.ext
      ext j
      classical
      by_cases h : j = k <;>
        simp [faceIntegralOrthantGenerator,
          faceIntegralOrthantNegativeGenerator, h]
    rw [hsum]
    rw [AddMonoidAlgebra.one_def]
    simp
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single]
    have hsum : faceIntegralOrthantNegativeGenerator face k hk +
        faceIntegralOrthantGenerator face k = 0 := by
      apply Subtype.ext
      ext j
      classical
      by_cases h : j = k <;>
        simp [faceIntegralOrthantGenerator,
          faceIntegralOrthantNegativeGenerator, h]
    rw [hsum]
    rw [AddMonoidAlgebra.one_def]
    simp

/-- Polynomial evaluation sending each variable to its positive coordinate
monomial in the partial-orthant algebra. -/
def finsuppNatToFaceIntegralOrthant
    (face : Finset (Fin 4)) : (Fin 4 →₀ ℕ) →+ faceIntegralOrthant face where
  toFun d := ⟨fun k ↦ d k, by
    intro k hk
    exact Int.natCast_nonneg (d k)⟩
  map_zero' := by
    apply Subtype.ext
    ext k
    simp
  map_add' d e := by
    apply Subtype.ext
    ext k
    simp

theorem finsuppNatToFaceIntegralOrthant_injective
    (face : Finset (Fin 4)) :
    Function.Injective (finsuppNatToFaceIntegralOrthant face) := by
  intro d e h
  ext k
  have hk := congrArg (fun z : faceIntegralOrthant face ↦ z.1 k) h
  exact Int.ofNat_injective hk

/-- Polynomial evaluation sending each variable to its positive coordinate
monomial in the partial-orthant algebra.  It is written as a monoid-algebra
map so that injectivity is inherited from the exponent embedding. -/
def polynomialToFaceIntegralOrthantAlgebra
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    MvPolynomial (Fin 4) R →+*
      AddMonoidAlgebra R (faceIntegralOrthant face) :=
  AddMonoidAlgebra.mapDomainRingHom R
    (finsuppNatToFaceIntegralOrthant face)

theorem polynomialToFaceIntegralOrthantAlgebra_injective
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    Function.Injective (polynomialToFaceIntegralOrthantAlgebra R face) :=
  AddMonoidAlgebra.mapDomain_injective
    (finsuppNatToFaceIntegralOrthant_injective face)

@[simp]
theorem polynomialToFaceIntegralOrthantAlgebra_X
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) (k : Fin 4) :
    polynomialToFaceIntegralOrthantAlgebra R face (MvPolynomial.X k) =
      AddMonoidAlgebra.single
        (faceIntegralOrthantGenerator face k) 1 := by
  rw [MvPolynomial.X]
  change AddMonoidAlgebra.mapDomain
      (finsuppNatToFaceIntegralOrthant face)
      (AddMonoidAlgebra.single (Finsupp.single k 1) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  apply Subtype.ext
  ext j
  classical
  by_cases h : j = k <;>
    simp [finsuppNatToFaceIntegralOrthant,
      faceIntegralOrthantGenerator, h]

/-- Product of the polynomial variables complementary to a face. -/
def faceComplementPolynomial
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    MvPolynomial (Fin 4) R :=
  ∏ k ∈ faceᶜ, MvPolynomial.X k

/-- The complementary-variable product becomes a unit in the partial-
orthant algebra. -/
theorem polynomialToFaceIntegralOrthantAlgebra_complement_isUnit
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    IsUnit
      (polynomialToFaceIntegralOrthantAlgebra R face
        (faceComplementPolynomial R face)) := by
  rw [faceComplementPolynomial, map_prod]
  rw [IsUnit.prod_iff]
  intro k hk
  rw [Finset.mem_compl] at hk
  rw [polynomialToFaceIntegralOrthantAlgebra_X]
  exact (faceIntegralOrthantGeneratorUnit R face k hk).isUnit

/-- Canonical map from the complementary-variable localization to the
partial-orthant monoid algebra. -/
def faceLocalizationToPartialOrthantAlgebra
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    Localization.Away (faceComplementPolynomial R face) →+*
      AddMonoidAlgebra R (faceIntegralOrthant face) :=
  IsLocalization.Away.lift (faceComplementPolynomial R face)
    (polynomialToFaceIntegralOrthantAlgebra_complement_isUnit R face)

theorem faceLocalizationToPartialOrthantAlgebra_injective
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    Function.Injective (faceLocalizationToPartialOrthantAlgebra R face) := by
  unfold faceLocalizationToPartialOrthantAlgebra IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    have h' := congrArg
      (faceLocalizationToPartialOrthantAlgebra R face) h
    simpa [faceLocalizationToPartialOrthantAlgebra] using h'
  · intro h
    have hxy := polynomialToFaceIntegralOrthantAlgebra_injective R face h
    subst y
    rfl

/-- A single common power of the complementary-variable product clears all
negative complementary coordinates of an exponent in the partial orthant. -/
def faceIntegralOrthantDenominatorExponent
    (face : Finset (Fin 4)) (m : faceIntegralOrthant face) : ℕ :=
  ∑ k ∈ faceᶜ, Int.natAbs (m.1 k)

theorem faceIntegralOrthant_neg_le_denominatorExponent
    (face : Finset (Fin 4)) (m : faceIntegralOrthant face)
    (k : Fin 4) (hk : k ∉ face) :
    -(m.1 k) ≤ (faceIntegralOrthantDenominatorExponent face m : ℤ) := by
  have hk' : k ∈ faceᶜ := by simpa using hk
  have hnat : Int.natAbs (m.1 k) ≤
      faceIntegralOrthantDenominatorExponent face m := by
    unfold faceIntegralOrthantDenominatorExponent
    exact Finset.single_le_sum
      (f := fun j ↦ Int.natAbs (m.1 j))
      (fun j _ ↦ Nat.zero_le _) hk'
  calc
    -(m.1 k) ≤ |m.1 k| := neg_le_abs _
    _ = (Int.natAbs (m.1 k) : ℤ) := (Int.natCast_natAbs _).symm
    _ ≤ (faceIntegralOrthantDenominatorExponent face m : ℤ) := by
      exact_mod_cast hnat

theorem faceIntegralOrthant_add_denominatorExponent_nonneg
    (face : Finset (Fin 4)) (m : faceIntegralOrthant face)
    (k : Fin 4) (hk : k ∉ face) :
    0 ≤ m.1 k + (faceIntegralOrthantDenominatorExponent face m : ℤ) := by
  have h := faceIntegralOrthant_neg_le_denominatorExponent face m k hk
  omega

/-- The exponent of the product of all complementary variables, viewed in
the partial orthant. -/
def faceComplementOrthantExponent
    (face : Finset (Fin 4)) : faceIntegralOrthant face :=
  ∑ k ∈ faceᶜ, faceIntegralOrthantGenerator face k

/-- The nonnegative exponent vector obtained after multiplying a partial-
orthant monomial by its common complementary denominator. -/
def faceIntegralOrthantClearedExponent
    (face : Finset (Fin 4)) (m : faceIntegralOrthant face) :
    Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k ↦
    Int.toNat (m.1 k +
      if k ∈ face then 0 else faceIntegralOrthantDenominatorExponent face m)

theorem finsuppNatToFaceIntegralOrthant_clearedExponent
    (face : Finset (Fin 4)) (m : faceIntegralOrthant face) :
    finsuppNatToFaceIntegralOrthant face
        (faceIntegralOrthantClearedExponent face m) =
      m + faceIntegralOrthantDenominatorExponent face m •
        faceComplementOrthantExponent face := by
  apply Subtype.ext
  ext k
  classical
  by_cases hk : k ∈ face
  · have hm := m.2 k hk
    simp [finsuppNatToFaceIntegralOrthant,
      faceIntegralOrthantClearedExponent,
      faceComplementOrthantExponent, faceIntegralOrthantGenerator,
      hk]
    exact hm
  · have hm :=
      faceIntegralOrthant_add_denominatorExponent_nonneg face m k hk
    simp [finsuppNatToFaceIntegralOrthant,
      faceIntegralOrthantClearedExponent,
      faceComplementOrthantExponent, faceIntegralOrthantGenerator,
      hk]
    exact hm

theorem polynomialToFaceIntegralOrthantAlgebra_monomial
    (R : Type u) [CommRing R] (face : Finset (Fin 4))
    (d : Fin 4 →₀ ℕ) (r : R) :
    polynomialToFaceIntegralOrthantAlgebra R face
        (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single
        (finsuppNatToFaceIntegralOrthant face d) r := by
  change AddMonoidAlgebra.mapDomain
      (finsuppNatToFaceIntegralOrthant face)
      (AddMonoidAlgebra.single d r) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem polynomialToFaceIntegralOrthantAlgebra_complement_eq_single
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    polynomialToFaceIntegralOrthantAlgebra R face
        (faceComplementPolynomial R face) =
      AddMonoidAlgebra.single (faceComplementOrthantExponent face) 1 := by
  rw [faceComplementPolynomial, map_prod]
  simp only [polynomialToFaceIntegralOrthantAlgebra_X]
  simpa [faceComplementOrthantExponent] using
    (AddMonoidAlgebra.prod_single
      (R := R) (s := faceᶜ)
      (m := fun k ↦ faceIntegralOrthantGenerator face k)
      (r := fun _ ↦ (1 : R)))

/-- Clearing a partial-orthant monomial with the explicit common denominator
produces the image of an honest polynomial monomial. -/
theorem faceIntegralOrthant_monomial_mul_complement_pow
    (R : Type u) [CommRing R] (face : Finset (Fin 4))
    (m : faceIntegralOrthant face) (r : R) :
    AddMonoidAlgebra.single m r *
        (polynomialToFaceIntegralOrthantAlgebra R face
          (faceComplementPolynomial R face)) ^
            faceIntegralOrthantDenominatorExponent face m =
      polynomialToFaceIntegralOrthantAlgebra R face
        (MvPolynomial.monomial
          (faceIntegralOrthantClearedExponent face m) r) := by
  rw [polynomialToFaceIntegralOrthantAlgebra_complement_eq_single,
    AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single,
    polynomialToFaceIntegralOrthantAlgebra_monomial,
    finsuppNatToFaceIntegralOrthant_clearedExponent]
  simp

theorem faceLocalizationToPartialOrthantAlgebra_surjective
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    Function.Surjective (faceLocalizationToPartialOrthantAlgebra R face) := by
  unfold faceLocalizationToPartialOrthantAlgebra IsLocalization.Away.lift
  rw [IsLocalization.lift_surjective_iff]
  intro v
  induction v using AddMonoidAlgebra.induction_on with
  | of m =>
      let n := faceIntegralOrthantDenominatorExponent face m
      refine ⟨⟨MvPolynomial.monomial
          (faceIntegralOrthantClearedExponent face m) 1,
        ⟨(faceComplementPolynomial R face) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
      rw [AddMonoidAlgebra.of_apply]
      change AddMonoidAlgebra.single m 1 *
          polynomialToFaceIntegralOrthantAlgebra R face
            ((faceComplementPolynomial R face) ^ n) = _
      rw [map_pow]
      exact faceIntegralOrthant_monomial_mul_complement_pow R face m 1
  | add x y hx hy =>
      rcases hx with ⟨⟨a, ⟨s, hs⟩⟩, ha⟩
      rcases hy with ⟨⟨b, ⟨t, ht⟩⟩, hb⟩
      refine ⟨⟨a * t + b * s, ⟨s * t, mul_mem hs ht⟩⟩, ?_⟩
      simp only [map_mul, map_add]
      calc
        (x + y) *
              (polynomialToFaceIntegralOrthantAlgebra R face s *
                polynomialToFaceIntegralOrthantAlgebra R face t) =
            (x * polynomialToFaceIntegralOrthantAlgebra R face s) *
                polynomialToFaceIntegralOrthantAlgebra R face t +
              (y * polynomialToFaceIntegralOrthantAlgebra R face t) *
                polynomialToFaceIntegralOrthantAlgebra R face s := by ring
        _ = polynomialToFaceIntegralOrthantAlgebra R face a *
                polynomialToFaceIntegralOrthantAlgebra R face t +
              polynomialToFaceIntegralOrthantAlgebra R face b *
                polynomialToFaceIntegralOrthantAlgebra R face s := by
              rw [ha, hb]
  | smul r x hx =>
      rcases hx with ⟨⟨a, ⟨s, hs⟩⟩, ha⟩
      refine ⟨⟨r • a, ⟨s, hs⟩⟩, ?_⟩
      have hmap :
          polynomialToFaceIntegralOrthantAlgebra R face (r • a) =
            r • polynomialToFaceIntegralOrthantAlgebra R face a := by
        let f := AddMonoidAlgebra.mapDomainLinearMap R R
          (finsuppNatToFaceIntegralOrthant face)
        change f (r • a) = r • f a
        exact f.map_smul r a
      rw [hmap]
      calc
        (r • x) * polynomialToFaceIntegralOrthantAlgebra R face s =
            r • (x * polynomialToFaceIntegralOrthantAlgebra R face s) :=
          smul_mul_assoc r x _
        _ = r • polynomialToFaceIntegralOrthantAlgebra R face a := by
          rw [ha]

/-- The localization of the polynomial ring at the complementary-variable
product is canonically the monoid algebra of the corresponding partial
orthant. -/
def faceLocalizationPartialOrthantRingEquiv
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) :
    Localization.Away (faceComplementPolynomial R face) ≃+*
      AddMonoidAlgebra R (faceIntegralOrthant face) :=
  RingEquiv.ofBijective
    (faceLocalizationToPartialOrthantAlgebra R face)
    ⟨faceLocalizationToPartialOrthantAlgebra_injective R face,
      faceLocalizationToPartialOrthantAlgebra_surjective R face⟩

theorem faceLocalizationToPartialOrthantAlgebra_algebraMap
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) (r : R) :
    faceLocalizationToPartialOrthantAlgebra R face
        (algebraMap R
          (Localization.Away (faceComplementPolynomial R face)) r) =
      algebraMap R (AddMonoidAlgebra R (faceIntegralOrthant face)) r := by
  change IsLocalization.Away.lift (faceComplementPolynomial R face) _
      (algebraMap R
        (Localization.Away (faceComplementPolynomial R face)) r) = _
  rw [show algebraMap R
        (Localization.Away (faceComplementPolynomial R face)) r =
      algebraMap (MvPolynomial (Fin 4) R)
        (Localization.Away (faceComplementPolynomial R face))
        (MvPolynomial.C r) by
          simpa only [MvPolynomial.algebraMap_eq] using
            (IsScalarTower.algebraMap_apply R
              (MvPolynomial (Fin 4) R)
              (Localization.Away (faceComplementPolynomial R face)) r)]
  rw [IsLocalization.Away.lift_eq]
  change AddMonoidAlgebra.mapDomain
      (finsuppNatToFaceIntegralOrthant face)
      (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 r
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem faceLocalizationPartialOrthantRingEquiv_algebraMap
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) (r : R) :
    faceLocalizationPartialOrthantRingEquiv R face
        (algebraMap R
          (Localization.Away (faceComplementPolynomial R face)) r) =
      algebraMap R (AddMonoidAlgebra R (faceIntegralOrthant face)) r :=
  faceLocalizationToPartialOrthantAlgebra_algebraMap R face r

theorem faceLocalizationPartialOrthantRingEquiv_symm_algebraMap
    (R : Type u) [CommRing R] (face : Finset (Fin 4)) (r : R) :
    (faceLocalizationPartialOrthantRingEquiv R face).symm
        (algebraMap R (AddMonoidAlgebra R (faceIntegralOrthant face)) r) =
      algebraMap R
        (Localization.Away (faceComplementPolynomial R face)) r := by
  apply (faceLocalizationPartialOrthantRingEquiv R face).injective
  rw [(faceLocalizationPartialOrthantRingEquiv R face).apply_symm_apply]
  exact (faceLocalizationPartialOrthantRingEquiv_algebraMap R face r).symm

/-- Inclusion of partial orthants when the target face has fewer
nonnegativity constraints. -/
def faceIntegralOrthantInclusion
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    faceIntegralOrthant big →+ faceIntegralOrthant small where
  toFun m := ⟨m.1, fun k hk ↦ m.2 k (h hk)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The complementary monomial of the larger face divides that of the
smaller face. -/
theorem faceComplementPolynomial_dvd_of_subset
    (R : Type u) [CommRing R]
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    faceComplementPolynomial R big ∣
      faceComplementPolynomial R small := by
  classical
  unfold faceComplementPolynomial
  exact Finset.prod_dvd_prod_of_subset bigᶜ smallᶜ
    (fun k ↦ MvPolynomial.X k) (Finset.compl_subset_compl.mpr h)

/-- Canonical restriction from the localization of a larger face to the
localization of a smaller face. -/
def faceLocalizationRestriction
    (R : Type u) [CommRing R]
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    Localization.Away (faceComplementPolynomial R big) →+*
      Localization.Away (faceComplementPolynomial R small) :=
  IsLocalization.Away.lift (faceComplementPolynomial R big)
    (IsLocalization.Away.isUnit_of_dvd
      (S := Localization.Away (faceComplementPolynomial R small))
      (x := faceComplementPolynomial R small)
      (faceComplementPolynomial_dvd_of_subset R h))

/-- Polynomial evaluation commutes with inclusion of partial orthants. -/
theorem polynomialToFaceIntegralOrthantAlgebra_natural
    (R : Type u) [CommRing R]
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    (AddMonoidAlgebra.mapDomainRingHom R
        (faceIntegralOrthantInclusion h)).comp
        (polynomialToFaceIntegralOrthantAlgebra R big) =
      polynomialToFaceIntegralOrthantAlgebra R small := by
  unfold polynomialToFaceIntegralOrthantAlgebra
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  congr 1

/-- The localization/partial-orthant equivalence is natural under face
inclusion. -/
theorem faceLocalizationPartialOrthantRingEquiv_natural
    (R : Type u) [CommRing R]
    {small big : Finset (Fin 4)} (h : small ⊆ big) :
    (AddMonoidAlgebra.mapDomainRingHom R
        (faceIntegralOrthantInclusion h)).comp
        (faceLocalizationPartialOrthantRingEquiv R big).toRingHom =
      (faceLocalizationPartialOrthantRingEquiv R small).toRingHom.comp
        (faceLocalizationRestriction R h) := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (faceComplementPolynomial R big))
  rw [RingHom.comp_assoc, RingHom.comp_assoc]
  rw [show (faceLocalizationPartialOrthantRingEquiv R big).toRingHom.comp
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R big))) =
      polynomialToFaceIntegralOrthantAlgebra R big by
        change (faceLocalizationToPartialOrthantAlgebra R big).comp _ = _
        unfold faceLocalizationToPartialOrthantAlgebra
        exact IsLocalization.Away.lift_comp
          (x := faceComplementPolynomial R big)
          (g := polynomialToFaceIntegralOrthantAlgebra R big) _]
  rw [polynomialToFaceIntegralOrthantAlgebra_natural]
  rw [show (faceLocalizationRestriction R h).comp
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R big))) =
      algebraMap (MvPolynomial (Fin 4) R)
        (Localization.Away (faceComplementPolynomial R small)) by
        unfold faceLocalizationRestriction
        exact IsLocalization.Away.lift_comp
          (x := faceComplementPolynomial R big)
          (g := algebraMap (MvPolynomial (Fin 4) R)
            (Localization.Away (faceComplementPolynomial R small))) _]
  change polynomialToFaceIntegralOrthantAlgebra R small =
    (faceLocalizationToPartialOrthantAlgebra R small).comp _
  unfold faceLocalizationToPartialOrthantAlgebra
  exact (IsLocalization.Away.lift_comp
    (x := faceComplementPolynomial R small)
    (g := polynomialToFaceIntegralOrthantAlgebra R small) _).symm

end

end E11Paper1

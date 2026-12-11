module

public import E11Paper1.QuadraticSquareZeroAveraging
public import E11Paper1.QuadraticUnitCoverFaithfullyFlat
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {R : Type} [CommRing R] (u : Rˣ) [Invertible (2 : R)]

theorem quadraticUnitCover_linear_eq_zero (a b : R)
    (h : algebraMap R (QuadraticUnitCover u) a +
      algebraMap R (QuadraticUnitCover u) b * AdjoinRoot.root (quadraticUnitPolynomial u) = 0) :
    a = 0 ∧ b = 0 := by
  have htwo : IsUnit (2 : QuadraticUnitCover u) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : R)).map
      (algebraMap R (QuadraticUnitCover u))
  letI := htwo.invertible
  have hd := congrArg (quadraticUnitDeckEquiv u) h
  simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, quadraticUnitDeckEquiv_root] at hd
  have ha : algebraMap R (QuadraticUnitCover u) a = 0 := by
    have ht := mul_invOf_self (2 : QuadraticUnitCover u)
    linear_combination ⅟ (2 : QuadraticUnitCover u) * h +
      ⅟ (2 : QuadraticUnitCover u) * hd - algebraMap R (QuadraticUnitCover u) a * ht
  have hb : algebraMap R (QuadraticUnitCover u) b = 0 := by
    have hz : algebraMap R (QuadraticUnitCover u) b *
        (quadraticUnitCoverRootUnit u : QuadraticUnitCover u) = 0 := by
      simpa only [quadraticUnitCoverRootUnit, IsUnit.unit_spec, ha, zero_add] using h
    have := congrArg (fun x => x * (↑(quadraticUnitCoverRootUnit u)⁻¹ : QuadraticUnitCover u)) hz
    simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using this
  exact ⟨(quadraticUnitCover_coefficient_injective u) (ha.trans (map_zero _).symm),
    (quadraticUnitCover_coefficient_injective u) (hb.trans (map_zero _).symm)⟩

omit [Invertible (2 : R)] in
def quadraticUnitCoverFixedCoefficientHom :
    R →+* quadraticFixedSubring (quadraticUnitDeckEquiv u).toRingEquiv :=
  (algebraMap R (QuadraticUnitCover u)).codRestrict _ (fun a => (quadraticUnitDeckEquiv u).commutes a)

theorem quadraticUnitCoverFixedCoefficientHom_bijective :
    Function.Bijective (quadraticUnitCoverFixedCoefficientHom u) := by
  constructor
  · intro a b h
    exact quadraticUnitCover_coefficient_injective u (congrArg Subtype.val h)
  · intro x
    obtain ⟨a, b, h⟩ := quadraticEquation_exists_linear (u : R) (x : QuadraticUnitCover u)
    change (x : QuadraticUnitCover u) = algebraMap R (QuadraticUnitCover u) a +
      algebraMap R (QuadraticUnitCover u) b * AdjoinRoot.root (quadraticUnitPolynomial u) at h
    have hx : quadraticUnitDeckEquiv u (x : QuadraticUnitCover u) = x := x.property
    rw [h] at hx
    simp only [map_add, map_mul, AlgEquiv.commutes, quadraticUnitDeckEquiv_root] at hx
    have hz : algebraMap R (QuadraticUnitCover u) 0 +
        algebraMap R (QuadraticUnitCover u) (2 * b) * AdjoinRoot.root (quadraticUnitPolynomial u) = 0 := by
      simp only [map_zero, zero_add, map_mul, map_ofNat]
      linear_combination -hx
    have hb := (quadraticUnitCover_linear_eq_zero u 0 (2 * b) hz).2
    have hb' : b = 0 := by
      have ht := mul_invOf_self (2 : R)
      linear_combination ⅟ (2 : R) * hb - b * ht
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change algebraMap R (QuadraticUnitCover u) a = (x : QuadraticUnitCover u)
    simpa only [hb', map_zero, zero_mul, add_zero] using h.symm

/-- Invariants of the test root cover are exactly its original coefficient ring. -/
def quadraticUnitCoverFixedCoefficientEquiv :
    R ≃+* quadraticFixedSubring (quadraticUnitDeckEquiv u).toRingEquiv :=
  RingEquiv.ofBijective (quadraticUnitCoverFixedCoefficientHom u)
    (quadraticUnitCoverFixedCoefficientHom_bijective u)

variable (I : Ideal R)

omit [Invertible (2 : R)] in
def quadraticUnitCoverQuotientMap :
    QuadraticUnitCover u →+* QuadraticUnitCover (Units.map (Ideal.Quotient.mk I).toMonoidHom u) :=
  quadraticEquationBaseChangeHom (Ideal.Quotient.mk I) (u : R)

omit [Invertible (2 : R)] in
@[simp]
theorem quadraticUnitCoverQuotientMap_coefficient (a : R) :
    quadraticUnitCoverQuotientMap u I (algebraMap R (QuadraticUnitCover u) a) =
      algebraMap (R ⧸ I) (QuadraticUnitCover (Units.map (Ideal.Quotient.mk I).toMonoidHom u))
        (Ideal.Quotient.mk I a) :=
  quadraticEquationBaseChangeHom_of (Ideal.Quotient.mk I) (u : R) a

omit [Invertible (2 : R)] in
@[simp]
theorem quadraticUnitCoverQuotientMap_root :
    quadraticUnitCoverQuotientMap u I (AdjoinRoot.root (quadraticUnitPolynomial u)) =
      AdjoinRoot.root (quadraticUnitPolynomial (Units.map (Ideal.Quotient.mk I).toMonoidHom u)) :=
  quadraticEquationBaseChangeHom_root (Ideal.Quotient.mk I) (u : R)

omit [Invertible (2 : R)] in
theorem quadraticUnitCoverQuotientMap_deck (x : QuadraticUnitCover u) :
    quadraticUnitCoverQuotientMap u I (quadraticUnitDeckEquiv u x) =
      quadraticUnitDeckEquiv (Units.map (Ideal.Quotient.mk I).toMonoidHom u)
        (quadraticUnitCoverQuotientMap u I x) := by
  obtain ⟨a, b, h⟩ := quadraticEquation_exists_linear (u : R) x
  change x = algebraMap R (QuadraticUnitCover u) a +
    algebraMap R (QuadraticUnitCover u) b * AdjoinRoot.root (quadraticUnitPolynomial u) at h
  rw [h]
  simp only [map_add, map_mul, map_neg, AlgEquiv.commutes,
    quadraticUnitDeckEquiv_root, quadraticUnitCoverQuotientMap_coefficient,
    quadraticUnitCoverQuotientMap_root]

omit [Invertible (2 : R)] in
theorem quadraticUnitCoverQuotientMap_surjective :
    Function.Surjective (quadraticUnitCoverQuotientMap u I) := by
  intro x
  obtain ⟨a, b, h⟩ := quadraticEquation_exists_linear
    ((Units.map (Ideal.Quotient.mk I).toMonoidHom u : (R ⧸ I)ˣ) : R ⧸ I) x
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨algebraMap R (QuadraticUnitCover u) a' +
    algebraMap R (QuadraticUnitCover u) b' * AdjoinRoot.root _, ?_⟩
  rw [map_add, map_mul, quadraticUnitCoverQuotientMap_coefficient,
    quadraticUnitCoverQuotientMap_coefficient, quadraticUnitCoverQuotientMap_root]
  exact h.symm

/-- A square-zero coefficient thickening stays square-zero on its root cover. -/
theorem quadraticUnitCoverQuotientMap_kernel_sq_zero (hI : I ^ 2 = ⊥) :
    (RingHom.ker (quadraticUnitCoverQuotientMap u I)) ^ 2 = ⊥ := by
  have htwo : IsUnit (2 : R ⧸ I) := by
    simpa only [map_ofNat] using (isUnit_of_invertible (2 : R)).map (Ideal.Quotient.mk I)
  letI := htwo.invertible
  have coefficients (x : QuadraticUnitCover u)
      (hx : x ∈ RingHom.ker (quadraticUnitCoverQuotientMap u I)) :
      ∃ a b : R, a ∈ I ∧ b ∈ I ∧ x = algebraMap R (QuadraticUnitCover u) a +
        algebraMap R (QuadraticUnitCover u) b * AdjoinRoot.root _ := by
    obtain ⟨a, b, rfl⟩ := quadraticEquation_exists_linear (u : R) x
    change quadraticUnitCoverQuotientMap u I
      (algebraMap R (QuadraticUnitCover u) a +
        algebraMap R (QuadraticUnitCover u) b * AdjoinRoot.root (quadraticUnitPolynomial u)) = 0 at hx
    have h : algebraMap (R ⧸ I)
        (QuadraticUnitCover (Units.map (Ideal.Quotient.mk I).toMonoidHom u)) (Ideal.Quotient.mk I a) +
        algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I b) *
          AdjoinRoot.root (quadraticUnitPolynomial (Units.map (Ideal.Quotient.mk I).toMonoidHom u)) = 0 := by
      simpa only [map_add, map_mul, quadraticUnitCoverQuotientMap_coefficient,
        quadraticUnitCoverQuotientMap_root] using hx
    have hab := quadraticUnitCover_linear_eq_zero (Units.map (Ideal.Quotient.mk I).toMonoidHom u) _ _ h
    exact ⟨a, b, Ideal.Quotient.eq_zero_iff_mem.mp hab.1,
      Ideal.Quotient.eq_zero_iff_mem.mp hab.2, rfl⟩
  rw [pow_two]
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  obtain ⟨a, b, ha, hb, rfl⟩ := coefficients x hx
  obtain ⟨c, d, hc, hd, rfl⟩ := coefficients y hy
  have hac : algebraMap R (QuadraticUnitCover u) a * algebraMap R _ c = 0 := by
    rw [← map_mul, squareZeroIdeal_mul_eq_zero I hI ha hc, map_zero]
  have had : algebraMap R (QuadraticUnitCover u) a * algebraMap R _ d = 0 := by
    rw [← map_mul, squareZeroIdeal_mul_eq_zero I hI ha hd, map_zero]
  have hbc : algebraMap R (QuadraticUnitCover u) b * algebraMap R _ c = 0 := by
    rw [← map_mul, squareZeroIdeal_mul_eq_zero I hI hb hc, map_zero]
  have hbd : algebraMap R (QuadraticUnitCover u) b * algebraMap R _ d = 0 := by
    rw [← map_mul, squareZeroIdeal_mul_eq_zero I hI hb hd, map_zero]
  apply Ideal.mem_bot.mpr
  linear_combination hac + AdjoinRoot.root (quadraticUnitPolynomial u) * had +
    AdjoinRoot.root (quadraticUnitPolynomial u) * hbc +
    AdjoinRoot.root (quadraticUnitPolynomial u) ^ 2 * hbd

end
end E11Paper1

module

public import E11Paper1.QuadraticSemilinearInvolution

@[expose] public section

namespace E11Paper1

open Polynomial

noncomputable section

variable {A : Type} [CommRing A]

/-- A degree-two normal form over an arbitrary commutative coefficient ring. -/
theorem quadraticEquation_exists_linear (q : A) (x : QuadraticEquationAlgebra q) :
    ∃ a b : A, x = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _ := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a, 0, by simp⟩
    | add p r hp hr =>
      obtain ⟨a, b, ha⟩ := hp
      obtain ⟨c, d, hc⟩ := hr
      refine ⟨a + c, b + d, ?_⟩
      rw [map_add, ha, hc, map_add, map_add]
      ring
    | monomial n a ih =>
      obtain ⟨b, c, h⟩ := ih
      refine ⟨c * q, b, ?_⟩
      calc
        AdjoinRoot.mk _ (C a * X ^ (n + 1)) =
            AdjoinRoot.mk _ (C a * X ^ n) * AdjoinRoot.root _ := by
          rw [← AdjoinRoot.mk_X, ← map_mul]
          congr 1
          ring
        _ = _ := by
          rw [h, map_mul]
          linear_combination AdjoinRoot.of (X ^ 2 - C q) c * quadraticEquation_root_sq q

/-- The actual subring fixed by the given involution. -/
def quadraticFixedSubring (δ : A ≃+* A) : Subring A :=
  RingHom.eqLocus δ.toRingHom (RingHom.id A)

@[simp] theorem mem_quadraticFixedSubring (δ : A ≃+* A) (a : A) :
    a ∈ quadraticFixedSubring δ ↔ δ a = a := Iff.rfl

variable (δ : A ≃+* A) (hδ : Function.Involutive δ) (w : Aˣ)
  (hw : δ (w : A) = -(w : A)) [Invertible (2 : A)]

theorem quadraticInvolution_inv_two : δ (⅟ (2 : A)) = ⅟ (2 : A) := by
  symm
  apply invOf_eq_right_inv
  simpa only [map_mul, map_ofNat, map_one] using congrArg δ (mul_invOf_self (2 : A))

include hw in
omit [Invertible (2 : A)] in
theorem quadraticInvolution_inv_root : δ (↑w⁻¹ : A) = -(↑w⁻¹ : A) := by
  have h := congrArg δ (show (w : A) * (↑w⁻¹ : A) = 1 by simp)
  simp only [map_mul, map_one, hw] at h
  have hunit : (w : A) * (↑w⁻¹ : A) = 1 := by simp
  linear_combination -(↑w⁻¹ : A) * h - δ (↑w⁻¹ : A) * hunit

/-- Explicit invariant part (a + delta(a))/2. -/
def quadraticFixedEven (a : A) : quadraticFixedSubring δ :=
  ⟨⅟ (2 : A) * (a + δ a), by
    change δ (⅟ (2 : A) * (a + δ a)) = ⅟ (2 : A) * (a + δ a)
    rw [map_mul, quadraticInvolution_inv_two, map_add, hδ]
    ring⟩

/-- The anti-invariant part divided by the anti-invariant unit is invariant. -/
def quadraticFixedOdd (a : A) : quadraticFixedSubring δ :=
  ⟨⅟ (2 : A) * (↑w⁻¹ : A) * (a - δ a), by
    change δ (⅟ (2 : A) * (↑w⁻¹ : A) * (a - δ a)) =
      ⅟ (2 : A) * (↑w⁻¹ : A) * (a - δ a)
    rw [map_mul, map_mul, quadraticInvolution_inv_two,
      quadraticInvolution_inv_root δ w hw, map_sub, hδ]
    ring⟩

theorem quadraticFixed_decompose (a : A) :
    (quadraticFixedEven δ hδ a : A) +
      (quadraticFixedOdd δ hδ w hw a : A) * (w : A) = a := by
  change ⅟ (2 : A) * (a + δ a) + ⅟ (2 : A) * (↑w⁻¹ : A) * (a - δ a) * (w : A) = a
  have ht := mul_invOf_self (2 : A)
  have hu : (w : A) * (↑w⁻¹ : A) = 1 := by simp
  linear_combination a * ht + ⅟ (2 : A) * (a - δ a) * hu

include hw in
/-- Uniqueness of the two invariant coefficients, including in rings with
zero divisors. Only the two stated units are cancelled. -/
theorem quadraticFixed_linear_eq_zero (a b : quadraticFixedSubring δ)
    (h : (a : A) + (b : A) * (w : A) = 0) : a = 0 ∧ b = 0 := by
  have hd : (a : A) - (b : A) * (w : A) = 0 := by
    have hd := congrArg δ h
    simpa only [map_add, map_mul, map_zero,
      (mem_quadraticFixedSubring δ _).mp a.property,
      (mem_quadraticFixedSubring δ _).mp b.property, hw, mul_neg, ← sub_eq_add_neg] using hd
  have ht := mul_invOf_self (2 : A)
  have hu : (w : A) * (↑w⁻¹ : A) = 1 := by simp
  constructor
  · apply Subtype.ext
    change (a : A) = 0
    linear_combination ⅟ (2 : A) * h + ⅟ (2 : A) * hd - (a : A) * ht
  · apply Subtype.ext
    change (b : A) = 0
    linear_combination ⅟ (2 : A) * (↑w⁻¹ : A) * h -
      ⅟ (2 : A) * (↑w⁻¹ : A) * hd -
      (b : A) * (w : A) * (↑w⁻¹ : A) * ht - (b : A) * hu

variable (q : quadraticFixedSubring δ) (hq : (w : A) ^ 2 = (q : A))

/-- Reconstruct the original ring from the fixed subring by adjoining w. -/
def quadraticFixedReconstructionHom : QuadraticEquationAlgebra q →+* A :=
  AdjoinRoot.lift (quadraticFixedSubring δ).subtype (w : A) (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, Subring.subtype_apply, hq, sub_self])

omit [Invertible (2 : A)] in
@[simp] theorem quadraticFixedReconstructionHom_of (a : quadraticFixedSubring δ) :
    quadraticFixedReconstructionHom δ w q hq (AdjoinRoot.of _ a) = (a : A) := by
  simp [quadraticFixedReconstructionHom]

omit [Invertible (2 : A)] in
@[simp] theorem quadraticFixedReconstructionHom_root :
    quadraticFixedReconstructionHom δ w q hq (AdjoinRoot.root _) = (w : A) := by
  simp [quadraticFixedReconstructionHom]

include hδ hw in
theorem quadraticFixedReconstructionHom_bijective :
    Function.Bijective (quadraticFixedReconstructionHom δ w q hq) := by
  have hz (x : QuadraticEquationAlgebra q)
      (hx : quadraticFixedReconstructionHom δ w q hq x = 0) : x = 0 := by
    obtain ⟨a, b, rfl⟩ := quadraticEquation_exists_linear q x
    simp only [map_add, map_mul, quadraticFixedReconstructionHom_of,
      quadraticFixedReconstructionHom_root] at hx
    obtain ⟨ha, hb⟩ := quadraticFixed_linear_eq_zero δ w hw a b hx
    simp [ha, hb]
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, hxy, sub_self]
  · intro a
    refine ⟨AdjoinRoot.of _ (quadraticFixedEven δ hδ a) +
      AdjoinRoot.of _ (quadraticFixedOdd δ hδ w hw a) * AdjoinRoot.root _, ?_⟩
    simpa only [map_add, map_mul, quadraticFixedReconstructionHom_of,
      quadraticFixedReconstructionHom_root] using quadraticFixed_decompose δ hδ w hw a

/-- Effective affine reconstruction, with no noetherian, reducedness, domain
or field hypothesis on A. This does not by itself glue descended charts. -/
def quadraticFixedReconstructionEquiv : QuadraticEquationAlgebra q ≃+* A :=
  RingEquiv.ofBijective (quadraticFixedReconstructionHom δ w q hq)
    (quadraticFixedReconstructionHom_bijective δ hδ w hw q hq)

end
end E11Paper1

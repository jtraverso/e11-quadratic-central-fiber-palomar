module

public import E11Paper1.QuadraticFixedRingDescent
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A T : Type} [CommRing A] [CommRing T]
  (J : Ideal T) (hJ : J ^ 2 = ⊥)

include hJ in
theorem squareZeroIdeal_mul_eq_zero {x y : T} (hx : x ∈ J) (hy : y ∈ J) : x * y = 0 := by
  have h : x * y ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hy
  rw [hJ] at h
  exact Ideal.mem_bot.mp h

variable [Invertible (2 : T)]

/-- Averaging two homomorphisms is multiplicative only with this square-zero
congruence hypothesis. No unrestricted Reynolds ring map is asserted. -/
def squareZeroAverageRingHom (f g : A →+* T) (hfg : ∀ a, f a - g a ∈ J) : A →+* T where
  toFun a := ⅟ (2 : T) * (f a + g a)
  map_one' := by
    simp only [map_one, ← two_mul, mul_one]
    exact invOf_mul_self (2 : T)
  map_mul' x y := by
    simp only [map_mul]
    have hm := squareZeroIdeal_mul_eq_zero J hJ (hfg x) (hfg y)
    have ht := mul_invOf_self (2 : T)
    linear_combination (⅟ (2 : T)) ^ 2 * hm -
      ⅟ (2 : T) * (f x * f y + g x * g y) * ht
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

@[simp]
theorem squareZeroAverageRingHom_apply (f g : A →+* T) (hfg : ∀ a, f a - g a ∈ J) (a : A) :
    squareZeroAverageRingHom J hJ f g hfg a = ⅟ (2 : T) * (f a + g a) := rfl

theorem squareZeroAverageRingHom_quotient (f g : A →+* T) (hfg : ∀ a, f a - g a ∈ J) :
    (Ideal.Quotient.mk J).comp (squareZeroAverageRingHom J hJ f g hfg) =
      (Ideal.Quotient.mk J).comp f := by
  apply RingHom.ext
  intro a
  have he : Ideal.Quotient.mk J (f a) = Ideal.Quotient.mk J (g a) :=
    Ideal.Quotient.eq.mpr (hfg a)
  change Ideal.Quotient.mk J (⅟ (2 : T) * (f a + g a)) = Ideal.Quotient.mk J (f a)
  rw [map_mul, map_add, ← he, ← map_add, ← map_mul]
  congr 1
  have ht := mul_invOf_self (2 : T)
  linear_combination f a * ht

def squareZeroAverageAlgHom {R : Type*} [CommRing R] [Algebra R A] [Algebra R T]
    (f g : A →ₐ[R] T) (hfg : ∀ a, f a - g a ∈ J) : A →ₐ[R] T where
  toRingHom := squareZeroAverageRingHom J hJ f.toRingHom g.toRingHom hfg
  commutes' r := by
    change ⅟ (2 : T) * (f (algebraMap R A r) + g (algebraMap R A r)) = algebraMap R T r
    rw [f.commutes, g.commutes]
    have ht := mul_invOf_self (2 : T)
    linear_combination algebraMap R T r * ht

variable (τ : T ≃+* T) (hτ : Function.Involutive τ)

include hτ in
theorem squareZeroAverageRingHom_conjugate_fixed (f : A →+* T)
    (hf : ∀ a, f a - τ (f a) ∈ J) (a : A) :
    τ (squareZeroAverageRingHom J hJ f (τ.toRingHom.comp f) hf a) =
      squareZeroAverageRingHom J hJ f (τ.toRingHom.comp f) hf a := by
  simp only [squareZeroAverageRingHom_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_add]
  rw [quadraticInvolution_inv_two τ, hτ]
  rw [add_comm]

/-- A lift with infinitesimally conjugate values can be replaced by an
actual invariant lift, without changing its quotient morphism. -/
def squareZeroInvariantLift (f : A →+* T) (hf : ∀ a, f a - τ (f a) ∈ J) :
    A →+* quadraticFixedSubring τ :=
  (squareZeroAverageRingHom J hJ f (τ.toRingHom.comp f) hf).codRestrict _
    (squareZeroAverageRingHom_conjugate_fixed J hJ τ hτ f hf)

@[simp]
theorem squareZeroInvariantLift_apply (f : A →+* T) (hf : ∀ a, f a - τ (f a) ∈ J) (a : A) :
    (squareZeroInvariantLift J hJ τ hτ f hf a : T) = ⅟ (2 : T) * (f a + τ (f a)) := rfl

theorem squareZeroInvariantLift_quotient (f : A →+* T) (hf : ∀ a, f a - τ (f a) ∈ J) :
    (Ideal.Quotient.mk J).comp ((quadraticFixedSubring τ).subtype.comp
        (squareZeroInvariantLift J hJ τ hτ f hf)) =
      (Ideal.Quotient.mk J).comp f :=
  squareZeroAverageRingHom_quotient J hJ f (τ.toRingHom.comp f) hf

end
end E11Paper1

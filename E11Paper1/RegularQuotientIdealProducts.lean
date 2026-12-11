module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Regular.Pow

@[expose] public section

namespace E11Paper1

noncomputable section

variable {A ι : Type} [CommRing A]

/-- Regularity modulo one factor, not comaximality, identifies the product
with the intersection. This applies to distinct coordinate divisors. -/
theorem span_singleton_mul_eq_inf_of_regular_quotient (a b : A)
    (hreg : IsRegular (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    Ideal.span {a * b} = Ideal.span {a} ⊓ Ideal.span {b} := by
  apply le_antisymm
  · rw [← Ideal.span_singleton_mul_span_singleton]
    exact le_inf Ideal.mul_le_left Ideal.mul_le_right
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx.2
    have hy : Ideal.Quotient.mk (Ideal.span {a}) y = 0 := by
      apply hreg.left
      change Ideal.Quotient.mk (Ideal.span {a}) b *
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) b * 0
      rw [mul_zero, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hx.1]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨z, ?_⟩
    rw [hz]
    ring

theorem span_finset_prod_eq_inf_of_regular_quotients (S : Finset ι) (a : ι → A)
    (hreg : ∀ k l, k ≠ l → IsRegular (Ideal.Quotient.mk (Ideal.span {a k}) (a l))) :
    Ideal.span {∏ k ∈ S, a k} = S.inf (fun k => Ideal.span {a k}) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.inf_insert]
    have hp : IsRegular (Ideal.Quotient.mk (Ideal.span {a k}) (∏ l ∈ S, a l)) := by
      rw [map_prod]
      exact IsRegular.prod (fun l hl => hreg k l (fun h => hk (h ▸ hl)))
    rw [span_singleton_mul_eq_inf_of_regular_quotient _ _ hp, ih]

theorem span_finset_prod_radical_of_regular_quotients (S : Finset ι) (a : ι → A)
    (hreg : ∀ k l, k ≠ l → IsRegular (Ideal.Quotient.mk (Ideal.span {a k}) (a l)))
    (hrad : ∀ k, (Ideal.span {a k}).IsRadical) :
    (Ideal.span {∏ k ∈ S, a k}).IsRadical := by
  rw [span_finset_prod_eq_inf_of_regular_quotients S a hreg, Finset.inf_eq_iInf]
  exact Ideal.isRadical_iInf _ (fun k => Ideal.isRadical_iInf _ (fun _ => hrad k))

end
end E11Paper1

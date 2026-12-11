module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

namespace E11Paper1

noncomputable section

theorem ideal_ofList_map_eq_finset_sup {A α : Type} [CommRing A]
    [DecidableEq α] (ks : List α) (a : α → A) :
    Ideal.ofList (ks.map a) = ks.toFinset.sup (fun k => Ideal.span {a k}) := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [ih]

/-- The quotient-ring criterion feeds Mathlib's module-theoretic regular
sequence definition; no replacement predicate for regular sequences is used. -/
theorem isWeaklyRegular_of_regular_quotient_prefixes {A : Type} [CommRing A]
    (rs : List A)
    (h : ∀ n (hn : n < rs.length),
      IsRegular (Ideal.Quotient.mk (Ideal.ofList (rs.take n)) rs[n])) :
    RingTheory.Sequence.IsWeaklyRegular A rs := by
  constructor
  intro n hn
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (h n hn).left
  change Ideal.Quotient.mk _ rs[n] * Ideal.Quotient.mk _ x =
    Ideal.Quotient.mk _ rs[n] * 0
  rw [← map_mul, mul_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem isRegularSequence_of_regular_quotient_prefixes {A : Type} [CommRing A]
    (rs : List A)
    (h : ∀ n (hn : n < rs.length),
      IsRegular (Ideal.Quotient.mk (Ideal.ofList (rs.take n)) rs[n]))
    (hproper : Ideal.ofList rs ≠ ⊤) :
    RingTheory.Sequence.IsRegular A rs := by
  refine ⟨isWeaklyRegular_of_regular_quotient_prefixes rs h, ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact Ne.symm hproper

end
end E11Paper1

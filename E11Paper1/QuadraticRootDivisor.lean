module

public import E11Paper1.QuadraticFixedRingDescent
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

/-!
# The root divisor of a literal quadratic algebra `A[s]/(s² - q)`

Generic commutative algebra, no domain hypothesis:

* `1, s` are linearly independent over `A` in `QuadraticEquationAlgebra q`, so `A` embeds;
* if `q` is a non-zero-divisor of `A`, then so is `s`;
* the literal fibre `A[s]/(s² - q) ⧸ (s)` is `A ⧸ (q)`; in particular `(s)` is radical as soon as
  `(q)` is radical;
* a non-zero-divisor never lies in a minimal prime, so its basic open meets every nonempty open of
  `Spec A`.
-/

namespace E11Paper1
noncomputable section
open Polynomial

variable {A : Type} [CommRing A]

/-- `1, s` are linearly independent over `A` in `A[s]/(s² - q)`. -/
theorem quadraticEquation_linear_eq_zero (q a b : A)
    (h : AdjoinRoot.of (X ^ 2 - C q) a + AdjoinRoot.of _ b * AdjoinRoot.root (X ^ 2 - C q) = 0) :
    a = 0 ∧ b = 0 := by
  nontriviality A
  have hm : (X ^ 2 - C q : A[X]).Monic := monic_X_pow_sub_C q (by norm_num)
  have h' : AdjoinRoot.mk (X ^ 2 - C q) (C a + C b * X) = 0 := by
    simpa [AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at h'
  obtain ⟨r, hr⟩ := h'
  have hr0 : r = 0 := by
    by_contra hne
    have h1 := congrArg natDegree hr
    rw [hm.natDegree_mul' hne, natDegree_X_pow_sub_C] at h1
    have : (C a + C b * X).natDegree ≤ 1 := by compute_degree
    omega
  rw [hr0, mul_zero] at hr
  constructor
  · simpa using congrArg (coeff · 0) hr
  · simpa using congrArg (coeff · 1) hr

/-- The coefficient ring embeds into the literal quadratic algebra. -/
theorem quadraticEquation_of_injective (q : A) :
    Function.Injective (AdjoinRoot.of (X ^ 2 - C q)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact (quadraticEquation_linear_eq_zero q a 0 (by simp [ha])).1

/-- **The root `s` is a non-zero-divisor** as soon as `q = s²` is one in `A`. -/
theorem quadraticEquation_root_isRegular {q : A} (hq : IsRegular q) :
    IsRegular (AdjoinRoot.root (X ^ 2 - C q)) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  simp only at hxy
  rw [← sub_eq_zero]
  obtain ⟨a, b, hab⟩ := quadraticEquation_exists_linear q (x - y)
  have h0 : AdjoinRoot.root (X ^ 2 - C q) * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
  rw [hab] at h0
  have h1 : AdjoinRoot.of (X ^ 2 - C q) (b * q) + AdjoinRoot.of _ a * AdjoinRoot.root _ = 0 := by
    rw [← h0, map_mul, ← quadraticEquation_root_sq]; ring
  obtain ⟨hbq, ha⟩ := quadraticEquation_linear_eq_zero q _ _ h1
  have hb : b = 0 := hq.right (by simpa using hbq)
  rw [hab, ha, hb]; simp

theorem quadraticEquationFibre_root (q : A) :
    (X ^ 2 - C q : A[X]).eval₂ (Ideal.Quotient.mk (Ideal.span {q})) 0 = 0 := by
  simp

/-- The literal fibre map `A[s]/(s² - q) → A ⧸ (q)`, `s ↦ 0`. -/
def quadraticEquationFibreHom (q : A) : QuadraticEquationAlgebra q →+* A ⧸ Ideal.span {q} :=
  AdjoinRoot.lift (Ideal.Quotient.mk _) 0 (quadraticEquationFibre_root q)

@[simp] theorem quadraticEquationFibreHom_of (q a : A) :
    quadraticEquationFibreHom q (AdjoinRoot.of _ a) = Ideal.Quotient.mk _ a :=
  AdjoinRoot.lift_of _

@[simp] theorem quadraticEquationFibreHom_root (q : A) :
    quadraticEquationFibreHom q (AdjoinRoot.root _) = 0 :=
  AdjoinRoot.lift_root _

theorem quadraticEquationFibreHom_surjective (q : A) :
    Function.Surjective (quadraticEquationFibreHom q) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨AdjoinRoot.of _ a, quadraticEquationFibreHom_of q a⟩

/-- **The kernel of the literal fibre map is exactly the root ideal `(s)`.** -/
theorem quadraticEquationFibreHom_ker (q : A) :
    RingHom.ker (quadraticEquationFibreHom q) = Ideal.span {AdjoinRoot.root (X ^ 2 - C q)} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨a, b, rfl⟩ := quadraticEquation_exists_linear q x
    simp only [map_add, map_mul, quadraticEquationFibreHom_of, quadraticEquationFibreHom_root,
      mul_zero, add_zero, Ideal.Quotient.eq_zero_iff_mem] at hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine Ideal.mem_span_singleton'.mpr
      ⟨AdjoinRoot.of _ c * AdjoinRoot.root _ + AdjoinRoot.of _ b, ?_⟩
    rw [map_mul, ← quadraticEquation_root_sq]; ring
  · rw [Ideal.span_le]
    rintro _ rfl
    simp

/-- The literal fibre `A[s]/(s² - q) ⧸ (s) ≃ A ⧸ (q)`. -/
def quadraticEquationFibreEquiv (q : A) :
    (QuadraticEquationAlgebra q ⧸ Ideal.span {AdjoinRoot.root (X ^ 2 - C q)}) ≃+*
      A ⧸ Ideal.span {q} :=
  (Ideal.quotEquivOfEq (quadraticEquationFibreHom_ker q).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quadraticEquationFibreHom_surjective q))

/-- **The root divisor `(s)` is radical** as soon as `(q)` is radical in `A`. -/
theorem quadraticEquation_root_isRadical {q : A} (hq : (Ideal.span {q}).IsRadical) :
    (Ideal.span {AdjoinRoot.root (X ^ 2 - C q)}).IsRadical := by
  haveI : IsReduced (A ⧸ Ideal.span {q}) := (Ideal.isRadical_iff_quotient_reduced _).mp hq
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [← quadraticEquationFibreHom_ker, RingHom.mem_ker] at hn ⊢
  rw [map_pow] at hn
  exact IsReduced.eq_zero _ ⟨n, hn⟩

/-- A non-zero-divisor lies in no minimal prime. -/
theorem notMem_minimalPrime_of_isRegular {B : Type} [CommRing B] {a : B} (ha : IsRegular a)
    {p : Ideal B} (hp : p ∈ minimalPrimes B) : a ∉ p := by
  intro hap
  have hnzd : a ∈ nonZeroDivisors B :=
    ha.mem_nonZeroDivisors
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hap hnzd

/-- **The basic open of a non-zero-divisor meets every nonempty open of `Spec B`.** -/
theorem basicOpen_meets_of_isRegular {B : Type} [CommRing B] {a : B} (ha : IsRegular a)
    (O : Set (PrimeSpectrum B)) (hO : IsOpen O) (hne : O.Nonempty) :
    (O ∩ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B))).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hO
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  haveI : p.IsPrime := hp.1.1
  refine ⟨⟨p, inferInstance⟩, hfO ?_, ?_⟩
  · intro hfp
    exact hxf (hpx hfp)
  · exact notMem_minimalPrime_of_isRegular ha hp

end
end E11Paper1

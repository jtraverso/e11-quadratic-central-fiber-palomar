module

public import E11Paper1.OriginalPencilSmoothCoordinates
public import E11Paper1.HodgeSparseCircuitObstruction
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace E11Paper1
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace OriginalSmoothSparseJacobian

private abbrev P := MvPolynomial (Fin 4) ℂ
private abbrev E (i : Fin 10) (v : DeltaVertex) :=
  originalPencilSmoothExponentEquiv i (originalPencilSparseExponent i.succ v)

private def weight (i : Fin 10) (j k : Fin 4) : ℤ :=
  let M := (globalConeMatrix (originalPencilCone i.succ)).transpose
  M.det * M.adjugate j k

private theorem weights (i : Fin 10) (j : Fin 4) (v : DeltaVertex) :
    ∑ k : Fin 4, weight i j k * ((E i v k : ℤ) - 1) = deltaVertexCoord v j := by
  simp only [E, originalPencilSmoothExponentEquiv_apply]
  revert j v
  fin_cases i <;> decide

private theorem circuit (i : Fin 10) :
    E i 0 + E i 0 + E i 1 = E i 2 + E i 4 + E i 5 := by
  have h : (originalPencilSparseExponent i.succ 0 + originalPencilSparseExponent i.succ 0 +
        originalPencilSparseExponent i.succ 1) =
      originalPencilSparseExponent i.succ 2 + originalPencilSparseExponent i.succ 4 +
        originalPencilSparseExponent i.succ 5 := by
    apply Subtype.ext
    ext k
    simp only [originalPencilSparseExponent, AddMemClass.mk_add_mk, Pi.add_apply,
      deltaVertexCoord, deltaSupportCoord]
    fin_cases k <;> norm_num <;> ring
  simpa only [map_add] using congrArg (originalPencilSmoothExponentEquiv i) h

private theorem constant_exp (i : Fin 10) : E i (originalPencilCartierVertex i.succ) = 0 := by
  have h : originalPencilSparseExponent i.succ (originalPencilCartierVertex i.succ) = 0 := by
    apply Subtype.ext
    exact add_neg_cancel _
  change originalPencilSmoothExponentEquiv i (originalPencilSparseExponent i.succ
    (originalPencilCartierVertex i.succ)) = 0
  rw [h, map_zero]

private def m {D : Type} [CommRing D] [Algebra ℂ D] (i : Fin 10) (x : Fin 4 → D) (v : DeltaVertex) : D :=
  aeval x (monomial (E i v) (1 : ℂ))

private theorem eval_add_monomial {D : Type} [CommRing D] [Algebra ℂ D]
    (x : Fin 4 → D) (a b : Fin 4 →₀ ℕ) :
    aeval x (monomial (a + b) (1 : ℂ)) =
      aeval x (monomial a (1 : ℂ)) * aeval x (monomial b (1 : ℂ)) := by
  rw [← map_mul (aeval x), monomial_mul, one_mul]

/-- The sparse equation has no zero where all logarithmic derivatives
vanish, even if some original coordinates vanish. -/
theorem no_log_critical {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (x : Fin 4 → D)
    (hb : aeval x (originalPencilSmoothSparsePolynomial i) = 0)
    (hd : ∀ k, aeval x (X k * pderiv k (originalPencilSmoothSparsePolynomial i)) = 0) :
    False := by
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap ℂ D).injective
  let z := m i x
  have hsum : ∑ v, z v = 0 := by
    simpa only [originalPencilSmoothSparsePolynomial, map_sum, m, z, E] using hb
  have hexp (k : Fin 4) : ∑ v, (E i v k : D) * z v = 0 := by
    have h := hd k
    simp only [originalPencilSmoothSparsePolynomial, map_sum, Finset.mul_sum,
      X_mul_pderiv_monomial, nsmul_eq_mul, map_mul, map_natCast, m, z, E] at h ⊢
    exact h
  have hm (j : Fin 4) : ∑ v, (deltaVertexCoord v j : D) * z v = 0 := by
    have hw (v : DeltaVertex) :
        (deltaVertexCoord v j : D) =
          ∑ k : Fin 4, (weight i j k : D) * ((E i v k : D) - 1) := by
      exact_mod_cast (weights i j v).symm
    calc
      _ = ∑ v, ∑ k : Fin 4, ((weight i j k : D) * ((E i v k : D) - 1)) * z v := by
        simp only [hw, Finset.sum_mul]
      _ = ∑ k : Fin 4, (weight i j k : D) * ∑ v, ((E i v k : D) - 1) * z v := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := by simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hexp, hsum, sub_self,
        mul_zero, Finset.sum_const_zero]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have hs1 : (Fin.succ 0 : Fin 6) = 1 := by decide
  have hs2 : (Fin.succ (Fin.succ 0) : Fin 6) = 2 := by decide
  have hs3 : (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 6) = 3 := by decide
  have hs4 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) : Fin 6) = 4 := by decide
  have hs5 : (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) : Fin 6) = 5 := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hs1, hs2, hs3, hs4, hs5, add_zero]
    at hsum h0 h1 h2 h3
  norm_num [deltaVertexCoord, deltaSupportCoord] at h0 h1
  change ((0 : ℤ) : D) * z 0 + (((0 : ℤ) : D) * z 1 + (((0 : ℤ) : D) * z 2 +
    (((0 : ℤ) : D) * z 3 + (((4 : ℤ) : D) * z 4 + ((-4 : ℤ) : D) * z 5)))) = 0 at h2
  change ((0 : ℤ) : D) * z 0 + (((-2 : ℤ) : D) * z 1 + (((-2 : ℤ) : D) * z 2 +
    (((2 : ℤ) : D) * z 3 + (((-2 : ℤ) : D) * z 4 + ((2 : ℤ) : D) * z 5)))) = 0 at h3
  norm_num at h2 h3
  have e25 : z 2 = z 5 := by
    apply sub_eq_zero.mp
    have h : (4 : D) * (z 2 - z 5) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have e45 : z 4 = z 5 := by
    apply sub_eq_zero.mp
    have h : (4 : D) * (z 4 - z 5) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rw [e25, e45] at hsum h0 h3
  have e5 : z 5 = -z 1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    have h : (4 : D) * (z 5 + z 1) = 0 := by linear_combination hsum + h0
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have e3 : z 3 = 0 := by
    rw [e5] at h3
    have h : (2 : D) * z 3 = 0 := by linear_combination h3
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have e0 : z 0 = 2 * z 1 := by
    rw [e5, e3] at hsum
    linear_combination hsum
  have he : z 0 * z 0 * z 1 = z 2 * z 4 * z 5 := by
    have h := congrArg (fun e => aeval x (monomial e (1 : ℂ))) (circuit i)
    simpa only [eval_add_monomial, z, m] using h
  have hcub : z 1 ^ 3 = 0 := by
    rw [e0, e25, e45, e5] at he
    have h : (5 : D) * z 1 ^ 3 = 0 := by linear_combination he
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hz : z 1 = 0 := eq_zero_of_pow_eq_zero hcub
  have hconst : z (originalPencilCartierVertex i.succ) = 1 := by
    simp [z, m, constant_exp]
  have hall : ∀ v : DeltaVertex, z v = 0 := by
    intro v
    fin_cases v
    · change z 0 = 0
      rw [e0, hz, mul_zero]
    · exact hz
    · change z 2 = 0
      rw [e25, e5, hz, neg_zero]
    · exact e3
    · change z 4 = 0
      rw [e45, e5, hz, neg_zero]
    · change z 5 = 0
      rw [e5, hz, neg_zero]
  exact zero_ne_one ((hall _).symm.trans hconst)

/-- On the literal quadratic pencil, the evaluated equation and its root
and logarithmic coordinate derivatives cannot all vanish when the root is nonzero. -/
theorem quadratic_jacobian_nonvanishing {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (x : Fin 4 → D) (s : D) (hs : s ≠ 0)
    (hF : (∏ j, x j) + s ^ 2 * aeval x (originalPencilSmoothSparsePolynomial i) = 0)
    (hds : 2 * s * aeval x (originalPencilSmoothSparsePolynomial i) = 0)
    (hdx : ∀ j, (∏ k, x k) +
      s ^ 2 * aeval x (X j * pderiv j (originalPencilSmoothSparsePolynomial i)) = 0) :
    False := by
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap ℂ D).injective
  have hb := (mul_eq_zero.mp hds).resolve_left (mul_ne_zero (by norm_num) hs)
  have hp : ∏ j, x j = 0 := by simpa only [hb, mul_zero, add_zero] using hF
  refine no_log_critical i x hb fun j => ?_
  have h := hdx j
  rw [hp, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs)

end OriginalSmoothSparseJacobian
end
end E11Paper1

module

public import E11Paper1.UniversalSectorPolynomialCharts
public import E11Paper1.OriginalSectorGluedModels
public import E11Paper1.OriginalSmoothSparseJacobian
public import E11Paper1.JacobianLocalizedSmooth

@[expose] public section

namespace E11Paper1
noncomputable section
open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace OriginalSectorGraphSmoothness
open UniversalSectorFan

private def logDeriv {σ : Type} (l : σ) (p : MvPolynomial σ ℂ) :=
  X l * pderiv l p

private theorem log_add {σ : Type} (l : σ) (p q : MvPolynomial σ ℂ) :
    logDeriv l (p + q) = logDeriv l p + logDeriv l q := by
  simp [logDeriv, mul_add]

private theorem log_mul {σ : Type} (l : σ) (p q : MvPolynomial σ ℂ) :
    logDeriv l (p * q) = logDeriv l p * q + p * logDeriv l q := by
  rw [logDeriv, pderiv_mul, mul_add]
  simp [logDeriv, mul_assoc, mul_left_comm]

private theorem log_neg {σ : Type} (l : σ) (p : MvPolynomial σ ℂ) :
    logDeriv l (-p) = -logDeriv l p := by
  simp [logDeriv]

private theorem log_sub {σ : Type} (l : σ) (p q : MvPolynomial σ ℂ) :
    logDeriv l (p - q) = logDeriv l p - logDeriv l q := by
  rw [sub_eq_add_neg, log_add, log_neg, sub_eq_add_neg]

private theorem log_X {σ : Type} [DecidableEq σ] (j k : σ) :
    logDeriv j (X k) = if j = k then X k else 0 := by
  by_cases h : j = k
  · subst k
    simp [logDeriv]
  · simp [logDeriv, h, Ne.symm h]

/-- The logarithmic chain rule for a monomial substitution, with no
invertibility conditions on the coordinates. -/
private theorem log_substitution (l : Fin 5) (y : Fin 4 → HypAmbient) (n : Fin 4 → ℕ)
    (hy : ∀ j, logDeriv l (y j) = (n j : HypAmbient) * y j)
    (p : MvPolynomial (Fin 4) ℂ) :
    logDeriv l (aeval y p) = ∑ j, (n j : HypAmbient) * aeval y (logDeriv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [logDeriv]
  | add p q hp hq =>
    simp only [map_add, log_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, aeval_X, log_mul, hp, hy]
    simp only [log_mul, map_add, map_mul, aeval_X, mul_add, Finset.sum_add_distrib]
    have hfirst :
        (∑ j, (n j : HypAmbient) * (aeval y (logDeriv j p) * y k)) =
          (∑ j, (n j : HypAmbient) * aeval y (logDeriv j p)) * y k := by
      simp only [Finset.sum_mul, mul_assoc]
    have hlast :
        (∑ j, (n j : HypAmbient) * (aeval y p * aeval y (logDeriv j (X k)))) =
          aeval y p * ((n k : HypAmbient) * y k) := by
      rw [Finset.sum_eq_single k]
      · simp [logDeriv, mul_left_comm]
      · intro j _ hj
        simp [log_X, hj]
      · simp
    rw [hfirst, hlast, ← mul_assoc]

private def degree (c : Fin 15) (v : Fin 6) (l : Fin 5) : ℕ :=
  (pair (ray c l) (character v)).toNat

private def coord (c : Fin 15) (j : Fin 4) : HypAmbient :=
  positiveCoefficientEquiv c (originalCoordinates c j)

private def coeff (c : Fin 15) : HypAmbient := positiveCoefficientEquiv c (charMonomial c 5)

private theorem char_log (c : Fin 15) (v : Fin 6) (l : Fin 5) :
    logDeriv l (positiveCoefficientEquiv c (charMonomial c v)) =
      (degree c v l : HypAmbient) * positiveCoefficientEquiv c (charMonomial c v) := by
  let m : Cone c := ⟨character v, fun r hr => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact character_nonnegative c v j⟩
  change logDeriv l (positiveCoefficientEquiv c (AddMonoidAlgebra.single m 1)) =
    (degree c v l : HypAmbient) * positiveCoefficientEquiv c (AddMonoidAlgebra.single m 1)
  have hd : exponentEquiv c m l = degree c v l := by
    apply Int.ofNat_inj.mp
    rw [exponentEquiv_apply]
    exact (Int.toNat_of_nonneg (character_nonnegative c v l)).symm
  rw [positiveCoefficientEquiv_single, logDeriv, X_mul_pderiv_monomial, hd, nsmul_eq_mul]

private theorem coord_log (c : Fin 15) (j : Fin 4) (l : Fin 5) :
    logDeriv l (coord c j) = (degree c j.castSucc.castSucc l : HypAmbient) * coord c j := by
  fin_cases j
  · exact char_log c 0 l
  · exact char_log c 1 l
  · exact char_log c 2 l
  · change logDeriv l (positiveCoefficientEquiv c (-charMonomial c 3)) =
      (degree c 3 l : HypAmbient) * positiveCoefficientEquiv c (-charMonomial c 3)
    rw [map_neg, log_neg, char_log, mul_neg]

/-- The graph equation on the actual polynomial presentation of each chart. -/
def equation (i : Fin 10) (c : Fin 15) : HypAmbient :=
  positiveCoefficientEquiv c (OriginalSectorGlued.graphEquation i c)

private theorem equation_eq (i : Fin 10) (c : Fin 15) :
    equation i c = coeff c - aeval (coord c) (originalPencilSmoothSparsePolynomial i) := by
  have h := opIncSparse_map i (positiveCoefficientEquiv c).toAlgHom (originalCoordinates c)
  change positiveCoefficientEquiv c (opIncSparse i (originalCoordinates c)) =
    aeval (coord c) (originalPencilSmoothSparsePolynomial i) at h
  rw [equation, OriginalSectorGlued.graphEquation_eq, map_sub, h]
  rfl

private def selected : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]

private def functional : Fin 5 → Lattice :=
  ![![2,0,0,1,0], ![0,2,0,1,0], ![0,0,2,1,0], ![0,0,0,1,0], ![0,0,0,-1,2]]

private def weight (c : Fin 15) (j l : Fin 5) : ℤ :=
  pair (functional j) (dual c l)

private theorem left_inverse (c : Fin 15) (j k : Fin 5) :
    ∑ l : Fin 5, weight c j l * (degree c (selected k) l : ℤ) = if j = k then 2 else 0 := by
  exact (by decide +kernel : ∀ (c : Fin 15) (j k : Fin 5),
    ∑ l : Fin 5, weight c j l * (degree c (selected k) l : ℤ) = if j = k then 2 else 0) c j k

private theorem combine {D : Type} [CommRing D] (c : Fin 15) (a : Fin 5 → D)
    (h : ∀ l, ∑ j : Fin 5, (degree c (selected j) l : D) * a j = 0) (j : Fin 5) :
    (2 : D) * a j = 0 := by
  have hc (k : Fin 5) :
      ∑ l : Fin 5, (weight c j l : D) * (degree c (selected k) l : D) =
        if j = k then 2 else 0 := by
    have hw := congrArg (fun z : ℤ => (z : D)) (left_inverse c j k)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite,
      Int.cast_ofNat, Int.cast_zero] using hw
  calc
    (2 : D) * a j = ∑ k : Fin 5, (if j = k then 2 else 0) * a k := by
      simp [ite_mul]
    _ = ∑ k : Fin 5, ∑ l : Fin 5,
        (weight c j l : D) * ((degree c (selected k) l : D) * a k) := by
      simp only [← hc, Finset.sum_mul, mul_assoc]
    _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

/-- The derivatives of the whole graph equation cannot vanish at any zero.
This also applies on the toroidal boundary, where chart coordinates may vanish. -/
theorem logarithmic_jacobian_nonvanishing {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (c : Fin 15) (u : Fin 5 → D)
    (hF : aeval u (equation i c) = 0) :
    ∃ l, u l * aeval u (pderiv l (equation i c)) ≠ 0 := by
  classical
  by_contra! hall
  let x : Fin 4 → D := fun j => aeval u (coord c j)
  let f := originalPencilSmoothSparsePolynomial i
  let a : Fin 5 → D := Fin.lastCases (aeval u (coeff c)) (fun j => -aeval x (logDeriv j f))
  have heval (p : MvPolynomial (Fin 4) ℂ) : aeval u (aeval (coord c) p) = aeval x p := by
    have h : (aeval u).comp (aeval (coord c)) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [x]
    exact AlgHom.congr_fun h p
  have hlog (l : Fin 5) : aeval u (logDeriv l (equation i c)) = 0 := by
    simpa only [logDeriv, map_mul, aeval_X] using hall l
  have hs (l : Fin 5) : ∑ j : Fin 5, (degree c (selected j) l : D) * a j = 0 := by
    have h := hlog l
    have h5 : logDeriv l (coeff c) = (degree c 5 l : HypAmbient) * coeff c := char_log c 5 l
    rw [equation_eq, log_sub, h5,
      log_substitution l (coord c) (fun j => degree c j.castSucc.castSucc l) (fun j => coord_log c j l)] at h
    simp only [map_sub, map_sum, map_mul, map_natCast, heval] at h
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin 4, (degree c (selected j.castSucc) l : D) * -aeval x (logDeriv j f)) +
      (degree c 5 l : D) * aeval u (coeff c) = 0
    have hsel (j : Fin 4) : selected j.castSucc = j.castSucc.castSucc := by
      fin_cases j <;> rfl
    simp only [hsel, mul_neg, Finset.sum_neg_distrib]
    rwa [neg_add_eq_sub]
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap ℂ D).injective
  have hz (j : Fin 5) : a j = 0 :=
    (mul_eq_zero.mp (combine c a hs j)).resolve_left (by norm_num)
  have hb₀ : aeval u (coeff c) = 0 := by simpa only [a, Fin.lastCases_last] using hz (Fin.last 4)
  have hb : aeval x f = 0 := by
    rw [equation_eq, map_sub, heval, hb₀, zero_sub, neg_eq_zero] at hF
    exact hF
  apply OriginalSmoothSparseJacobian.no_log_critical i x hb
  intro j
  change aeval x (logDeriv j f) = 0
  simpa only [a, Fin.lastCases_castSucc, neg_eq_zero] using hz j.castSucc

/-- The ordinary Jacobian criterion follows from the logarithmic one. -/
theorem jacobian_nonvanishing {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (c : Fin 15) (u : Fin 5 → D)
    (hF : aeval u (equation i c) = 0) :
    ∃ l, aeval u (pderiv l (equation i c)) ≠ 0 := by
  obtain ⟨l, hl⟩ := logarithmic_jacobian_nonvanishing i c u hF
  exact ⟨l, fun h => hl (by rw [h, mul_zero])⟩

/-- The polynomial graph charts of all ten generic-sector models are smooth
over ℂ, including the original coordinate zero loci. -/
theorem polynomial_quotient_smooth (i : Fin 10) (c : Fin 15) :
    Algebra.Smooth ℂ (HypChartRing (equation i c)) := by
  let v : Fin 1 → HypAmbient := fun _ => equation i c
  have hs : Algebra.Smooth ℂ (JacobianQuotient v) := by
    refine jacobianQuotient_smooth_of_cover v (fun l : Fin 5 => fun _ => l)
      (fun _ => Function.injective_of_subsingleton _) ?_
    intro D _ _ _ u hu
    obtain ⟨l, hl⟩ := jacobian_nonvanishing i c u (hu 0)
    refine ⟨l, ?_⟩
    rw [jacobianMinor, Matrix.det_fin_one]
    exact hl
  let e : JacobianQuotient v ≃ₐ[ℂ] HypChartRing (equation i c) :=
    Ideal.quotientEquivAlgOfEq ℂ (by simp [v])
  exact Algebra.Smooth.of_equiv e

end OriginalSectorGraphSmoothness
end
end E11Paper1

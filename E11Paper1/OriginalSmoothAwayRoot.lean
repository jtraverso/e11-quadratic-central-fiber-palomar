module

public import E11Paper1.OriginalSmoothQuadraticPresentation
public import E11Paper1.JacobianLocalizedSmooth

@[expose] public section

namespace E11Paper1
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

namespace OriginalSmoothAwayRoot

private theorem jacobian_smooth_away {k σ : Type} [Field k] [Fintype σ]
    {m : ℕ} {ι : Type} (v : Fin m → MvPolynomial σ k) (ix : ι → Fin m → σ)
    (hinj : ∀ j, Function.Injective (ix j)) (r : MvPolynomial σ k)
    (hc : ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra k D] (u : σ → D),
      (∀ j, aeval u (v j) = 0) → aeval u r ≠ 0 →
      ∃ j, aeval u (jacobianMinor v (ix j)) ≠ 0) :
    Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range v)) r)) := by
  let A := JacobianQuotient v
  let r₀ : A := Ideal.Quotient.mk _ r
  let L := Localization.Away r₀
  let d (j : ι) : A := Ideal.Quotient.mk _ (jacobianMinor v (ix j))
  let s : Set L := Set.range (fun j => algebraMap A L (d j))
  have hs : Ideal.span s = ⊤ := by
    by_contra hn
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hn
    letI := Ideal.Quotient.field M
    let g : A →ₐ[k] L ⧸ M := (Ideal.Quotient.mkₐ k M).comp (IsScalarTower.toAlgHom k A L)
    let u : σ → L ⧸ M := fun i => g (Ideal.Quotient.mk _ (X i))
    have hu (p : MvPolynomial σ k) : aeval u p = g (Ideal.Quotient.mk _ p) := by
      have he : aeval u = g.comp (Ideal.Quotient.mkₐ k _) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [aeval_X]
        rfl
      exact congrArg (fun f : MvPolynomial σ k →ₐ[k] L ⧸ M => f p) he
    have hr : aeval u r ≠ 0 := by
      rw [hu]
      exact (IsUnit.map (Ideal.Quotient.mk M) (IsLocalization.Away.algebraMap_isUnit r₀)).ne_zero
    have hz (j : Fin m) : (Ideal.Quotient.mk (Ideal.span (Set.range v)) (v j) : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
    obtain ⟨j, hj⟩ := hc _ u (fun j => by rw [hu, hz, map_zero]) hr
    apply hj
    rw [hu]
    change Ideal.Quotient.mk M (algebraMap A L (d j)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨j, rfl⟩))
  change Algebra.Smooth k L
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap k L) s hs ?_
  rintro ⟨_, j, rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  let B := Localization.Away (d j)
  let L' := Localization.Away (algebraMap A B r₀)
  haveI : Algebra.Smooth k B := jacobianLocalization_smooth v (ix j) (hinj j)
  haveI : Algebra.Smooth B L' := Algebra.Smooth.of_isLocalization_Away (algebraMap A B r₀)
  haveI : Algebra.Smooth k L' := Algebra.Smooth.comp k B L'
  let e := IsLocalization.algEquiv (Submonoid.powers (r₀ * d j)) L'
    (Localization.Away (algebraMap A L (d j)))
  exact Algebra.Smooth.of_equiv (e.restrictScalars k)

open OriginalSmoothQuadraticPresentation (multivariateEquation Multivariate multivariateEquiv multivariateEquiv_root)
open OriginalFinalNormalizationCharts (ChartRing)

private theorem deriv0_rename (p : MvPolynomial (Fin 4) ℂ) :
    pderiv (none : Option (Fin 4)) (rename some p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x, _, hx⟩ := mem_vars_rename some p h
  cases hx

private theorem central_derivative (j : Fin 4) :
    X j * pderiv j (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) ℂ)) = ∏ k : Fin 4, X k := by
  have he : monomial (∑ k : Fin 4, Finsupp.single k 1) (1 : ℂ) = ∏ k : Fin 4, X k := by
    simpa only [MvPolynomial.X] using
      (monomial_sum_one (R := ℂ) Finset.univ (fun k : Fin 4 => Finsupp.single k (1 : ℕ)))
  rw [← he, X_mul_pderiv_monomial]
  simp [Finsupp.finset_sum_apply, Finsupp.single_apply]

private theorem multivariate_critical {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D]
    (i : Fin 10) (u : Option (Fin 4) → D)
    (hF : aeval u (multivariateEquation i) = 0) (hr : u none ≠ 0)
    (hd : ∀ j, aeval u (pderiv j (multivariateEquation i)) = 0) : False := by
  let x : Fin 4 → D := fun j => u (some j)
  let P : MvPolynomial (Fin 4) ℂ := ∏ j, X j
  let B := originalPencilSmoothSparsePolynomial i
  have hf : multivariateEquation i = rename some P + X none ^ 2 * rename some B := rfl
  have hrename (p : MvPolynomial (Fin 4) ℂ) : aeval u (rename some p) = aeval x p := by
    have h : (aeval u : MvPolynomial (Option (Fin 4)) ℂ →ₐ[ℂ] D).comp (rename some) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [x]
    exact congrArg (fun g : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] D => g p) h
  have hp : aeval x P = ∏ k, x k := by simp [P]
  have hnone : pderiv none (multivariateEquation i) = 2 * X none * rename some B := by
    rw [hf]
    simp [deriv0_rename]
    ring
  have hsome (j : Fin 4) :
      X (some j) * pderiv (some j) (multivariateEquation i) =
      rename some P + X none ^ 2 * rename some (X j * pderiv j B) := by
    have hprod : X (some j) * rename some (pderiv j P) = rename some P := by
      rw [← MvPolynomial.rename_X, ← map_mul]
      exact congrArg (rename some) (central_derivative j)
    have hn : (none : Option (Fin 4)) ≠ some j := by simp
    rw [hf]
    simp only [map_add, pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, hn,
      if_false, mul_zero, zero_mul, zero_add, pderiv_rename (Option.some_injective (Fin 4))]
    rw [mul_add, hprod, map_mul, MvPolynomial.rename_X]
    ring
  have F := hF
  rw [hf, map_add, map_mul, map_pow, aeval_X, hrename, hrename, hp] at F
  have hds := hd none
  rw [hnone, map_mul, map_mul, map_ofNat, aeval_X, hrename] at hds
  refine OriginalSmoothSparseJacobian.quadratic_jacobian_nonvanishing i x (u none) hr F hds fun j => ?_
  have H : aeval u (X (some j) * pderiv (some j) (multivariateEquation i)) = 0 := by
    rw [map_mul, hd, mul_zero]
  rw [hsome, map_add, map_mul, map_pow, aeval_X, hrename, hrename, hp] at H
  exact H

private abbrev Coordinates := Option (Fin 4)
private abbrev rels (i : Fin 10) : Fin 1 → MvPolynomial Coordinates ℂ := fun _ => multivariateEquation i
private abbrev multiRoot (i : Fin 10) : Multivariate i := Ideal.Quotient.mk _ (X none)

private theorem localized_smooth (i : Fin 10) : Algebra.Smooth ℂ (Localization.Away (multiRoot i)) := by
  let v := rels i
  let r : MvPolynomial Coordinates ℂ := X none
  let a : Coordinates → Fin 1 → Coordinates := fun j _ => j
  have H : Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range v)) r)) := by
    apply jacobian_smooth_away v a (fun _ _ _ _ => Subsingleton.elim _ _) r
    intro D _ _ _ u hu hr
    by_contra hn
    push_neg at hn
    apply multivariate_critical i u (hu 0) (by simpa [r] using hr)
    intro j
    simpa [jacobianMinor, a, v, Matrix.det_fin_one] using hn j
  let A := JacobianQuotient v
  let hI : Ideal.span ({multivariateEquation i} : Set (MvPolynomial Coordinates ℂ)) =
      Ideal.span (Set.range v) := by simp [v]
  let e : Multivariate i ≃ₐ[ℂ] A := Ideal.quotientEquivAlgOfEq ℂ hI
  have e_r : e (multiRoot i) = Ideal.Quotient.mk (Ideal.span (Set.range v)) r :=
    Ideal.quotientEquivAlgOfEq_mk ℂ hI r
  let rA : A := Ideal.Quotient.mk (Ideal.span (Set.range v)) r
  let eL := IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers (multiRoot i))
    (T := Submonoid.powers rA) (Localization.Away (multiRoot i)) (Localization.Away rA) e (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers e_r)
  exact Algebra.Smooth.of_equiv eL.symm

private theorem awayClosed_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : AwayIntegrallyClosed A) : AwayIntegrallyClosed B := by
  intro b hb z hz
  let L := Localization.Away b
  letI : Algebra A L := ((algebraMap B L).comp e.toRingHom).toAlgebra
  let M := (Submonoid.powers b).map e.symm.toRingHom
  haveI : IsLocalization M L := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers b) L e.symm
  have hM : M ≤ nonZeroDivisors A := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← MulEquivClass.map_nonZeroDivisors e.symm]
    exact ⟨x, Submonoid.powers_le.mpr hb hx, rfl⟩
  have hz' : IsIntegral A z := isIntegralElem_of_base_ringEquiv e (algebraMap B L) hz
  obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp (h.isIntegrallyClosedIn L M hM)).2 hz'
  exact ⟨e a, ha⟩

/-- Integral closedness on the actual root-invertible chart, using the
Jacobian criterion on its literal multivariate presentation. -/
theorem away_closed (i : Fin 10) :
    AwayIntegrallyClosed (Localization.Away (OriginalSmoothTargetDenominator.root i)) := by
  let s := OriginalSmoothTargetDenominator.root i
  let eL := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers s)
    (T := Submonoid.powers (multiRoot i)) (Localization.Away s)
    (Localization.Away (multiRoot i)) (multivariateEquiv i) (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (multivariateEquiv_root i))
  letI : Algebra.Smooth ℂ (Localization.Away (multiRoot i)) := localized_smooth i
  have h : AwayIntegrallyClosed (Localization.Away (multiRoot i)) :=
    awayIntegrallyClosed_of_smooth ℂ (Localization.Away (multiRoot i))
  exact awayClosed_equiv eL.symm h

def absoluteSections (i : Fin 10) :=
  OriginalSmoothTargetRootExtension.absoluteSections i (away_closed i)

end OriginalSmoothAwayRoot
end
end E11Paper1

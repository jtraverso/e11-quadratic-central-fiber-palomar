module

public import E11Paper1.SmoothOneActiveGeometry
public import E11Paper1.AffineUnitParameterZeroFiber
public import E11Paper1.CoordinateChartStrictSNC

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (e : Fin 4 ≃ Fin 1 ⊕ Fin 3)

def smoothOneOriginalParameter : SmoothOriginalSpectatorOpenRing R e :=
  algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
    (smoothFourEquationS R)

def smoothOneOriginalPolynomialEquiv :
    SmoothOriginalSpectatorOpenRing R e ≃ₐ[R]
      Polynomial (SmoothSpectatorCoefficients R 3) :=
  (smoothOriginalSpectatorAlgEquiv R e).trans
    ((smoothOneUnitPolynomialEquiv (SmoothSpectatorCoefficients R 3)
      (smoothSpectatorUnit R 3)).restrictScalars R)

theorem smoothOneOriginalPolynomialEquiv_parameter :
    smoothOneOriginalPolynomialEquiv R e (smoothOneOriginalParameter R e) =
      Polynomial.X := by
  change smoothOneUnitPolynomialEquiv (SmoothSpectatorCoefficients R 3)
    (smoothSpectatorUnit R 3)
    (smoothOriginalSpectatorAlgEquiv R e (smoothOneOriginalParameter R e)) = _
  rw [smoothOneOriginalParameter, smoothOriginalSpectatorAlgEquiv_s]
  exact smoothOneUnitPolynomialEquiv_s _ _

theorem smoothOneOriginalPolynomialEquiv_active (i : Fin 1) :
    smoothOneOriginalPolynomialEquiv R e
      (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)
        (smoothFourEquationX R (e.symm (Sum.inl i)))) =
      Polynomial.C (↑(smoothSpectatorUnit R 3)⁻¹ : SmoothSpectatorCoefficients R 3) *
        Polynomial.X ^ 2 := by
  change smoothOneUnitPolynomialEquiv _ _
    (smoothOriginalSpectatorAlgEquiv R e _) = _
  rw [smoothOriginalSpectatorAlgEquiv_active]
  exact smoothOneUnitPolynomialEquiv_x _ _ i

theorem smoothOneOriginalPolynomialEquiv_comp_parameter :
    (smoothOneOriginalPolynomialEquiv R e).toAlgHom.comp
      (smoothOriginalLocalizedParameterHom R e) =
      Polynomial.aeval (R := R)
        (Polynomial.X : Polynomial (SmoothSpectatorCoefficients R 3)) := by
  apply Polynomial.algHom_ext
  simpa only [AlgHom.comp_apply, smoothOriginalLocalizedParameterHom,
    Polynomial.aeval_X] using! smoothOneOriginalPolynomialEquiv_parameter R e

def smoothOneOriginalCentralFiberEquiv :
    (SmoothOriginalSpectatorOpenRing R e ⧸ Ideal.span {smoothOneOriginalParameter R e})
      ≃ₐ[R] SmoothSpectatorCoefficients R 3 :=
  (Ideal.quotientEquivAlg _ (Ideal.span (Set.singleton (Polynomial.X - Polynomial.C
      (0 : SmoothSpectatorCoefficients R 3))))
    (smoothOneOriginalPolynomialEquiv R e) (by
      rw [Ideal.map_span]
      apply congrArg Ideal.span
      have h : Polynomial.X - Polynomial.C (0 : SmoothSpectatorCoefficients R 3) =
          smoothOneOriginalPolynomialEquiv R e (smoothOneOriginalParameter R e) := by
        rw [map_zero, sub_zero]
        exact (smoothOneOriginalPolynomialEquiv_parameter R e).symm
      exact (congrArg Set.singleton h).trans Set.image_singleton.symm)).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv
      (0 : SmoothSpectatorCoefficients R 3)).restrictScalars R)

theorem smoothSpectatorCoefficients_smooth (q : ℕ) :
    Algebra.Smooth R (SmoothSpectatorCoefficients R q) := by
  letI : Algebra.Smooth R (MvPolynomial (Fin q) R) :=
    regularConeCoordinateAlgebra_smooth R q
  letI : Algebra.Smooth (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q) :=
    Algebra.Smooth.of_isLocalization_Away (smoothSpectatorProduct R q)
  exact Algebra.Smooth.comp R (MvPolynomial (Fin q) R) (SmoothSpectatorCoefficients R q)

theorem smoothOneOriginal_smooth :
    Algebra.Smooth R (SmoothOriginalSpectatorOpenRing R e) := by
  letI := smoothSpectatorCoefficients_smooth R 3
  letI : Algebra.Smooth (SmoothSpectatorCoefficients R 3)
      (Polynomial (SmoothSpectatorCoefficients R 3)) := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth R (Polynomial (SmoothSpectatorCoefficients R 3)) :=
    Algebra.Smooth.comp R (SmoothSpectatorCoefficients R 3) _
  exact Algebra.Smooth.of_equiv (A := Polynomial (SmoothSpectatorCoefficients R 3))
    (smoothOneOriginalPolynomialEquiv R e).symm

theorem smoothOneOriginalCentralFiber_smooth :
    Algebra.Smooth R
      (SmoothOriginalSpectatorOpenRing R e ⧸ Ideal.span {smoothOneOriginalParameter R e}) := by
  letI := smoothSpectatorCoefficients_smooth R 3
  exact Algebra.Smooth.of_equiv (smoothOneOriginalCentralFiberEquiv R e).symm

theorem smoothOneOriginalParameter_regular : IsRegular (smoothOneOriginalParameter R e) := by
  apply isRegular_of_injective_ringHom
    (C := Polynomial (SmoothSpectatorCoefficients R 3))
    (smoothOneOriginalPolynomialEquiv R e).toRingHom
    (smoothOneOriginalPolynomialEquiv R e).injective
  change IsRegular (smoothOneOriginalPolynomialEquiv R e (smoothOneOriginalParameter R e))
  rw [smoothOneOriginalPolynomialEquiv_parameter]
  exact Polynomial.isRegular_X

def smoothOneOriginalParameterSpecMap :
    Spec (CommRingCat.of (SmoothOriginalSpectatorOpenRing R e)) ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (smoothOriginalLocalizedParameterHom R e).toRingHom)

theorem smoothOneOriginal_structure_smooth :
    Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap R (SmoothOriginalSpectatorOpenRing R e)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (smoothOneOriginal_smooth R e)

theorem smoothOneOriginalCentralFiber_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {smoothOneOriginalParameter R e}))))
      (Spec.map (CommRingCat.ofHom
        (principalZeroFiberHom (R := R) (smoothOneOriginalParameter R e))))
      (smoothOneOriginalParameterSpecMap R e) (polynomialZeroLocusι R) := by
  exact principalZeroFiber_isPullback (R := R) (smoothOneOriginalParameter R e)

def smoothOneOriginalCentralFiberSpecIso :
    pullback (smoothOneOriginalParameterSpecMap R e) (polynomialZeroLocusι R) ≅
      Spec (CommRingCat.of (SmoothSpectatorCoefficients R 3)) :=
  (smoothOneOriginalCentralFiber_isPullback R e).isoPullback.symm ≪≫
    specIsoOfRingEquiv (smoothOneOriginalCentralFiberEquiv R e).toRingEquiv

section Field
variable (K : Type) [Field K] (eK : Fin 4 ≃ Fin 1 ⊕ Fin 3)

theorem smoothSpectatorCoefficients_domain (q : ℕ) :
    IsDomain (SmoothSpectatorCoefficients K q) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (smoothSpectatorProduct K q))
  apply Submonoid.powers_le.mpr
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => MvPolynomial.X_ne_zero j)

theorem smoothOneOriginalCentralFiber_reduced :
    IsReduced (SmoothOriginalSpectatorOpenRing K eK ⧸
      Ideal.span {smoothOneOriginalParameter K eK}) := by
  letI := smoothSpectatorCoefficients_domain K 3
  exact isReduced_of_injective (smoothOneOriginalCentralFiberEquiv K eK)
    (smoothOneOriginalCentralFiberEquiv K eK).injective

theorem smoothOneOriginal_atPrime_dimension_drop
    (p : Ideal (SmoothOriginalSpectatorOpenRing K eK)) [p.IsPrime]
    (hs : smoothOneOriginalParameter K eK ∈ p) :
    ringKrullDim (Localization.AtPrime p ⧸
      (Ideal.span {smoothOneOriginalParameter K eK}).map
        (algebraMap (SmoothOriginalSpectatorOpenRing K eK) (Localization.AtPrime p))) + 1 =
        ringKrullDim (Localization.AtPrime p) := by
  letI := smoothOneOriginal_smooth K eK
  letI : IsNoetherianRing (SmoothOriginalSpectatorOpenRing K eK) :=
    Algebra.FiniteType.isNoetherianRing K _
  have hw : RingTheory.Sequence.IsWeaklyRegular (SmoothOriginalSpectatorOpenRing K eK)
      [smoothOneOriginalParameter K eK] := by
    rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact (smoothOneOriginalParameter_regular K eK).left
  have hr := hw.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p (by
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact hs)
  have hd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
  rw [← Ideal.map_ofList] at hd
  have hspan : Ideal.ofList [smoothOneOriginalParameter K eK] =
      Ideal.span {smoothOneOriginalParameter K eK} :=
    Ideal.ofList_singleton _
  rw [hspan] at hd
  simpa only [List.length_map, List.length_singleton, Nat.cast_one] using hd

theorem smoothOneOriginal_isStrictNormalCrossingsAt
    (p : Ideal (SmoothOriginalSpectatorOpenRing K eK)) [p.IsPrime] :
    IsStrictNormalCrossingsAt ({0} : Finset (Fin 1))
      (fun _ => smoothOneOriginalParameter K eK) p := by
  letI := smoothOneOriginal_smooth K eK
  refine isStrictNormalCrossingsAt_of_smooth (algebraMap K _)
    (RingHom.smooth_algebraMap.mpr inferInstance) {0} _ ?_ ?_ p
  · intro S hS q _ hq
    have hcases : S = ∅ ∨ S = {0} := Finset.subset_singleton_iff.mp hS
    rcases hcases with rfl | rfl
    · let A := SmoothOriginalSpectatorOpenRing K eK
      change (algebraMap K (A ⧸ (⊥ : Ideal A))).Smooth
      haveI : Algebra.Smooth K (A ⧸ (⊥ : Ideal A)) :=
        Algebra.Smooth.of_equiv (AlgEquiv.quotientBot K A).symm
      exact RingHom.smooth_algebraMap.mpr inferInstance
    · rw [Finset.sup_singleton]
      change (algebraMap K (SmoothOriginalSpectatorOpenRing K eK ⧸
        Ideal.span {smoothOneOriginalParameter K eK})).Smooth
      exact RingHom.smooth_algebraMap.mpr (smoothOneOriginalCentralFiber_smooth K eK)
  · intro S hS q _ hq
    have hcases : S = ∅ ∨ S = {0} := Finset.subset_singleton_iff.mp hS
    rcases hcases with rfl | rfl
    · rw [Finset.sup_empty, Ideal.map_bot, Finset.card_empty]
      change ringKrullDim (Localization.AtPrime q ⧸ (⊥ : Ideal _)) + 0 =
        ringKrullDim (Localization.AtPrime q)
      rw [add_zero]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Localization.AtPrime q))
    · rw [Finset.sup_singleton] at hq ⊢
      change Ideal.span {smoothOneOriginalParameter K eK} ≤ q at hq
      change ringKrullDim (Localization.AtPrime q ⧸
        (Ideal.span {smoothOneOriginalParameter K eK}).map
          (algebraMap (SmoothOriginalSpectatorOpenRing K eK) (Localization.AtPrime q))) + 1 = _
      exact smoothOneOriginal_atPrime_dimension_drop K eK q
        (hq (Ideal.mem_span_singleton_self _))

/-- Complete one-active-variable geometric consumer for the ACTUAL original
spectator open. This is one sector within T1-F, not the complete manuscript. -/
structure SmoothOneActiveGeometricGate where
  polynomialEquiv : SmoothOriginalSpectatorOpenRing K eK ≃ₐ[K]
    Polynomial (SmoothSpectatorCoefficients K 3)
  preservesParameter : polynomialEquiv (smoothOneOriginalParameter K eK) = Polynomial.X
  fullParameterMap : polynomialEquiv.toAlgHom.comp
    (smoothOriginalLocalizedParameterHom K eK) =
      Polynomial.aeval (R := K)
        (Polynomial.X : Polynomial (SmoothSpectatorCoefficients K 3))
  smoothTotal : Smooth (Spec.map (CommRingCat.ofHom
    (algebraMap K (SmoothOriginalSpectatorOpenRing K eK))))
  actualZeroFiber : IsPullback
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {smoothOneOriginalParameter K eK}))))
    (Spec.map (CommRingCat.ofHom
      (principalZeroFiberHom (R := K) (smoothOneOriginalParameter K eK))))
    (smoothOneOriginalParameterSpecMap K eK) (polynomialZeroLocusι K)
  fiberIso : pullback (smoothOneOriginalParameterSpecMap K eK) (polynomialZeroLocusι K) ≅
    Spec (CommRingCat.of (SmoothSpectatorCoefficients K 3))
  reducedFiber : IsReduced (SmoothOriginalSpectatorOpenRing K eK ⧸
    Ideal.span {smoothOneOriginalParameter K eK})
  smoothFiber : Algebra.Smooth K (SmoothOriginalSpectatorOpenRing K eK ⧸
    Ideal.span {smoothOneOriginalParameter K eK})
  intrinsicSNC : ∀ (p : Ideal (SmoothOriginalSpectatorOpenRing K eK)) [p.IsPrime],
    IsStrictNormalCrossingsAt ({0} : Finset (Fin 1))
      (fun _ => smoothOneOriginalParameter K eK) p
  exactCodimension : ∀ (p : Ideal (SmoothOriginalSpectatorOpenRing K eK)) [p.IsPrime],
    smoothOneOriginalParameter K eK ∈ p →
      ringKrullDim (Localization.AtPrime p ⧸
        (Ideal.span {smoothOneOriginalParameter K eK}).map (algebraMap (SmoothOriginalSpectatorOpenRing K eK) (Localization.AtPrime p))) + 1 =
          ringKrullDim (Localization.AtPrime p)

def smoothOneActiveGeometricGate : SmoothOneActiveGeometricGate K eK where
  polynomialEquiv := smoothOneOriginalPolynomialEquiv K eK
  preservesParameter := smoothOneOriginalPolynomialEquiv_parameter K eK
  fullParameterMap := smoothOneOriginalPolynomialEquiv_comp_parameter K eK
  smoothTotal := smoothOneOriginal_structure_smooth K eK
  actualZeroFiber := smoothOneOriginalCentralFiber_isPullback K eK
  fiberIso := smoothOneOriginalCentralFiberSpecIso K eK
  reducedFiber := smoothOneOriginalCentralFiber_reduced K eK
  smoothFiber := smoothOneOriginalCentralFiber_smooth K eK
  intrinsicSNC := smoothOneOriginal_isStrictNormalCrossingsAt K eK
  exactCodimension := smoothOneOriginal_atPrime_dimension_drop K eK

theorem smoothOneActiveGeometricGate_closed :
    Nonempty (SmoothOneActiveGeometricGate K eK) :=
  ⟨smoothOneActiveGeometricGate K eK⟩

end Field
end
end E11Paper1


module

public import E11Paper1.OriginalCrossedSectionAction

@[expose] public section

/-! The actual section action fixes the original smooth chart generators.
This closes the remaining projection of full cross-model equivariance. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedGeneratorEquivariance
open OriginalExceptionalFaceLattice OriginalSmoothFaceNormalization
  OriginalCrossedSectionAction OriginalCrossedParameterCompatibility
  OriginalExceptionalSmoothCoveredComparison OriginalCrossedActualInvolutions
abbrev Coeff (k : Fin 4) := OriginalExceptionalCommonRoot.Coefficients k

def deckUnits (k : Fin 4) := Units.map
  (quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k)).toRingHom.toMonoidHom

theorem deck_delta (k : Fin 4) : deckUnits k (delta k) = -delta k := by
  apply Units.ext
  change quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k) (delta k : D k) = -(delta k : D k)
  rw [OriginalCrossedParameterCoordinates.delta_root, map_mul, AlgEquiv.commutes, quadraticUnitDeckEquiv_root]
  ring

theorem deck_neg_one (k : Fin 4) : deckUnits k (-1) = (-1 : (D k)ˣ) := by
  apply Units.ext
  simp [deckUnits]

theorem deck_scale_base (k : Fin 4) : deckUnits k (-(delta k)⁻¹) = (-1) * (-(delta k)⁻¹) := by
  have hn : deckUnits k (-(delta k)⁻¹) = -(deckUnits k ((delta k)⁻¹)) := by
    exact Units.map_neg (quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k)).toRingHom ((delta k)⁻¹)
  rw [hn, map_inv, deck_delta, inv_neg, neg_neg, neg_one_mul, neg_neg]

theorem deck_scale (k : Fin 4) (m : Fin 4 → ℤ) : deckUnits k (scale k m) =
    (-1 : (D k)ˣ) ^ m 3 * scale k m := by
  change deckUnits k ((-1 : (D k)ˣ) ^ m 2 * (-(delta k)⁻¹) ^ m 3) = _
  rw [map_mul, map_zpow, map_zpow, deck_neg_one, deck_scale_base, mul_zpow]
  unfold scale
  ac_rfl

theorem deck_scale_inverse_sign (k : Fin 4) (m : Fin 4 → ℤ) :
    quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k) ((scale k m)⁻¹ : (D k)ˣ) *
      (((-1 : (D k)ˣ) ^ m 3 : (D k)ˣ) : D k) = ((scale k m)⁻¹ : (D k)ˣ) := by
  have h : deckUnits k ((scale k m)⁻¹) * (-1 : (D k)ˣ)^m 3 = (scale k m)⁻¹ := by
    rw [map_inv, deck_scale]
    group
  exact congrArg (fun u : (D k)ˣ => (u : D k)) h

local instance polynomialSelfAction (k : Fin 4) :
    DistribMulAction (MvPolynomial (Fin 4) (D k)) (MvPolynomial (Fin 4) (D k)) :=
  (Semiring.toModule : Module (MvPolynomial (Fin 4) (D k)) (MvPolynomial (Fin 4) (D k))).toDistribMulAction

def originalHom (k f : Fin 4) : OriginalSectorCharts.Ring
    (OriginalSmoothActualFacePresentation.originalIndex k) (OriginalSmoothActualFacePresentation.selectedChart f) →+* A k f :=
  (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f).toRingHom.comp
    (OriginalSmoothActualFacePresentation.fromOriginal k f)

theorem inverse_twist_single (k f : Fin 4) (m : sparseDual f) :
    (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm (Ideal.Quotient.mk _ (AddMonoidAlgebra.single m (1 : D k))) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single m (((scale k m.val)⁻¹ : (D k)ˣ) : D k)) := by
  apply (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).injective
  rw [AlgEquiv.apply_symm_apply, OriginalSmoothIntrinsicUnitQuotient.quotientIso_mk, twist_single, Units.inv_mul]

theorem original_generator (k f l : Fin 4) : originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X l.succ)) =
    Ideal.Quotient.mk _ (AddMonoidAlgebra.single (OriginalSmoothIntrinsicFaceCoordinates.generator f l)
      (((scale k (OriginalSmoothIntrinsicFaceCoordinates.generator f l).val)⁻¹ : (D k)ˣ) : D k)) := by
  change (OriginalSmoothIntrinsicUnitQuotient.quotientIso k f).symm
    (OriginalSmoothActualIntrinsicFace.fromSmallIso k f (OriginalSmoothFourVariable.actualIso k f
      (RelativePolynomialBaseChange.fromSource _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.X l.succ))))) = _
  rw [RelativePolynomialBaseChange.fromSource_mk, MvPolynomial.map_X, OriginalSmoothFourVariable.actualIso_mk]
  simp only [PinnedVariableElimination.eliminate, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [OriginalSmoothActualIntrinsicFace.fromSmallIso_mk,
    OriginalSmoothIntrinsicFaceCoordinates.polynomialHom, MvPolynomial.aeval_X]
  exact inverse_twist_single k f (OriginalSmoothIntrinsicFaceCoordinates.generator f l)

theorem original_zero (k f : Fin 4) : originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
    coefficient k f (OriginalSmoothActualCoefficientBase.polynomialHom k (MvPolynomial.X 0)) := by
  have h := OriginalSmoothActualFacePresentation.coordinate_value k f 0
  change OriginalSmoothActualFacePresentation.fromOriginal k f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _ at h
  change OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f
    (OriginalSmoothActualFacePresentation.fromOriginal k f (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = _
  rw [h, smoothIntrinsic_coefficient]

theorem original_scalar (k f : Fin 4) (c : ℂ) : originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
    coefficient k f (algebraMap ℂ (D k) c) := by
  change OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f
    (RelativePolynomialBaseChange.fromSource _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C c))) = _
  rw [RelativePolynomialBaseChange.fromSource_mk, MvPolynomial.map_C]
  exact smoothIntrinsic_coefficient k f (algebraMap ℂ (D k) c)

theorem normalized_single (k f : Fin 4) (m : sparseDual f) (a : D k) :
    Ideal.Quotient.mk (OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) (AddMonoidAlgebra.single m a) =
      coefficient k f a * fromRaw k f (AddMonoidAlgebra.single m 1) := by
  rw [OriginalCrossedParameterCoordinates.fromRaw_single]
  change _ = Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 a) * Ideal.Quotient.mk _ (AddMonoidAlgebra.single m 1)
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem action_original_generator (k f l : Fin 4) : actionHom k f (originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X l.succ))) =
    originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X l.succ)) := by
  rw [original_generator, normalized_single, map_mul, action_coefficient_apply, action_monomial,
    ← mul_assoc, ← map_mul, deck_scale_inverse_sign]

theorem action_original_zero (k f : Fin 4) : actionHom k f (originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
    originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) := by
  rw [original_zero, action_coefficient_apply]
  have h := RingHom.congr_fun (polynomialHom_fixed k) (MvPolynomial.X 0)
  exact congrArg (coefficient k f) h

theorem action_original_scalar (k f : Fin 4) (c : ℂ) : actionHom k f (originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.C c))) =
    originalHom k f (Ideal.Quotient.mk _ (MvPolynomial.C c)) := by
  rw [original_scalar, action_coefficient_apply]
  rw [IsScalarTower.algebraMap_apply ℂ (Coeff k) (D k), AlgEquiv.commutes]

/-- The actual exceptional action fixes EVERY original smooth-chart section. -/
theorem action_original (k f : Fin 4) : (actionHom k f).comp (originalHom k f) = originalHom k f := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    exact action_original_scalar k f c
  · intro j
    refine Fin.cases (action_original_zero k f) (fun l => action_original_generator k f l) j

@[reassoc] theorem originalHom_spec (k f : Fin 4) : Spec.map (CommRingCat.ofHom (originalHom k f)) =
    (OriginalSmoothActualIntrinsicFace.actualCoveredChartIso k f).hom ≫ pullback.fst _ _ := by
  rw [OriginalSmoothActualIntrinsicFace.actualCoveredChartIso, Iso.trans_hom, Category.assoc,
    OriginalSmoothActualFacePresentation.actualIso_original]
  change Spec.map (CommRingCat.ofHom (originalHom k f)) =
    Spec.map (CommRingCat.ofHom (OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.fromOriginal k f))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- The previously missing projection, for the SAME actual cross comparison. -/
theorem original_projection (k f : Fin 4) :
    (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (actualCoveredComparison k f).hom ≫ pullback.fst _ _ =
      (actualCoveredComparison k f).hom ≫ pullback.fst _ _ := by
  have h : actionMap k f ≫ Spec.map (CommRingCat.ofHom (originalHom k f)) = Spec.map (CommRingCat.ofHom (originalHom k f)) := by
    rw [← actionHom_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, action_original]
  rw [originalHom_spec] at h
  apply (cancel_epi (intrinsicComparison k f).inv).mp
  simpa only [actualCoveredComparison, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc, actionMap] using h

/-- Full equivariance for BOTH actual source actions, now unconditional. -/
theorem actual_equivariance (k f : Fin 4) :
    (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (actualCoveredComparison k f).hom =
      (actualCoveredComparison k f).hom ≫ smoothDeck k f :=
  (cross_equivariance_iff_original k f).mpr (original_projection k f)

end OriginalCrossedGeneratorEquivariance
end
end E11Paper1

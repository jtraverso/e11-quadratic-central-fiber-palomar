module

public import E11Paper1.OriginalCrossedSmoothPairSpecialization
public import E11Paper1.RetainedReesSparseCharts

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000

namespace OriginalCrossedSmoothGraphBranches
open OriginalCrossedSmoothAmbientBranches OriginalSmoothFaceNormalization
open OriginalCrossedSmoothPairSpecialization OriginalCrossedGeneratorEquivariance
open OriginalCrossedFinalOpenInterfaces OriginalCrossedFaceIntersections
open OriginalCrossedIntersectionUnitNormalization (normalizedRestriction)

abbrev i (k : Fin 4) := originalExceptionalNeighbor k

def chartRingIso (k f : Fin 4) : OriginalSectorGlued.ChartRing (i k) (selected f) ≃+*
    OriginalSectorCharts.Ring (i k) (OriginalSmoothActualFacePresentation.selectedChart f) :=
  (OriginalSectorGraph.ringIso (i k) (selected f)).toRingEquiv.trans
    (OriginalSectorGraph.hypCongr (congrArg (OriginalSectorCharts.relation (i k)) (selected_index f))).toRingEquiv

def graphHom (k f : Fin 4) := (originalHom k f).comp ((chartRingIso k f).toRingHom.comp
  (Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation (i k) (selected f)})))

theorem coefficient_dual (f : Fin 4) (l : Fin 5) :
    UniversalSectorFan.coefficientEquiv (selected f) (RetainedReesSparse.dualMonomial (selected f) l) = X l :=
  RetainedReesSparse.coefficient_sparse_dual ⟨(selected f).val, selected_small f⟩ l

theorem graphHom_polynomial (k f : Fin 4) (q : UniversalSectorFan.A (selected f)) :
    graphHom k f q = originalHom k f (Ideal.Quotient.mk _
      (PolynomialGraphSwap.subst (opIncSparse (i k) (OriginalSmoothActualFacePresentation.coordinates f))
        (UniversalSectorFan.coefficientEquiv (selected f) q))) := by
  change originalHom k f (OriginalSectorGraph.hypCongr
    (congrArg (OriginalSectorCharts.relation (i k)) (selected_index f))
    (OriginalSectorGraph.ringIso (i k) (selected f) (Ideal.Quotient.mk _ q))) = _
  rw [OriginalSectorGraph.ringIso_mk, if_pos (selected_small f), OriginalSectorGraph.hypCongr_mk]
  have h : OriginalSectorGraph.P (i k) (selected f) =
      opIncSparse (i k) (OriginalSmoothActualFacePresentation.coordinates f) :=
    congrArg (fun c => opIncSparse (i k) (OriginalSectorCharts.coordinates c)) (selected_index f)
  rw [h]

theorem graphHom_B (k f : Fin 4) :
    graphHom k f (RetainedReesSparse.dualMonomial (selected f) 0) =
      OriginalSmoothNormalizedCoefficientPullback.coefficient k f (bUnit k : D k) := by
  rw [graphHom_polynomial, coefficient_dual, PolynomialGraphSwap.subst_zero]
  have h := (OriginalSectorCharts.sparse_map (i k) (OriginalSmoothActualFacePresentation.selectedChart f)).symm
  rw [h]
  change OriginalSmoothActualIntrinsicFace.actualIntrinsicIso k f
    (OriginalSmoothActualFacePresentation.fromOriginal k f _) = _
  rw [OriginalSmoothActualFacePresentation.sparse_value,
    OriginalExceptionalSmoothCoveredComparison.smoothIntrinsic_coefficient]

theorem restrict_coefficient (k f g : Fin 4) (a : D k) :
    normalizedRestriction k f g (OriginalSmoothNormalizedCoefficientPullback.coefficient k f a) =
      coefficient k f g a := RingHom.congr_fun (restriction_coefficient_ring k f g) a

theorem branch_ring (k f g : Fin 4) :
    (normalizedRestriction k f g).comp (graphHom k f) =
    (Ideal.Quotient.mk (OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g)).comp (branch k f g) := by
  let e := UniversalSectorFan.coefficientEquiv (selected f)
  apply RingHom.ext
  intro q
  obtain ⟨p,rfl⟩ := e.symm.surjective q
  have hh : RingHom.comp ((normalizedRestriction k f g).comp (graphHom k f)) e.symm.toRingHom =
      RingHom.comp ((Ideal.Quotient.mk (OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g)).comp
        (branch k f g)) e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      have hz : e.symm (C z) = AddMonoidAlgebra.single 0 z := by
        change e.symm (algebraMap ℂ _ z) = algebraMap ℂ _ z
        exact e.symm.commutes z
      change normalizedRestriction k f g (graphHom k f (e.symm (C z))) =
        Ideal.Quotient.mk _ (branch k f g (e.symm (C z)))
      rw [graphHom_polynomial, AlgEquiv.apply_symm_apply]
      rw [show PolynomialGraphSwap.subst (opIncSparse (i k) (OriginalSmoothActualFacePresentation.coordinates f))
          (C z) = C z from (PolynomialGraphSwap.subst _).commutes z, original_scalar]
      rw [restrict_coefficient]
      rw [hz, branch_single, map_zero]
      simp only [show (Multiplicative.ofAdd ((0 : UniversalSectorFan.Cone (selected f)).val)) = 1 from rfl,
        map_one, Units.val_one, mul_one]
      rfl
    · intro l
      have hl : e.symm (X l) = RetainedReesSparse.dualMonomial (selected f) l :=
        e.symm_apply_eq.mpr (coefficient_dual f l).symm
      change normalizedRestriction k f g (graphHom k f (e.symm (X l))) =
        Ideal.Quotient.mk _ (branch k f g (e.symm (X l)))
      rw [hl]
      refine Fin.cases ?_ (fun j => ?_) l
      · rw [graphHom_B, restrict_coefficient]
        unfold RetainedReesSparse.dualMonomial
        rw [branch_single, map_one, one_mul, unitCharacter_apply]
        have hb := dual_B f
        have hDegree := hb.2
        have hz : pairExponent f g ⟨UniversalSectorFan.dual (selected f) 0, by
            intro r hr
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
            rw [UniversalSectorFan.dual_pairing]
            split_ifs <;> norm_num⟩ = 0 := Subtype.ext hb.1
        rw [hz]
        change _ = Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0
          (↑((bUnit k)^lambda (UniversalSectorFan.dual (selected f) 0) *
            (scale k (exponent (UniversalSectorFan.dual (selected f) 0)))⁻¹) : D k))
        rw [hb.1, hDegree]
        have hs : scale k 0 = 1 := by simp [scale]
        rw [hs, inv_one, mul_one, zpow_one]
        rfl
      · rw [graphHom_polynomial, coefficient_dual, PolynomialGraphSwap.subst_ne _ _ (Fin.succ_ne_zero j),
          original_generator]
        rw [normalizedRestriction, Ideal.Quotient.lift_mk]
        unfold RetainedReesSparse.dualMonomial
        rw [branch_single, map_one, one_mul, unitCharacter_apply]
        change Ideal.Quotient.mk _ (AddMonoidAlgebra.mapDomain (sparseRestriction f g)
          (AddMonoidAlgebra.single _ _)) = _
        rw [AddMonoidAlgebra.mapDomain_single]
        have hm : pairExponent f g ⟨UniversalSectorFan.dual (selected f) j.succ, by
            intro r hr
            obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
            rw [UniversalSectorFan.dual_pairing]
            split_ifs <;> norm_num⟩ = sparseRestriction f g
              (OriginalSmoothIntrinsicFaceCoordinates.generator f j) := Subtype.ext (dual_character f j)
        rw [hm]
        have hu : (bUnit k) ^ (UniversalSectorFan.dual (selected f) j.succ 0 +
            UniversalSectorFan.dual (selected f) j.succ 4) *
            (scale k (exponent (UniversalSectorFan.dual (selected f) j.succ)))⁻¹ =
          (scale k (OriginalSmoothIntrinsicFaceCoordinates.generator f j).val)⁻¹ := by
          change (bUnit k) ^ lambda _ * (scale k (exponent _))⁻¹ = _
          rw [dual_lambda, dual_character, zpow_zero, one_mul]
        rw [hu]
  exact RingHom.congr_fun hh p

end OriginalCrossedSmoothGraphBranches
end
end E11Paper1

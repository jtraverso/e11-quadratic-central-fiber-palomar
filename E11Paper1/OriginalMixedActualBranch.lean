module

public import E11Paper1.OriginalCrossedFinalBranchAgreement
public import E11Paper1.OriginalMixedFaceCharacters

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 30000

namespace OriginalMixedActualBranch
open OriginalCrossedSmoothAmbientBranches OriginalCrossedSmoothGraphBranches
open OriginalSmoothFaceNormalization (D bUnit scale)
open OriginalCrossedGeneratorEquivariance (originalHom original_generator original_scalar normalized_single)
open OriginalSmoothNormalizedCoefficientPullback (fromRaw coefficient Ring)
open OriginalExceptionalFaceLattice (faceEquiv faceRingIso faceSchemeIso)
open OriginalExceptionalActualFace (NormalizedCoveredFace)
open OriginalExceptionalSmoothCoveredComparison (intrinsicComparison intrinsicComparison_raw intrinsicComparison_coefficient)

def branchHom (k f : Fin 4) : UniversalSectorFan.A (selected f) →+* Ring k f :=
  (Ideal.Quotient.mk _).comp ((AddMonoidAlgebra.mapDomainRingHom (D k) (localExponent f)).comp
    ((monoidCharacterTwist (restrictedCharacter k f)).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k)))))

theorem branch_single (k f : Fin 4) (m : UniversalSectorFan.Cone (selected f)) (c : ℂ) :
    branchHom k f (AddMonoidAlgebra.single m c) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single (localExponent f m)
        (algebraMap ℂ (D k) c * ↑(unitCharacter k (Multiplicative.ofAdd m.val)))) := by
  simp only [branchHom, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single]
  change Ideal.Quotient.mk _ (AddMonoidAlgebra.mapDomain (localExponent f)
    (monoidCharacterTwist (restrictedCharacter k f)
      (AddMonoidAlgebra.single m (algebraMap ℂ (D k) c)))) = _
  rw [monoidCharacterTwist_single, AddMonoidAlgebra.mapDomain_single]
  rfl

/-- The normalized formula describes the whole actual chart map. -/
theorem graphHom_eq (k f : Fin 4) : graphHom k f = branchHom k f := by
  let e := UniversalSectorFan.coefficientEquiv (selected f)
  have he : (graphHom k f).comp e.symm.toRingHom = (branchHom k f).comp e.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : e.symm (C c) = AddMonoidAlgebra.single 0 c := by
        change e.symm (algebraMap ℂ _ c) = algebraMap ℂ _ c
        exact e.symm.commutes c
      change graphHom k f (e.symm (C c)) = branchHom k f (e.symm (C c))
      rw [graphHom_polynomial, AlgEquiv.apply_symm_apply]
      rw [show PolynomialGraphSwap.subst (opIncSparse (i k) (OriginalSmoothActualFacePresentation.coordinates f))
        (C c) = C c from (PolynomialGraphSwap.subst _).commutes c, original_scalar, hc, branch_single, map_zero]
      simp only [show (Multiplicative.ofAdd ((0 : UniversalSectorFan.Cone (selected f)).val)) = 1 from rfl,
        map_one, Units.val_one, mul_one]
      rfl
    · intro l
      have hl : e.symm (X l) = RetainedReesSparse.dualMonomial (selected f) l :=
        e.symm_apply_eq.mpr (coefficient_dual f l).symm
      change graphHom k f (e.symm (X l)) = branchHom k f (e.symm (X l))
      rw [hl]
      refine Fin.cases ?_ (fun j => ?_) l
      · rw [graphHom_B]
        unfold RetainedReesSparse.dualMonomial
        rw [branch_single, map_one, one_mul, unitCharacter_apply]
        have hz : localExponent f ⟨UniversalSectorFan.dual (selected f) 0, by
            intro r hr
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
            rw [UniversalSectorFan.dual_pairing]
            split_ifs <;> norm_num⟩ = 0 := Subtype.ext (dual_B f).1
        rw [hz]
        have hu : scale k 0 = 1 := by simp [scale]
        change coefficient k f ↑(bUnit k) = Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0
          (↑((bUnit k)^lambda (UniversalSectorFan.dual (selected f) 0) *
            (scale k (exponent (UniversalSectorFan.dual (selected f) 0)))⁻¹) : D k))
        rw [(dual_B f).1, (dual_B f).2, hu, inv_one, mul_one, zpow_one]
        rfl
      · rw [graphHom_polynomial, coefficient_dual, PolynomialGraphSwap.subst_ne _ _ (Fin.succ_ne_zero j),
          original_generator]
        unfold RetainedReesSparse.dualMonomial
        rw [branch_single, map_one, one_mul, unitCharacter_apply]
        have hm : localExponent f ⟨UniversalSectorFan.dual (selected f) j.succ, by
            intro r hr
            obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
            rw [UniversalSectorFan.dual_pairing]
            split_ifs <;> norm_num⟩ = OriginalSmoothIntrinsicFaceCoordinates.generator f j :=
          Subtype.ext (dual_character f j)
        rw [hm]
        have hu : (bUnit k) ^ (UniversalSectorFan.dual (selected f) j.succ 0 +
            UniversalSectorFan.dual (selected f) j.succ 4) *
            (scale k (exponent (UniversalSectorFan.dual (selected f) j.succ)))⁻¹ =
          (scale k (OriginalSmoothIntrinsicFaceCoordinates.generator f j).val)⁻¹ := by
          change (bUnit k) ^ lambda _ * (scale k (exponent _))⁻¹ = _
          rw [dual_lambda, dual_character, zpow_zero, one_mul]
        rw [hu]
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := e.symm.surjective x
  exact RingHom.congr_fun he p

def eval {X : Scheme} {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) :
    R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom

theorem eval_spec {X : Scheme} {R S : Type} [CommRing R] [CommRing S]
    (f : X ⟶ Spec (CommRingCat.of S)) (g : R →+* S) :
    eval (f ≫ Spec.map (CommRingCat.ofHom g)) = (eval f).comp g := by
  unfold eval
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

def chartMap (k f : Fin 4) :
    NormalizedCoveredFace k f ⟶ Spec (CommRingCat.of (UniversalSectorFan.A (selected f))) :=
  (intrinsicComparison k f).hom ≫ Spec.map (CommRingCat.ofHom (graphHom k f))

theorem chartMap_ambient (k f : Fin 4) :
    chartMap k f ≫ UniversalSectorFan.chart (selected f) =
      OriginalCrossedActualIntersectionDescent.coveredSmoothMap k f ≫ OriginalSectorGlued.projection (i k) := by
  simp only [chartMap, OriginalCrossedActualIntersectionDescent.coveredSmoothMap,
    OriginalExceptionalSmoothCoveredComparison.actualCoveredComparison, Iso.trans_hom, Category.assoc,
    OriginalCrossedFinalBranchAgreement.smooth_chart_ambient]

theorem eval_chart_single {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f)
    (m : UniversalSectorFan.Cone (selected f)) (c : ℂ) :
    eval (u ≫ chartMap k f) (AddMonoidAlgebra.single m c) =
      eval (u ≫ OriginalExceptionalActualCommonBase.commonCoverProjection k f)
        (algebraMap ℂ (D k) c * ↑(unitCharacter k (Multiplicative.ofAdd m.val))) *
      eval (u ≫ OriginalExceptionalCoefficientPullback.rawProjection k f ≫ (faceSchemeIso k f).inv)
        (AddMonoidAlgebra.single (localExponent f m) 1) := by
  rw [chartMap, ← Category.assoc u, eval_spec]
  simp only [RingHom.comp_apply]
  rw [graphHom_eq, branch_single, normalized_single, map_mul]
  rw [← RingHom.comp_apply, ← eval_spec, Category.assoc, intrinsicComparison_coefficient]
  rw [← RingHom.comp_apply, ← eval_spec, Category.assoc, intrinsicComparison_raw]

end OriginalMixedActualBranch
end
end E11Paper1

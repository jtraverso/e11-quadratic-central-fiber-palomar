module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourQRQuadratic

@[expose] public section

/-! The five actual Q generators and their images on the whole R w-open. -/
namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesQR
open OriginalSectorGraphEmbeddings
open RetainedReesR (χ χ_zero χ_mul)
attribute [local irreducible] RetainedReesR.χ

def qValues : Fin 5 → QuadQ := ![AdjoinRoot.of _ (chartX 0), AdjoinRoot.of _ (chartX 1),
  AdjoinRoot.of _ (chartX 2), AdjoinRoot.root _, AdjoinRoot.of _ (chartX 5)]

theorem graph_dual_X (k : Fin 5) : OriginalSectorGraph.ringIso 3 12
    (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial 12 k)) = Ideal.Quotient.mk _ (X k) := by
  rw [OriginalSectorGraph.ringIso_mk, if_neg (show ¬ (12 : Fin 15).val < 8 by decide),
    RetainedReesSparse.coefficient_dual]
  rw [show UniversalSectorFan.coordinateSign 12 k = 1 from by simp [UniversalSectorFan.coordinateSign],
    C_1, one_mul]

theorem qIso_dual (k : Fin 5) : RetainedReesQ.actualChartIso
    (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial 12 k)) = qValues k := by
  apply (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).injective
  change (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2))
    ((bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)).symm
      (RetainedReesQ.rawIso.symm (OriginalSectorGraph.ringIso 3 12 (Ideal.Quotient.mk _ _)))) = _
  refine (AlgEquiv.apply_symm_apply
    (bZeroQuadSubstEquiv (bZeroChart1ChartRels .thirdX2)) _).trans ?_
  refine (congrArg (fun a => RetainedReesQ.rawIso.symm a) (graph_dual_X k)).trans ?_
  change RetainedReesQ.backward (Ideal.Quotient.mk _ (X k)) = _
  rw [RetainedReesQ.backward_mk, aeval_X]
  fin_cases k <;>
    simp [qValues, RetainedReesQ.backwardVals, RetainedReesQ.rawX, bZeroQuadSubstEquiv_of,
      bZeroQuadSubstEquiv_root, BZeroSaturationTask.substVar, Function.update]
  all_goals rfl

theorem graph_hom_ext {T : Type} [CommRing T]
    (f g : OriginalSectorGlued.ChartRing 3 12 →+* T)
    (hC : ∀ a : ℂ, f (algebraMap ℂ _ a) = g (algebraMap ℂ _ a))
    (hX : ∀ k : Fin 5, f (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial 12 k)) =
      g (Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial 12 k))) : f = g := by
  let e := OriginalSectorGraph.ringIso 3 12
  have hc : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (e.symm (algebraMap ℂ _ a)) = g (e.symm (algebraMap ℂ _ a))
      rw [e.symm.commutes]
      exact hC a
    · intro k
      change f (e.symm (Ideal.Quotient.mk _ (X k))) = g (e.symm (Ideal.Quotient.mk _ (X k)))
      have hx : e.symm (Ideal.Quotient.mk _ (X k)) =
          Ideal.Quotient.mk _ (RetainedReesSparse.dualMonomial 12 k) := by
        rw [← graph_dual_X, AlgEquiv.symm_apply_apply]
      rw [hx]
      exact hX k
  apply RingHom.ext
  intro x
  have h := RingHom.congr_fun hc (e x)
  change f (e.symm (e x)) = g (e.symm (e x)) at h
  simpa only [AlgEquiv.symm_apply_apply] using h

abbrev rLoc (k : Fin 5) : BZeroResolvedWOpenRing := algebraMap _ _ (resX k : BZeroResChartRing .w)
abbrev wInv : BZeroResolvedWOpenRing := IsLocalization.Away.invSelf (resX 2 : BZeroResChartRing .w)

def rawRValues : Fin 6 → BZeroResolvedWOpenRing :=
  ![rLoc 0, rLoc 1, rLoc 2, -(rLoc 2 * rLoc 3 ^ 2), (rLoc 2 * rLoc 3) ^ 2, rLoc 4]

def psiResolved : BZeroROverlapQ →ₐ[ℂ] BZeroResolvedWOpenRing :=
  bZeroQuadWOpenResolutionEquiv.toAlgHom.comp psiR

theorem psiResolved_base (x : BZeroThirdChartRing .slope) : psiResolved (algebraMap _ _ x) =
    algebraMap _ BZeroResolvedWOpenRing (bZeroResFromQuad .w (AdjoinRoot.of _ x)) := by
  change bZeroQuadWOpenResolutionEquiv (psiR (algebraMap _ _ x)) = _
  rw [psiR_base, ofR_apply, bZeroQuadWOpenResolutionEquiv_map]

theorem psiResolved_X (k : Fin 6) : psiResolved (locX bZeroRw k) = rawRValues k := by
  rw [psiResolved_base]
  refine (congrArg (algebraMap (BZeroResChartRing .w) BZeroResolvedWOpenRing)
    (bZeroResFromQuad_of .w k)).trans ?_
  fin_cases k <;>
    simp [BZeroSaturationTask.substVar, Function.update, bZeroResSubst, rawRValues, rLoc]

theorem psiResolved_inv : psiResolved (locInv bZeroRw) = wInv := by
  apply (IsLocalization.Away.algebraMap_isUnit (resX 2 : BZeroResChartRing .w)).mul_right_injective
  have h := congrArg psiResolved (IsLocalization.Away.mul_invSelf bZeroRw)
  rw [map_mul, map_one] at h
  change psiResolved (locX bZeroRw 2) * psiResolved (locInv bZeroRw) = 1 at h
  rw [psiResolved_X] at h
  change rLoc 2 * psiResolved (locInv bZeroRw) = 1 at h
  calc
    _ = 1 := h
    _ = _ := (IsLocalization.Away.mul_invSelf (resX 2 : BZeroResChartRing .w)).symm

theorem toQ_of (x : BZeroThirdChartRing .x2) :
    toQ (AdjoinRoot.of _ x) = psiResolved (bZeroQtoRw x) :=
  congrArg bZeroQuadWOpenResolutionEquiv (theta_of x)

theorem toQ_root : toQ (AdjoinRoot.root _) = rLoc 2 * rLoc 3 := by
  change bZeroQuadWOpenResolutionEquiv (theta (AdjoinRoot.root _)) = _
  rw [theta_root, bZeroQuadWOpenResolutionEquiv_root, map_mul]

def qResolvedValues : Fin 5 → BZeroResolvedWOpenRing := ![rLoc 0, rLoc 1, rLoc 4 * rLoc 2, rLoc 2 * rLoc 3, wInv]

theorem toQ_qValues (k : Fin 5) : toQ (qValues k) = qResolvedValues k := by
  fin_cases k
  · exact (toQ_of (chartX 0)).trans
      ((congrArg psiResolved (bZeroQtoRw_X 0)).trans (psiResolved_X 0))
  · exact (toQ_of (chartX 1)).trans
      ((congrArg psiResolved (bZeroQtoRw_X 1)).trans (psiResolved_X 1))
  · exact (toQ_of (chartX 2)).trans
      ((congrArg psiResolved (bZeroQtoRw_X 2)).trans
        ((map_mul psiResolved _ _).trans
          (congrArg₂ (fun x y : BZeroResolvedWOpenRing => x * y) (psiResolved_X 5) (psiResolved_X 2))))
  · exact toQ_root
  · exact (toQ_of (chartX 5)).trans
      ((congrArg psiResolved (bZeroQtoRw_X 5)).trans psiResolved_inv)

def commonEmbedding : BZeroResolvedWOpenRing →+* Common :=
  kLoc (RetainedReesR.legacyEmbedding .w) (resX 2) (RetainedReesR.legacyEmbedding_X_unit .w 2)

theorem commonEmbedding_base (a : BZeroResChartRing .w) :
    commonEmbedding (algebraMap _ BZeroResolvedWOpenRing a) = RetainedReesR.legacyEmbedding .w a :=
  kLoc_algebraMap _ _ _ a

theorem commonEmbedding_injective : Function.Injective commonEmbedding :=
  kLoc_injective _ (RetainedReesR.legacyEmbedding_injective .w) _ _

theorem commonEmbedding_scalar (a : ℂ) : commonEmbedding (algebraMap ℂ BZeroResolvedWOpenRing a) =
    algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroResChartRing .w) BZeroResolvedWOpenRing,
    commonEmbedding_base, RetainedReesR.legacyEmbedding_scalar]

theorem commonEmbedding_X (k : Fin 5) : commonEmbedding (rLoc k) =
    (χ (UniversalSectorFan.dual 13 k) : Common) := by
  rw [commonEmbedding_base, RetainedReesR.legacyEmbedding_X]
  simp [RetainedReesR.index, UniversalSectorFan.coordinateSign]

theorem commonEmbedding_inv : commonEmbedding wInv = (χ (-UniversalSectorFan.dual 13 2) : Common) := by
  apply (χ (UniversalSectorFan.dual 13 2)).isUnit.mul_right_injective
  have h := congrArg commonEmbedding (IsLocalization.Away.mul_invSelf (resX 2 : BZeroResChartRing .w))
  rw [map_mul, map_one, commonEmbedding_X] at h
  calc
    _ = 1 := h
    _ = _ := by
      change 1 = (χ (UniversalSectorFan.dual 13 2) : Common) * (χ (-UniversalSectorFan.dual 13 2) : Common)
      rw [χ_mul, add_neg_cancel, χ_zero]
      rfl

theorem dual_transition (k : Fin 5) : UniversalSectorFan.dual 12 k =
    ![UniversalSectorFan.dual 13 0, UniversalSectorFan.dual 13 1,
      UniversalSectorFan.dual 13 4 + UniversalSectorFan.dual 13 2,
      UniversalSectorFan.dual 13 2 + UniversalSectorFan.dual 13 3, -UniversalSectorFan.dual 13 2] k := by
  fin_cases k <;> decide +kernel

theorem qValues_common (k : Fin 5) : commonEmbedding (toQ (qValues k)) =
    (χ (UniversalSectorFan.dual 12 k) : Common) := by
  rw [toQ_qValues]
  fin_cases k <;> simp [qResolvedValues, commonEmbedding_X, commonEmbedding_inv, χ_mul, dual_transition]

theorem toQ_common : commonEmbedding.comp (toQ.toRingHom.comp RetainedReesQ.actualChartIso.toRingHom) =
    embedding 3 12 := by
  apply graph_hom_ext
  · intro a
    change commonEmbedding (toQ (RetainedReesQ.actualChartIso (algebraMap ℂ _ a))) = embedding 3 12 (algebraMap ℂ _ a)
    rw [RetainedReesQ.actualChartIso.commutes, toQ.commutes, commonEmbedding_scalar,
      OriginalSectorOriginalBase.graph_embedding_scalar]
  · intro k
    change commonEmbedding (toQ (RetainedReesQ.actualChartIso (Ideal.Quotient.mk _
      (RetainedReesSparse.dualMonomial 12 k)))) = embedding 3 12 (Ideal.Quotient.mk _ _)
    rw [qIso_dual, qValues_common, embedding_mk, RetainedReesSparse.dualMonomial,
      UniversalSectorFan.embed_single, RetainedReesP.χ_value]

theorem separator_w_q : RetainedReesR.chartIso .w ((input 3).g (13 : Fin 15) (12 : Fin 15)) = resX 2 := by
  change RetainedReesR.chartIso .w (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator 13 (UniversalSectorFan.weight 13 12))) = _
  rw [RetainedReesR.denominator_dual 2 (by decide +kernel)]
  simpa [RetainedReesR.index, UniversalSectorFan.coordinateSign] using RetainedReesR.chartIso_dual .w 2

end RetainedReesQR
end
end E11Paper1.Chart4

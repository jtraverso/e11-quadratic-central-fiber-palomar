module

public import E11Paper1.Chart4.BZeroPROverlapPreimage

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, part 3: the ring identities on the cross overlaps

The two restricted charts `U1[1/b]`, `U4[1/b]` of `P'` meet in the EXISTING overlap
`U1 ∩ U4 = U1[1/(b q)] ≃ U4[1/(b v)]` of the complete four-chart `P` machinery (transition
`τ = bZeroSSFullRingTransition .u1 .u4`); the two charts `R_w[1/h₂]`, `R_s[1/h₂]` of `R'` meet in
`R_w[1/(h₂ r)]` inside the EXISTING overlap `R_w[1/r] ≃ R_s[1/v]`.

* explicit values of `τ` on ALL coordinates: `x0 ↦ x0`, `b ↦ b`, `v ↦ 1/(b q)`, `c ↦ -a b q²`,
  `h ↦ h`, `1/(b v) ↦ q`;
* `bZeroPR_identityA`: on `U1[1/(b q)]`, the composite `R_s → U4[1/b] → U4[1/(b v)] ≃ U1[1/(b q)]`
  equals `R_s → R_w[1/r] → U1[1/(b q)]` (via `R_w → U1[1/b]`);
* `bZeroPR_identityB`: on `R_w[1/(h₂ r)]`, the composite `U4 → U4[1/(b v)] ≃ U1[1/(b q)] →
  R_w[1/(h₂ r)]` equals `U4 → R_s[1/h₂] → R_w[1/(h₂ r)]`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- A localization lift commutes with the `ℂ`-structure if the map does. -/
theorem awayLift_const {A T : Type} [CommRing A] [CommRing T] [Algebra ℂ A] [Algebra ℂ T] (a : A)
    (g : A →+* T) (hg : IsUnit (g a)) (hc : ∀ r : ℂ, g (algebraMap ℂ A r) = algebraMap ℂ T r)
    (r : ℂ) :
    IsLocalization.Away.lift a hg (algebraMap ℂ (Localization.Away a) r) = algebraMap ℂ T r := by
  rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away a), IsLocalization.Away.lift_eq, hc]

/-! ## The P-side overlap `U1[1/(b q)] ≃ U4[1/(b v)]` -/

abbrev PRL14 := Localization.Away (ssG .u1 .u4)
abbrev PRL41 := Localization.Away (ssG .u4 .u1)
abbrev l14 (k : Fin 5) : PRL14 := algebraMap (BZeroSSChartRing .u1) PRL14 (ssX k)
abbrev l41 (k : Fin 5) : PRL41 := algebraMap (BZeroSSChartRing .u4) PRL41 (ssX k)
abbrev pI14 : PRL14 := IsLocalization.Away.invSelf (ssG .u1 .u4)
abbrev pI41 : PRL41 := IsLocalization.Away.invSelf (ssG .u4 .u1)
/-- The EXISTING transition `U4[1/(b v)] ≃ U1[1/(b q)]`. -/
abbrev prTau : PRL41 ≃+* PRL14 := bZeroSSFullRingTransition .u1 .u4

theorem pI14_mul : l14 2 * l14 3 * pI14 = 1 := by
  rw [← map_mul]; exact IsLocalization.Away.mul_invSelf (ssG .u1 .u4)

theorem pI41_mul : l41 1 * l41 2 * pI41 = 1 := by
  rw [← map_mul]; exact IsLocalization.Away.mul_invSelf (ssG .u4 .u1)

theorem prTau_subst (k : Fin 6) :
    prTau (algebraMap (BZeroSSChartRing .u4) PRL41 (Ideal.Quotient.mk _ (bZeroSSSubst .u4 k))) =
      algebraMap (BZeroSSChartRing .u1) PRL14 (Ideal.Quotient.mk _ (bZeroSSSubst .u1 k)) := by
  have h := bZeroSSFullRingTransition_fromSubst .u1 .u4 (chartX k)
  rwa [bZeroSSFromSubst_X, bZeroSSFromSubst_X] at h

theorem prTau_x0 : prTau (l41 0) = l14 0 := by
  have := prTau_subst 0; simpa [bZeroSSSubst] using this

theorem prTau_b : prTau (l41 1) = l14 2 := by
  have := prTau_subst 1; simpa [bZeroSSSubst, bZeroSSToric] using this

theorem prTau_h : prTau (l41 4) = l14 4 := by
  have := prTau_subst 5; simpa [bZeroSSSubst] using this

theorem prTau_c : prTau (l41 3) = -(l14 1 * l14 2 * l14 3 ^ 2) := by
  have := bZeroSS_U1U4_c; simpa using this

theorem prTau_v : prTau (l41 2) = pI14 := by
  have h : prTau (l41 2) * (l14 2 * l14 3) = 1 := by
    have h0 := bZeroSS_U1U4_v
    rw [map_mul] at h0
    exact h0
  exact left_inv_eq_right_inv h pI14_mul

theorem prTau_I : prTau pI41 = l14 3 := by
  have h := congrArg prTau pI41_mul
  rw [map_mul, map_mul, map_one, prTau_b, prTau_v] at h
  refine left_inv_eq_right_inv (a := l14 2 * pI14) ?_ ?_
  · linear_combination h
  · linear_combination pI14_mul

theorem prTau_const (r : ℂ) : prTau (algebraMap ℂ PRL41 r) = algebraMap ℂ PRL14 r := by
  have h := bZeroSSFullRingTransition_fromSubst .u1 .u4 (algebraMap ℂ _ r)
  rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at h
  exact h

/-! ## Restrictions `U1[1/b] → U1[1/(b q)]`, `U4[1/b] → U4[1/(b v)]` -/

theorem prR1_unit : IsUnit (algebraMap (BZeroSSChartRing .u1) PRL14 prB1) :=
  IsLocalization.Away.isUnit_of_dvd (S := PRL14) (ssG .u1 .u4) ⟨ssX 3, rfl⟩

theorem prR4_unit : IsUnit (algebraMap (BZeroSSChartRing .u4) PRL41 prB4) :=
  IsLocalization.Away.isUnit_of_dvd (S := PRL41) (ssG .u4 .u1) ⟨ssX 2, rfl⟩

/-- `U1[1/b] → U1[1/(b q)]`. -/
def prR1 : PRU1 →+* PRL14 := IsLocalization.Away.lift prB1 prR1_unit
/-- `U4[1/b] → U4[1/(b v)]`. -/
def prR4 : PRU4 →+* PRL41 := IsLocalization.Away.lift prB4 prR4_unit

theorem prR1_pl (k : Fin 5) : prR1 (pl1 k) = l14 k := IsLocalization.Away.lift_eq prB1 prR1_unit (ssX k)
theorem prR4_pl (k : Fin 5) : prR4 (pl4 k) = l41 k := IsLocalization.Away.lift_eq prB4 prR4_unit (ssX k)

theorem prR1_inv : prR1 pinv1 = l14 3 * pI14 :=
  lift_invSelf_eq _ _ _ _ (by linear_combination pI14_mul)

theorem prR4_inv : prR4 pinv4 = l41 2 * pI41 :=
  lift_invSelf_eq _ _ _ _ (by linear_combination pI41_mul)

theorem prR1_comp : prR1.comp (algebraMap (BZeroSSChartRing .u1) PRU1) = algebraMap _ PRL14 :=
  IsLocalization.Away.lift_comp prB1 prR1_unit

theorem prR4_comp : prR4.comp (algebraMap (BZeroSSChartRing .u4) PRU4) = algebraMap _ PRL41 :=
  IsLocalization.Away.lift_comp prB4 prR4_unit

theorem prR1_const (r : ℂ) : prR1 (algebraMap ℂ PRU1 r) = algebraMap ℂ PRL14 r :=
  awayLift_const _ _ _ (fun r => (IsScalarTower.algebraMap_apply _ _ _ r).symm) r

theorem prR4_const (r : ℂ) : prR4 (algebraMap ℂ PRU4 r) = algebraMap ℂ PRL41 r :=
  awayLift_const _ _ _ (fun r => (IsScalarTower.algebraMap_apply _ _ _ r).symm) r

/-! ## `κ : R_w[1/r] → U1[1/(b q)]` and identity A -/

theorem prKappa_unit :
    IsUnit ((prR1.comp prGw.toRingHom) (bZeroResSlope .w)) := by
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [prGw_X]
  simp only [prGwVals, Matrix.cons_val]
  rw [prR1_pl]
  exact IsLocalization.Away.isUnit_of_dvd (S := PRL14) (ssG .u1 .u4) ⟨ssX 2, mul_comm _ _⟩

/-- `κ : R_w[1/r] → U1[1/(b q)]`, the localization of `R_w → U1[1/b]`. -/
def prKappa : BZeroResOverlap .w →+* PRL14 := IsLocalization.Away.lift _ prKappa_unit

theorem prKappa_loc (k : Fin 5) : prKappa (resLocX .w k) = prR1 (prGw (resX k)) :=
  IsLocalization.Away.lift_eq (bZeroResSlope .w) prKappa_unit (resX k)

theorem prKappa_inv : prKappa (resLocInv .w) = l14 2 * pI14 :=
  lift_invSelf_eq _ _ _ _ (by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [prGw_X]; simp only [prGwVals, Matrix.cons_val]; rw [prR1_pl]
    linear_combination pI14_mul)

theorem prKappa_comp : prKappa.comp (algebraMap _ (BZeroResOverlap .w)) = prR1.comp prGw.toRingHom :=
  IsLocalization.Away.lift_comp _ _

/-- **Identity A.** -/
theorem bZeroPR_identityA :
    prKappa.comp bZeroResStoW.toRingHom = (prTau.toRingHom.comp prR4).comp prGs.toRingHom := by
  apply resQuot_ringHom_ext
  · intro r
    have h1 : prKappa (algebraMap ℂ (BZeroResOverlap .w) r) = algebraMap ℂ PRL14 r :=
      awayLift_const _ _ _ (fun r => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact prR1_const r) r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      RingEquiv.toRingHom_eq_coe]
    rw [h1, prR4_const, prTau_const]
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe]
    rw [bZeroResStoW_X, prGs_X]
    rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
      rfl | rfl | rfl | rfl | rfl
    · simp only [bZeroResStoWVals, prGsVals, Matrix.cons_val]
      rw [prKappa_loc, prGw_X, prR4_pl, prTau_x0]
      simp only [prGwVals, Matrix.cons_val, prR1_pl]
    · simp only [bZeroResStoWVals, prGsVals, Matrix.cons_val]
      rw [prKappa_loc, prGw_X, map_mul, map_mul, prR4_pl, prR4_pl, prTau_h, prTau_b]
      simp only [prGwVals, Matrix.cons_val, map_mul, prR1_pl]
    · simp only [bZeroResStoWVals, prGsVals, Matrix.cons_val]
      rw [map_neg, map_mul, map_pow, prKappa_loc, prKappa_loc, prGw_X, prGw_X, prR4_pl, prTau_c]
      simp only [prGwVals, Matrix.cons_val, map_mul, prR1_pl]
    · simp only [bZeroResStoWVals, prGsVals, Matrix.cons_val]
      rw [prKappa_inv, map_mul, map_mul, prR4_pl, prR4_pl, prTau_b, prTau_v]
    · simp only [bZeroResStoWVals, prGsVals, Matrix.cons_val]
      rw [prKappa_loc, prGw_X, prR4_inv, map_mul, prTau_v, prTau_I]
      simp only [prGwVals, Matrix.cons_val, prR1_inv]
      ring

/-! ## The R-side intersection `R_w[1/(h₂ r)]` and identity B -/

abbrev PRM := Localization.Away (prHw * bZeroResSlope .w)
abbrev mR (k : Fin 5) : PRM := algebraMap (BZeroResChartRing .w) PRM (resX k)
abbrev mI : PRM := IsLocalization.Away.invSelf (prHw * bZeroResSlope .w)

theorem mI_mul : mR 4 * mR 3 * mI = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := PRM) (prHw * bZeroResSlope .w)
  rw [map_mul] at h
  exact h

/-- `R_w[1/h₂] → R_w[1/(h₂ r)]`. -/
abbrev prRa : PRRw →+* PRM := kRes prHw (bZeroResSlope .w)
/-- `R_w[1/r] → R_w[1/(h₂ r)]`. -/
abbrev prRb : BZeroResOverlap .w →+* PRM := kRes' prHw (bZeroResSlope .w)

theorem prRa_rl (k : Fin 5) : prRa (rlw k) = mR k := kRes_algebraMap _ _ _
theorem prRb_rl (k : Fin 5) : prRb (resLocX .w k) = mR k := kRes'_algebraMap _ _ _

theorem prRa_inv : prRa rinvw = mR 3 * mI :=
  lift_invSelf_eq _ _ _ _ (by linear_combination mI_mul)

theorem prRb_inv : prRb (resLocInv .w) = mR 4 * mI :=
  lift_invSelf_eq _ _ _ _ (by linear_combination mI_mul)

theorem prRa_const (r : ℂ) : prRa (algebraMap ℂ PRRw r) = algebraMap ℂ PRM r :=
  awayLift_const _ _ _ (fun r => (IsScalarTower.algebraMap_apply _ _ _ r).symm) r

theorem prRb_const (r : ℂ) : prRb (algebraMap ℂ (BZeroResOverlap .w) r) = algebraMap ℂ PRM r :=
  awayLift_const _ _ _ (fun r => (IsScalarTower.algebraMap_apply _ _ _ r).symm) r

theorem prLamS_unit : IsUnit ((prRb.comp bZeroResStoW.toRingHom) prHs) := by
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [bZeroResStoW_X]; simp only [bZeroResStoWVals, Matrix.cons_val]; rw [prRb_rl]
  exact IsLocalization.Away.isUnit_of_dvd (S := PRM) (prHw * bZeroResSlope .w) ⟨bZeroResSlope .w, rfl⟩

/-- `λ : R_s[1/h₂] → R_w[1/(h₂ r)]` (the existing transition `R_s → R_w[1/r]`, localized). -/
def prLamS : PRRs →+* PRM := IsLocalization.Away.lift prHs prLamS_unit

theorem prLamS_rl (k : Fin 5) : prLamS (rls k) = prRb (bZeroResStoW (resX k)) :=
  IsLocalization.Away.lift_eq prHs prLamS_unit (resX k)

theorem prLamS_inv : prLamS rinvs = mR 3 * mI :=
  lift_invSelf_eq _ _ _ _ (by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [bZeroResStoW_X]; simp only [bZeroResStoWVals, Matrix.cons_val]; rw [prRb_rl]
    linear_combination mI_mul)

theorem prLamS_comp : prLamS.comp (algebraMap _ PRRs) = prRb.comp bZeroResStoW.toRingHom :=
  IsLocalization.Away.lift_comp _ _

theorem prMu_unit : IsUnit ((prRa.comp prF1.toRingHom) (ssG .u1 .u4)) := by
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show ssG .u1 .u4 = ssX 2 * ssX 3 from rfl, map_mul, prF1_X, prF1_X]
  simp only [prF1Vals, Matrix.cons_val]
  rw [map_mul, prRa_inv, prRa_rl]
  refine isUnit_iff_exists_inv.mpr ⟨mR 4 * mR 4 * mI, ?_⟩
  linear_combination (mR 3 * mR 4 * mI + 1) * mI_mul

/-- `μ : U1[1/(b q)] → R_w[1/(h₂ r)]` (the localization of `U1 → R_w[1/h₂]`). -/
def prMu : PRL14 →+* PRM := IsLocalization.Away.lift _ prMu_unit

theorem prMu_l (k : Fin 5) : prMu (l14 k) = prRa (prF1 (ssX k)) :=
  IsLocalization.Away.lift_eq (ssG .u1 .u4) prMu_unit (ssX k)

theorem prMu_inv : prMu pI14 = mR 4 * mR 4 * mI :=
  lift_invSelf_eq _ _ _ _ (by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show ssG .u1 .u4 = ssX 2 * ssX 3 from rfl, map_mul, prF1_X, prF1_X]
    simp only [prF1Vals, Matrix.cons_val]
    rw [map_mul, prRa_inv, prRa_rl]
    linear_combination (mR 3 * mR 4 * mI + 1) * mI_mul)

theorem prMu_comp : prMu.comp (algebraMap _ PRL14) = prRa.comp prF1.toRingHom :=
  IsLocalization.Away.lift_comp _ _

/-- **Identity B.** -/
theorem bZeroPR_identityB :
    prMu.comp (prTau.toRingHom.comp (algebraMap _ PRL41)) = prLamS.comp prF4.toRingHom := by
  apply hypQuot_ringHom_ext
  · intro r
    have h1 : prMu (algebraMap ℂ PRL14 r) = algebraMap ℂ PRM r :=
      awayLift_const _ _ _ (fun r => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact prRa_const r) r
    have h2 : prLamS (algebraMap ℂ PRRs r) = algebraMap ℂ PRM r :=
      awayLift_const _ _ _ (fun r => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact prRb_const r) r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      RingEquiv.toRingHom_eq_coe]
    rw [← IsScalarTower.algebraMap_apply, prTau_const, h1, h2]
  · intro k
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.toRingHom_eq_coe]
    change prMu (prTau (l41 k)) = prLamS (prF4 (ssX k))
    rw [prF4_X]
    rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
      rfl | rfl | rfl | rfl | rfl
    · simp only [prF4Vals, Matrix.cons_val]
      rw [prTau_x0, prMu_l, prF1_X, prLamS_rl, bZeroResStoW_X]
      simp only [prF1Vals, bZeroResStoWVals, Matrix.cons_val, prRa_rl, prRb_rl]
    · simp only [prF4Vals, Matrix.cons_val]
      rw [prTau_b, prMu_l, prF1_X, prLamS_inv]
      simp only [prF1Vals, Matrix.cons_val, prRa_inv]
    · simp only [prF4Vals, Matrix.cons_val]
      rw [prTau_v, prMu_inv, map_mul, prLamS_rl, prLamS_rl, bZeroResStoW_X, bZeroResStoW_X]
      simp only [bZeroResStoWVals, Matrix.cons_val, prRb_rl, prRb_inv]
      ring
    · simp only [prF4Vals, Matrix.cons_val]
      rw [prTau_c, map_neg, map_mul, map_mul, map_pow, prMu_l, prMu_l, prMu_l, prF1_X, prF1_X,
        prF1_X, prLamS_rl, bZeroResStoW_X]
      simp only [prF1Vals, bZeroResStoWVals, Matrix.cons_val, map_mul, map_neg, map_pow, prRa_rl,
        prRa_inv, prRb_rl]
      linear_combination (-(mR 2 * mR 3 ^ 2)) * mI_mul
    · simp only [prF4Vals, Matrix.cons_val]
      rw [prTau_h, prMu_l, prF1_X, map_mul, prLamS_rl, prLamS_rl, bZeroResStoW_X, bZeroResStoW_X]
      simp only [prF1Vals, bZeroResStoWVals, Matrix.cons_val, map_mul, prRa_rl, prRb_rl]

end
end E11Paper1.Chart4

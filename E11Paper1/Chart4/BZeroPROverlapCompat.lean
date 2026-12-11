module

public import E11Paper1.Chart4.BZeroPROverlapQuad

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, part 2: ring identities behind the comparison

* `prLam1`, `prLam4`: the chart maps `T_P[1/b_P] → U1[1/b]`, `U4[1/b]` (localized actual maps
  `bZeroSSFromQuad`);
* `prLam1_theta`, `prLam4_theta`: the quadratic transition `Θ` followed by `λ` is the actual
  chart map of `R` followed by the inverse comparison (this is what makes the comparison
  compatible with the maps to `BZeroChart1QuadraticFamily`);
* `bZeroPRE1_original`, `bZeroPRE4_original`: the comparisons preserve EVERY original coordinate
  `(x0,x1,x2,x3,t,h)` of the R54 x0-chart (hence the full original parameter `t`), and `s`;
* explicit values of the P-side transition `U4[1/(b v)] ≃ U1[1/(b q)]` on all coordinates.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic extensionality for the raw quadratic charts -/

theorem rawQuad_algHom_ext {rels : Fin 2 → BZeroIncidenceAmbient} {T : Type} [CommRing T]
    [Algebra ℂ T] {f g : BZeroRawQuadRing rels →ₐ[ℂ] T}
    (hX : ∀ k, f (AdjoinRoot.of _ (chartX k)) = g (AdjoinRoot.of _ (chartX k)))
    (hr : f (AdjoinRoot.root _) = g (AdjoinRoot.root _)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext _ hr
  apply chartQuot_ringHom_ext
  · intro r
    exact (f.commutes r).trans (g.commutes r).symm
  · intro k; exact hX k

theorem bZeroSSFromQuad_of (c : BZeroSSChart) (k : Fin 6) :
    bZeroSSFromQuad c (AdjoinRoot.of _ (chartX k)) =
      Ideal.Quotient.mk _ (aeval (bZeroSSSubst c) (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X k))) := by
  change bZeroSSFromSubst c (bZeroQuadSubstEquiv _ (AdjoinRoot.of _ (Ideal.Quotient.mk _ (X k)))) = _
  rw [bZeroQuadSubstEquiv_of, bZeroSSFromSubst_mk]

theorem bZeroResFromQuad_of (side : BZeroResSide) (k : Fin 6) :
    bZeroResFromQuad side (AdjoinRoot.of _ (chartX k)) =
      Ideal.Quotient.mk _ (aeval (bZeroResSubst side) (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X k))) := by
  change bZeroResFromSubst side (bZeroQuadSubstEquiv _ (AdjoinRoot.of _ (Ideal.Quotient.mk _ (X k)))) = _
  rw [bZeroQuadSubstEquiv_of, bZeroResFromSubst_mk]

/-- `b_P` on every chart: `b`, `-a p² c`, `r v`, `b`. -/
theorem bZeroSSFromQuad_prQb (c : BZeroSSChart) :
    bZeroSSFromQuad c prQb = Ideal.Quotient.mk _ (bZeroSSToric c 1) := by
  rw [bZeroSSFromQuad_of]
  simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst]

/-- `h₂` on both charts of `R` is the coordinate `resX 4`. -/
theorem bZeroResFromQuad_prQh (side : BZeroResSide) : bZeroResFromQuad side prQh = resX 4 := by
  rw [bZeroResFromQuad_of]
  cases side <;> simp [BZeroSaturationTask.substVar, Function.update, bZeroResSubst]

/-! ## The localized chart maps `λ_c : T_P[1/b_P] → U_c[1/b]` -/

theorem prLam1_unit : ∀ y : Submonoid.powers prQb,
    IsUnit (((IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u1) PRU1).comp (bZeroSSFromQuad .u1)) y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  apply IsUnit.pow
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', bZeroSSFromQuad_prQb]
  simp only [bZeroSSToric, Matrix.cons_val]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem prLam4_unit : ∀ y : Submonoid.powers prQb,
    IsUnit (((IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u4) PRU4).comp (bZeroSSFromQuad .u4)) y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  apply IsUnit.pow
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', bZeroSSFromQuad_prQb]
  simp only [bZeroSSToric, Matrix.cons_val]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `λ_1 : T_P[1/b_P] → U1[1/b]`. -/
def prLam1 : PRQuadPLoc →ₐ[ℂ] PRU1 := IsLocalization.liftAlgHom prLam1_unit
/-- `λ_4 : T_P[1/b_P] → U4[1/b]`. -/
def prLam4 : PRQuadPLoc →ₐ[ℂ] PRU4 := IsLocalization.liftAlgHom prLam4_unit

theorem prLam1_algebraMap (x : PRQuadP) :
    prLam1 (algebraMap _ _ x) = algebraMap _ PRU1 (bZeroSSFromQuad .u1 x) :=
  IsLocalization.lift_eq _ _

theorem prLam4_algebraMap (x : PRQuadP) :
    prLam4 (algebraMap _ _ x) = algebraMap _ PRU4 (bZeroSSFromQuad .u4 x) :=
  IsLocalization.lift_eq _ _

theorem prLam1_psi (j : Fin 6) :
    prLam1 (prPsiP (locX bZeroPv j)) = algebraMap (BZeroSSChartRing .u1) PRU1
      (Ideal.Quotient.mk _ (aeval (bZeroSSSubst .u1) (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X j)))) := by
  rw [prPsiP_algebraMap, prOfP_apply, prLam1_algebraMap]
  exact congrArg _ (bZeroSSFromQuad_of .u1 j)

theorem prLam4_psi (j : Fin 6) :
    prLam4 (prPsiP (locX bZeroPv j)) = algebraMap (BZeroSSChartRing .u4) PRU4
      (Ideal.Quotient.mk _ (aeval (bZeroSSSubst .u4) (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X j)))) := by
  rw [prPsiP_algebraMap, prOfP_apply, prLam4_algebraMap]
  exact congrArg _ (bZeroSSFromQuad_of .u4 j)

theorem prLam1_psi_inv : prLam1 (prPsiP (locInv bZeroPv)) = pinv1 := by
  have h1 : prLam1 (prPsiP (locInv bZeroPv)) * pl1 2 = 1 := by
    have := prLam1_psi 1
    simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric] at this
    rw [show pl1 2 = prLam1 (prPsiP (locX bZeroPv 1)) from this.symm, ← map_mul, ← map_mul,
      mul_comm, locX_mul_locInv, map_one, map_one]
  exact left_inv_eq_right_inv h1 pl1_inv

theorem prLam4_psi_inv : prLam4 (prPsiP (locInv bZeroPv)) = pinv4 := by
  have h1 : prLam4 (prPsiP (locInv bZeroPv)) * pl4 1 = 1 := by
    have := prLam4_psi 1
    simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric] at this
    rw [show pl4 1 = prLam4 (prPsiP (locX bZeroPv 1)) from this.symm, ← map_mul, ← map_mul,
      mul_comm, locX_mul_locInv, map_one, map_one]
  exact left_inv_eq_right_inv h1 pl4_inv

/-- **`λ_1 ∘ Θ = (R_w → U1[1/b]) ∘ (T_R → R_w)`.** -/
theorem prLam1_theta : prLam1.comp prTheta = prGw.comp (bZeroResFromQuad .w) := by
  apply rawQuad_algHom_ext
  · intro k
    simp only [AlgHom.comp_apply, bZeroResFromQuad_of]
    erw [prTheta_of, bZeroRtoPv_X]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam1_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroResSubst, prGw,
        prGwVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val, map_mul]
      rw [prLam1_psi, prLam1_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGw, prGwVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val, map_mul]
      rw [prLam1_psi, prLam1_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGw, prGwVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam1_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGw, prGwVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam1_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGw, prGwVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam1_psi_inv]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroResSubst, prGw, prGwVals, resLift_mk]
  · simp only [AlgHom.comp_apply, prTheta_root_eq, prLam1_algebraMap, bZeroSSFromQuad_root,
      bZeroResFromQuad_root.1, map_mul, prGw_X]
    simp [bZeroSSToric, prGwVals]

/-- **`λ_4 ∘ Θ = (R_s → U4[1/b]) ∘ (T_R → R_s)`.** -/
theorem prLam4_theta : prLam4.comp prTheta = prGs.comp (bZeroResFromQuad .s) := by
  apply rawQuad_algHom_ext
  · intro k
    simp only [AlgHom.comp_apply, bZeroResFromQuad_of]
    erw [prTheta_of, bZeroRtoPv_X]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam4_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroResSubst, prGs,
        prGsVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val, map_mul]
      rw [prLam4_psi, prLam4_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGs, prGsVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val, map_mul]
      rw [prLam4_psi, prLam4_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGs, prGsVals, resLift_mk]
      ring
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam4_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGs, prGsVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam4_psi]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroSSSubst, bZeroSSToric,
        bZeroResSubst, prGs, prGsVals, resLift_mk]
    · simp only [bZeroRtoPvVals, Matrix.cons_val]
      rw [prLam4_psi_inv]
      simp [BZeroSaturationTask.substVar, Function.update, bZeroResSubst, prGs, prGsVals,
        resLift_mk]
  · simp only [AlgHom.comp_apply, prTheta_root_eq, prLam4_algebraMap, bZeroSSFromQuad_root,
      bZeroResFromQuad_root.2, map_mul, map_neg, prGs_X]
    simp [bZeroSSToric, prGsVals]

/-- **The first comparison preserves EVERY original coordinate and `s`**: for every element `z`
of the actual third-slope quadratic chart ring `A_R[s]/(s²-t)` (generated by the original
coordinates `x0, x1, w, x3, t, h₂` and `s`), its value on `R_w`, transported by
`bZeroPRE1⁻¹`, equals the value on `U1` of its reciprocal substitute `Θ z` in
`(A_P[s]/(s²-t))[1/b_P]`. -/
theorem bZeroPRE1_original (z : PRQuadR) :
    bZeroPRE1.symm (algebraMap _ PRRw (bZeroResFromQuad .w z)) = prLam1 (prTheta z) := by
  rw [bZeroPRE1_symm_algebraMap]
  exact (congrArg (fun φ => φ z) prLam1_theta).symm

/-- **The second comparison preserves EVERY original coordinate and `s`.** -/
theorem bZeroPRE4_original (z : PRQuadR) :
    bZeroPRE4.symm (algebraMap _ PRRs (bZeroResFromQuad .s z)) = prLam4 (prTheta z) := by
  rw [bZeroPRE4_symm_algebraMap]
  exact (congrArg (fun φ => φ z) prLam4_theta).symm

/-- The new parameter `s` is preserved: `Θ s = s`. -/
theorem prTheta_s : prTheta (AdjoinRoot.root _) = algebraMap PRQuadP PRQuadPLoc
    (AdjoinRoot.root _) := prTheta_root_eq

end
end E11Paper1.Chart4

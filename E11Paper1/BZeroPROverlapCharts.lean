module

public import E11Paper1.BZeroSecondSlopeFullOverlapGate
public import E11Paper1.BZeroThirdSlopeResolutionGate

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, part 1: the two affine chart comparisons (algebra)

The EXISTING resolved models are `BZeroSecondSlopeResolved` (`P`, four charts `U1 … U4`) and
`BZeroThirdSlopeResolved` (`R`, two charts `R_w`, `R_s`).  The old PR overlap of the raw charts
inverts `b_P = v = chartX 1` on `P` and `h₂ = chartX 5` on `R`; these are RECIPROCAL
(`bZeroPREquiv`: `h₂ ↦ 1/v`, `x1 ↦ h v`, `w ↦ x2 v`).

On the resolved charts the slope `b_P` is the coordinate `ssX 2` of `U1 = (x0,a,b,q,h)` and the
coordinate `ssX 1` of `U4 = (x0,b,v,c,h)`; `h₂` is the coordinate `resX 4` of both
`R_w = (x0,x1,w,r,h₂)` and `R_s = (x0,x1,x3,v,h₂)`.  We DERIVE the explicit ring maps

* `U1 → R_w[1/h₂]`: `a ↦ w h₂`, `b ↦ 1/h₂`, `q ↦ r`, `h ↦ x1 h₂`, `x0 ↦ x0`;
* `R_w → U1[1/b]`: `x1 ↦ h b`, `w ↦ a b`, `r ↦ q`, `h₂ ↦ 1/b`, `x0 ↦ x0`;
* `U4 → R_s[1/h₂]`: `b ↦ 1/h₂`, `v ↦ v_R h₂`, `c ↦ x3`, `h ↦ x1 h₂`, `x0 ↦ x0`;
* `R_s → U4[1/b]`: `x1 ↦ h b`, `x3 ↦ c`, `v_R ↦ b v`, `h₂ ↦ 1/b`, `x0 ↦ x0`;

check that each sends the literal FIRST hypersurface relation `B(…) - …` of the source chart to
zero (the second relation `b a c + s²`, resp. `w x3 + s²`, is built into the charts), and prove
that they induce MUTUALLY INVERSE isomorphisms

`bZeroPRE1 : U1[1/b] ≃ R_w[1/h₂]`, `bZeroPRE4 : U4[1/b] ≃ R_s[1/h₂]`,

preserving EVERY original coordinate `(x0,x1,x2,x3,t,h)` of the R54 x0-chart (hence the full
original parameter `t`), and the new parameter `s`.
-/

namespace E11Paper1
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic: localizations of two polynomial quotients from inverse lifts -/

section generic

variable {σ τ : Type} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}

theorem mvQuot_ringHom_ext {T : Type} [CommRing T] {φ ψ : (MvPolynomial σ ℂ ⧸ I) →+* T}
    (hC : ∀ r : ℂ, φ (algebraMap ℂ _ r) = ψ (algebraMap ℂ _ r))
    (hX : ∀ k, φ (Ideal.Quotient.mk I (X k)) = ψ (Ideal.Quotient.mk I (X k))) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r; exact hC r
  · intro k; exact hX k

/-- Ring isomorphism between two localizations of polynomial quotients from mutually inverse
substitutions checked on coordinates. -/
def mvAwayEquiv (a : MvPolynomial σ ℂ ⧸ I) (b : MvPolynomial τ ℂ ⧸ J)
    (F : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] Localization.Away b)
    (G : (MvPolynomial τ ℂ ⧸ J) →ₐ[ℂ] Localization.Away a)
    (hF : IsUnit (F a)) (hG : IsUnit (G b))
    (h1 : ∀ k, IsLocalization.Away.lift b (g := G.toRingHom) hG (F (Ideal.Quotient.mk I (X k))) =
      algebraMap _ (Localization.Away a) (Ideal.Quotient.mk I (X k)))
    (h2 : ∀ k, IsLocalization.Away.lift a (g := F.toRingHom) hF (G (Ideal.Quotient.mk J (X k))) =
      algebraMap _ (Localization.Away b) (Ideal.Quotient.mk J (X k))) :
    Localization.Away a ≃+* Localization.Away b :=
  RingEquiv.ofRingHom (IsLocalization.Away.lift a (g := F.toRingHom) hF)
    (IsLocalization.Away.lift b (g := G.toRingHom) hG)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers b)
      apply mvQuot_ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ ⧸ I) (Localization.Away a) r,
          IsLocalization.Away.lift_eq]
        simp only [RingHom.coe_coe, AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial τ ℂ ⧸ J) (Localization.Away b) r
      · intro k
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.id_apply]
        exact h2 k)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers a)
      apply mvQuot_ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial τ ℂ ⧸ J) (Localization.Away b) r,
          IsLocalization.Away.lift_eq]
        simp only [RingHom.coe_coe, AlgHom.commutes]
        exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ ⧸ I) (Localization.Away a) r
      · intro k
        simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.id_apply]
        exact h1 k)

theorem mvAwayEquiv_algebraMap (a : MvPolynomial σ ℂ ⧸ I) (b : MvPolynomial τ ℂ ⧸ J)
    (F G hF hG h1 h2) (x : MvPolynomial σ ℂ ⧸ I) :
    mvAwayEquiv a b F G hF hG h1 h2 (algebraMap _ _ x) = F x :=
  IsLocalization.Away.lift_eq (g := F.toRingHom) a hF x

theorem mvAwayEquiv_symm_algebraMap (a : MvPolynomial σ ℂ ⧸ I) (b : MvPolynomial τ ℂ ⧸ J)
    (F G hF hG h1 h2) (x : MvPolynomial τ ℂ ⧸ J) :
    (mvAwayEquiv a b F G hF hG h1 h2).symm (algebraMap _ _ x) = G x :=
  IsLocalization.Away.lift_eq (g := G.toRingHom) b hG x

/-- Evaluating a polynomial at the images of the coordinates under an algebra map out of the
quotient. -/
theorem mvQuot_aeval_images {T : Type} [CommRing T] [Algebra ℂ T]
    (f : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] T) (p : MvPolynomial σ ℂ) :
    aeval (fun k => f (Ideal.Quotient.mk I (X k))) p = f (Ideal.Quotient.mk I p) := by
  have : (f.comp (Ideal.Quotient.mkₐ ℂ I)) = aeval (fun k => f (Ideal.Quotient.mk I (X k))) := by
    apply MvPolynomial.algHom_ext; intro k; simp
  rw [← this]; rfl

theorem mvQuot_aeval_rel {T : Type} [CommRing T] [Algebra ℂ T]
    (f : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] T) (p : MvPolynomial σ ℂ) (hp : p ∈ I) :
    aeval (fun k => f (Ideal.Quotient.mk I (X k))) p = 0 := by
  rw [mvQuot_aeval_images, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

end generic

/-! ## The slopes and the localized charts -/

/-- `b_P` on `U1 = (x0,a,b,q,h)`. -/
abbrev prB1 : BZeroSSChartRing .u1 := ssX 2
/-- `b_P` on `U4 = (x0,b,v,c,h)`. -/
abbrev prB4 : BZeroSSChartRing .u4 := ssX 1
/-- `h₂` on `R_w = (x0,x1,w,r,h₂)`. -/
abbrev prHw : BZeroResChartRing .w := resX 4
/-- `h₂` on `R_s = (x0,x1,x3,v,h₂)`. -/
abbrev prHs : BZeroResChartRing .s := resX 4

/-- `U1[1/b]`. -/
abbrev PRU1 := Localization.Away prB1
/-- `U4[1/b]`. -/
abbrev PRU4 := Localization.Away prB4
/-- `R_w[1/h₂]`. -/
abbrev PRRw := Localization.Away prHw
/-- `R_s[1/h₂]`. -/
abbrev PRRs := Localization.Away prHs

abbrev pl1 (k : Fin 5) : PRU1 := algebraMap (BZeroSSChartRing .u1) PRU1 (ssX k)
abbrev pl4 (k : Fin 5) : PRU4 := algebraMap (BZeroSSChartRing .u4) PRU4 (ssX k)
abbrev rlw (k : Fin 5) : PRRw := algebraMap (BZeroResChartRing .w) PRRw (resX k)
abbrev rls (k : Fin 5) : PRRs := algebraMap (BZeroResChartRing .s) PRRs (resX k)
abbrev pinv1 : PRU1 := IsLocalization.Away.invSelf prB1
abbrev pinv4 : PRU4 := IsLocalization.Away.invSelf prB4
abbrev rinvw : PRRw := IsLocalization.Away.invSelf prHw
abbrev rinvs : PRRs := IsLocalization.Away.invSelf prHs

theorem pl1_inv : pl1 2 * pinv1 = 1 := IsLocalization.Away.mul_invSelf _
theorem pl4_inv : pl4 1 * pinv4 = 1 := IsLocalization.Away.mul_invSelf _
theorem rlw_inv : rlw 4 * rinvw = 1 := IsLocalization.Away.mul_invSelf _
theorem rls_inv : rls 4 * rinvs = 1 := IsLocalization.Away.mul_invSelf _

/-! ## The relations in the localized charts -/

theorem pl1_rel :
    (-(pl1 1 * pl1 2 * pl1 3 ^ 2)) ^ 2 + pl1 0 ^ 4 * (pl1 4 * pl1 2) ^ 4 * pl1 1 ^ 4 +
      (pl1 4 * pl1 2) ^ 4 + 1 + pl1 1 ^ 4 + pl1 0 ^ 4 * (-(pl1 1 * pl1 2 * pl1 3 ^ 2)) ^ 4 -
        pl1 0 * pl1 4 = 0 := by
  have h := mvQuot_aeval_rel (IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u1) PRU1)
    (bZeroSSBRel (X 1) (X 2) (-(X 1 * X 2 * X 3 ^ 2)))
    (by rw [← bZeroSSRelation_explicit.1]; exact Ideal.mem_span_singleton_self _)
  simpa [bZeroSSBRel] using h

theorem pl4_rel :
    pl4 3 ^ 2 + pl4 0 ^ 4 * (pl4 4 * pl4 1) ^ 4 * (-(pl4 1 * pl4 2 ^ 2 * pl4 3)) ^ 4 +
      (pl4 4 * pl4 1) ^ 4 + 1 + (-(pl4 1 * pl4 2 ^ 2 * pl4 3)) ^ 4 + pl4 0 ^ 4 * pl4 3 ^ 4 -
        pl4 0 * pl4 4 = 0 := by
  have h := mvQuot_aeval_rel (IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u4) PRU4)
    (bZeroSSBRel (-(X 1 * X 2 ^ 2 * X 3)) (X 1) (X 3))
    (by rw [← bZeroSSRelation_explicit.2.2.2]; exact Ideal.mem_span_singleton_self _)
  simpa [bZeroSSBRel] using h

theorem rlw_rel :
    (-(rlw 2 * rlw 3 ^ 2)) ^ 2 + rlw 0 ^ 4 * rlw 1 ^ 4 * (rlw 4 * rlw 2) ^ 4 + rlw 1 ^ 4 + 1 +
      (rlw 4 * rlw 2) ^ 4 + rlw 0 ^ 4 * (-(rlw 2 * rlw 3 ^ 2)) ^ 4 - rlw 0 * rlw 1 * rlw 4 =
        0 := by
  have h := mvQuot_aeval_rel (IsScalarTower.toAlgHom ℂ (BZeroResChartRing .w) PRRw)
    (bZeroResRelation .w) (bZeroResRelation_mem .w)
  rw [bZeroResRelation_w] at h
  simpa using h

theorem rls_rel :
    rls 2 ^ 2 + rls 0 ^ 4 * rls 1 ^ 4 * (rls 4 * -(rls 3 ^ 2 * rls 2)) ^ 4 + rls 1 ^ 4 + 1 +
      (rls 4 * -(rls 3 ^ 2 * rls 2)) ^ 4 + rls 0 ^ 4 * rls 2 ^ 4 - rls 0 * rls 1 * rls 4 = 0 := by
  have h := mvQuot_aeval_rel (IsScalarTower.toAlgHom ℂ (BZeroResChartRing .s) PRRs)
    (bZeroResRelation .s) (bZeroResRelation_mem .s)
  rw [bZeroResRelation_s] at h
  simpa using h

/-! ## The four explicit ring maps -/

/-- Values of `U1 → R_w[1/h₂]`. -/
def prF1Vals : Fin 5 → PRRw := ![rlw 0, rlw 2 * rlw 4, rinvw, rlw 3, rlw 1 * rlw 4]

theorem prF1_rel : aeval prF1Vals (bZeroSSRelation .u1) = 0 := by
  rw [bZeroSSRelation_explicit.1]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, map_one]
  simp only [prF1Vals, Matrix.cons_val]
  linear_combination rlw_rel + ((rlw 2 * rlw 3 ^ 2) ^ 2 * (rlw 4 * rinvw + 1) +
    (rlw 0 ^ 4 * rlw 1 ^ 4 * (rlw 2 * rlw 4) ^ 4 + rlw 1 ^ 4 + rlw 0 ^ 4 * (rlw 2 * rlw 3 ^ 2) ^ 4) *
      ((rlw 4 * rinvw) ^ 3 + (rlw 4 * rinvw) ^ 2 + rlw 4 * rinvw + 1)) * rlw_inv

/-- **`U1 → R_w[1/h₂]`**: `a ↦ w h₂`, `b ↦ 1/h₂`, `q ↦ r`, `h ↦ x1 h₂`. -/
def prF1 : BZeroSSChartRing .u1 →ₐ[ℂ] PRRw := ssLift .u1 prF1Vals prF1_rel

/-- Values of `R_w → U1[1/b]`. -/
def prGwVals : Fin 5 → PRU1 := ![pl1 0, pl1 4 * pl1 2, pl1 1 * pl1 2, pl1 3, pinv1]

theorem prGw_rel : aeval prGwVals (bZeroResRelation .w) = 0 := by
  rw [bZeroResRelation_w]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, map_one]
  simp only [prGwVals, Matrix.cons_val]
  linear_combination pl1_rel + ((pl1 0 ^ 4 * (pl1 4 * pl1 2) ^ 4 * pl1 1 ^ 4 + pl1 1 ^ 4) *
      ((pl1 2 * pinv1) ^ 3 + (pl1 2 * pinv1) ^ 2 + pl1 2 * pinv1 + 1) - pl1 0 * pl1 4) * pl1_inv

/-- **`R_w → U1[1/b]`**: `x1 ↦ h b`, `w ↦ a b`, `r ↦ q`, `h₂ ↦ 1/b`. -/
def prGw : BZeroResChartRing .w →ₐ[ℂ] PRU1 := resLift .w prGwVals prGw_rel

/-- Values of `U4 → R_s[1/h₂]`. -/
def prF4Vals : Fin 5 → PRRs := ![rls 0, rinvs, rls 3 * rls 4, rls 2, rls 1 * rls 4]

theorem prF4_rel : aeval prF4Vals (bZeroSSRelation .u4) = 0 := by
  rw [bZeroSSRelation_explicit.2.2.2]
  simp only [bZeroSSBRel, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, map_one]
  simp only [prF4Vals, Matrix.cons_val]
  linear_combination rls_rel + (rls 0 ^ 4 * rls 1 ^ 4 * (rls 4 * rls 3 ^ 2 * rls 2) ^ 4 *
      ((rls 4 * rinvs) ^ 7 + (rls 4 * rinvs) ^ 6 + (rls 4 * rinvs) ^ 5 + (rls 4 * rinvs) ^ 4 +
        (rls 4 * rinvs) ^ 3 + (rls 4 * rinvs) ^ 2 + rls 4 * rinvs + 1) +
    (rls 1 ^ 4 + (rls 4 * rls 3 ^ 2 * rls 2) ^ 4) *
      ((rls 4 * rinvs) ^ 3 + (rls 4 * rinvs) ^ 2 + rls 4 * rinvs + 1)) * rls_inv

/-- **`U4 → R_s[1/h₂]`**: `b ↦ 1/h₂`, `v ↦ v_R h₂`, `c ↦ x3`, `h ↦ x1 h₂`. -/
def prF4 : BZeroSSChartRing .u4 →ₐ[ℂ] PRRs := ssLift .u4 prF4Vals prF4_rel

/-- Values of `R_s → U4[1/b]`. -/
def prGsVals : Fin 5 → PRU4 := ![pl4 0, pl4 4 * pl4 1, pl4 3, pl4 1 * pl4 2, pinv4]

theorem prGs_rel : aeval prGsVals (bZeroResRelation .s) = 0 := by
  rw [bZeroResRelation_s]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, map_one]
  simp only [prGsVals, Matrix.cons_val]
  linear_combination pl4_rel + ((pl4 0 ^ 4 * (pl4 4 * pl4 1) ^ 4 * (pl4 1 * pl4 2 ^ 2 * pl4 3) ^ 4 +
      (pl4 1 * pl4 2 ^ 2 * pl4 3) ^ 4) *
      ((pl4 1 * pinv4) ^ 3 + (pl4 1 * pinv4) ^ 2 + pl4 1 * pinv4 + 1) - pl4 0 * pl4 4) * pl4_inv

/-- **`R_s → U4[1/b]`**: `x1 ↦ h b`, `x3 ↦ c`, `v_R ↦ b v`, `h₂ ↦ 1/b`. -/
def prGs : BZeroResChartRing .s →ₐ[ℂ] PRU4 := resLift .s prGsVals prGs_rel

/-! ## Coordinate values -/

theorem prF1_X (k : Fin 5) : prF1 (ssX k) = prF1Vals k := ssLift_X _ _ _ k
theorem prGw_X (k : Fin 5) : prGw (resX k) = prGwVals k := resLift_X _ _ _ k
theorem prF4_X (k : Fin 5) : prF4 (ssX k) = prF4Vals k := ssLift_X _ _ _ k
theorem prGs_X (k : Fin 5) : prGs (resX k) = prGsVals k := resLift_X _ _ _ k

theorem prF1_unit : IsUnit (prF1 prB1) := by rw [prF1_X]; exact isUnit_invSelf _
theorem prGw_unit : IsUnit (prGw prHw) := by rw [prGw_X]; exact isUnit_invSelf _
theorem prF4_unit : IsUnit (prF4 prB4) := by rw [prF4_X]; exact isUnit_invSelf _
theorem prGs_unit : IsUnit (prGs prHs) := by rw [prGs_X]; exact isUnit_invSelf _

/-! ## The two mutually inverse chart comparisons -/

theorem prE1_h1 (k : Fin 5) :
    IsLocalization.Away.lift prHw (g := prGw.toRingHom) prGw_unit (prF1 (ssX k)) = pl1 k := by
  have hl : ∀ x, IsLocalization.Away.lift prHw (g := prGw.toRingHom) prGw_unit
      (algebraMap _ PRRw x) = prGw x := fun x => IsLocalization.Away.lift_eq _ _ x
  have hinv : IsLocalization.Away.lift prHw (g := prGw.toRingHom) prGw_unit rinvw = pl1 2 :=
    lift_invSelf_eq _ _ _ _ (by
      change prGw (resX 4) * pl1 2 = 1
      rw [prGw_X]; simp only [prGwVals, Matrix.cons_val]; rw [mul_comm]; exact pl1_inv)
  rw [prF1_X]
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  · simp only [prF1Vals, Matrix.cons_val]; rw [hl, prGw_X]; rfl
  · simp only [prF1Vals, Matrix.cons_val]
    rw [map_mul, hl, hl, prGw_X, prGw_X]
    simp only [prGwVals, Matrix.cons_val]
    linear_combination pl1 1 * pl1_inv
  · simp only [prF1Vals, Matrix.cons_val]; exact hinv
  · simp only [prF1Vals, Matrix.cons_val]; rw [hl, prGw_X]; rfl
  · simp only [prF1Vals, Matrix.cons_val]
    rw [map_mul, hl, hl, prGw_X, prGw_X]
    simp only [prGwVals, Matrix.cons_val]
    linear_combination pl1 4 * pl1_inv

theorem prE1_h2 (k : Fin 5) :
    IsLocalization.Away.lift prB1 (g := prF1.toRingHom) prF1_unit (prGw (resX k)) = rlw k := by
  have hl : ∀ x, IsLocalization.Away.lift prB1 (g := prF1.toRingHom) prF1_unit
      (algebraMap _ PRU1 x) = prF1 x := fun x => IsLocalization.Away.lift_eq _ _ x
  have hinv : IsLocalization.Away.lift prB1 (g := prF1.toRingHom) prF1_unit pinv1 = rlw 4 :=
    lift_invSelf_eq _ _ _ _ (by
      change prF1 (ssX 2) * rlw 4 = 1
      rw [prF1_X]; simp only [prF1Vals, Matrix.cons_val]; rw [mul_comm]; exact rlw_inv)
  rw [prGw_X]
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  · simp only [prGwVals, Matrix.cons_val]; rw [hl, prF1_X]; rfl
  · simp only [prGwVals, Matrix.cons_val]
    rw [map_mul, hl, hl, prF1_X, prF1_X]
    simp only [prF1Vals, Matrix.cons_val]
    linear_combination rlw 1 * rlw_inv
  · simp only [prGwVals, Matrix.cons_val]
    rw [map_mul, hl, hl, prF1_X, prF1_X]
    simp only [prF1Vals, Matrix.cons_val]
    linear_combination rlw 2 * rlw_inv
  · simp only [prGwVals, Matrix.cons_val]; rw [hl, prF1_X]; rfl
  · simp only [prGwVals, Matrix.cons_val]; exact hinv

theorem prE4_h1 (k : Fin 5) :
    IsLocalization.Away.lift prHs (g := prGs.toRingHom) prGs_unit (prF4 (ssX k)) = pl4 k := by
  have hl : ∀ x, IsLocalization.Away.lift prHs (g := prGs.toRingHom) prGs_unit
      (algebraMap _ PRRs x) = prGs x := fun x => IsLocalization.Away.lift_eq _ _ x
  have hinv : IsLocalization.Away.lift prHs (g := prGs.toRingHom) prGs_unit rinvs = pl4 1 :=
    lift_invSelf_eq _ _ _ _ (by
      change prGs (resX 4) * pl4 1 = 1
      rw [prGs_X]; simp only [prGsVals, Matrix.cons_val]; rw [mul_comm]; exact pl4_inv)
  rw [prF4_X]
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  · simp only [prF4Vals, Matrix.cons_val]; rw [hl, prGs_X]; rfl
  · simp only [prF4Vals, Matrix.cons_val]; exact hinv
  · simp only [prF4Vals, Matrix.cons_val]
    rw [map_mul, hl, hl, prGs_X, prGs_X]
    simp only [prGsVals, Matrix.cons_val]
    linear_combination pl4 2 * pl4_inv
  · simp only [prF4Vals, Matrix.cons_val]; rw [hl, prGs_X]; rfl
  · simp only [prF4Vals, Matrix.cons_val]
    rw [map_mul, hl, hl, prGs_X, prGs_X]
    simp only [prGsVals, Matrix.cons_val]
    linear_combination pl4 4 * pl4_inv

theorem prE4_h2 (k : Fin 5) :
    IsLocalization.Away.lift prB4 (g := prF4.toRingHom) prF4_unit (prGs (resX k)) = rls k := by
  have hl : ∀ x, IsLocalization.Away.lift prB4 (g := prF4.toRingHom) prF4_unit
      (algebraMap _ PRU4 x) = prF4 x := fun x => IsLocalization.Away.lift_eq _ _ x
  have hinv : IsLocalization.Away.lift prB4 (g := prF4.toRingHom) prF4_unit pinv4 = rls 4 :=
    lift_invSelf_eq _ _ _ _ (by
      change prF4 (ssX 1) * rls 4 = 1
      rw [prF4_X]; simp only [prF4Vals, Matrix.cons_val]; rw [mul_comm]; exact rls_inv)
  rw [prGs_X]
  rcases (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k with
    rfl | rfl | rfl | rfl | rfl
  · simp only [prGsVals, Matrix.cons_val]; rw [hl, prF4_X]; rfl
  · simp only [prGsVals, Matrix.cons_val]
    rw [map_mul, hl, hl, prF4_X, prF4_X]
    simp only [prF4Vals, Matrix.cons_val]
    linear_combination rls 1 * rls_inv
  · simp only [prGsVals, Matrix.cons_val]; rw [hl, prF4_X]; rfl
  · simp only [prGsVals, Matrix.cons_val]
    rw [map_mul, hl, hl, prF4_X, prF4_X]
    simp only [prF4Vals, Matrix.cons_val]
    linear_combination rls 3 * rls_inv
  · simp only [prGsVals, Matrix.cons_val]; exact hinv

/-- **The first chart comparison** `U1[1/b] ≃ R_w[1/h₂]` (mutually inverse explicit maps). -/
def bZeroPRE1 : PRU1 ≃+* PRRw :=
  mvAwayEquiv prB1 prHw prF1 prGw prF1_unit prGw_unit prE1_h1 prE1_h2

/-- **The second chart comparison** `U4[1/b] ≃ R_s[1/h₂]`. -/
def bZeroPRE4 : PRU4 ≃+* PRRs :=
  mvAwayEquiv prB4 prHs prF4 prGs prF4_unit prGs_unit prE4_h1 prE4_h2

theorem bZeroPRE1_algebraMap (x : BZeroSSChartRing .u1) : bZeroPRE1 (algebraMap _ _ x) = prF1 x :=
  mvAwayEquiv_algebraMap _ _ _ _ _ _ _ _ x

theorem bZeroPRE1_symm_algebraMap (x : BZeroResChartRing .w) :
    bZeroPRE1.symm (algebraMap _ _ x) = prGw x :=
  mvAwayEquiv_symm_algebraMap _ _ _ _ _ _ _ _ x

theorem bZeroPRE4_algebraMap (x : BZeroSSChartRing .u4) : bZeroPRE4 (algebraMap _ _ x) = prF4 x :=
  mvAwayEquiv_algebraMap _ _ _ _ _ _ _ _ x

theorem bZeroPRE4_symm_algebraMap (x : BZeroResChartRing .s) :
    bZeroPRE4.symm (algebraMap _ _ x) = prGs x :=
  mvAwayEquiv_symm_algebraMap _ _ _ _ _ _ _ _ x

/-- **Every-coordinate identities of the first comparison** (both directions). -/
theorem bZeroPRE1_coords :
    (fun k => bZeroPRE1 (pl1 k)) = ![rlw 0, rlw 2 * rlw 4, rinvw, rlw 3, rlw 1 * rlw 4] ∧
    (fun k => bZeroPRE1.symm (rlw k)) = ![pl1 0, pl1 4 * pl1 2, pl1 1 * pl1 2, pl1 3, pinv1] := by
  constructor <;> funext k
  · rw [bZeroPRE1_algebraMap, prF1_X]; rfl
  · rw [bZeroPRE1_symm_algebraMap, prGw_X]; rfl

/-- **Every-coordinate identities of the second comparison** (both directions). -/
theorem bZeroPRE4_coords :
    (fun k => bZeroPRE4 (pl4 k)) = ![rls 0, rinvs, rls 3 * rls 4, rls 2, rls 1 * rls 4] ∧
    (fun k => bZeroPRE4.symm (rls k)) = ![pl4 0, pl4 4 * pl4 1, pl4 3, pl4 1 * pl4 2, pinv4] := by
  constructor <;> funext k
  · rw [bZeroPRE4_algebraMap, prF4_X]; rfl
  · rw [bZeroPRE4_symm_algebraMap, prGs_X]; rfl

/-- The slopes are reciprocal: `b · h₂ = 1` on both comparisons. -/
theorem bZeroPR_slopes_reciprocal :
    bZeroPRE1 (pl1 2) * rlw 4 = 1 ∧ bZeroPRE4 (pl4 1) * rls 4 = 1 := by
  constructor
  · rw [bZeroPRE1_algebraMap, prF1_X]; simp only [prF1Vals, Matrix.cons_val]
    rw [mul_comm]; exact rlw_inv
  · rw [bZeroPRE4_algebraMap, prF4_X]; simp only [prF4Vals, Matrix.cons_val]
    rw [mul_comm]; exact rls_inv

end
end E11Paper1

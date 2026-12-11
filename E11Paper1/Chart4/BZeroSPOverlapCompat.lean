module

public import E11Paper1.Chart4.BZeroSPOverlapQuad

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, part 2: compatibility of the chart maps with the quadratic overlap

* naturality of the raw overlap substitutions (`spoRawPtoS_comp`, `spoRawStoP_comp`) and the
  fact that they are mutually inverse at the raw level (`spoRawPtoS_StoP`, `spoRawStoP_PtoS`);
* `λ^S_p : T_S[1/k] → U_S[1/a]` and `λ^P_p : T_P[1/h] → U_P[1/h]`, the localized ACTUAL chart maps;
* **`spoLamS_theta`**: `λ^S_p ∘ Θ = F_p ∘ (T_P → U_P)` and **`spoLamP_theta'`**:
  `λ^P_p ∘ Θ' = G_p ∘ (T_S → U_S)`: the chart comparisons are the base change of the ORIGINAL raw
  reciprocal overlap `bZeroSPEquiv` (every original coordinate, the original `t`, and `s`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Naturality and mutual inverseness of the raw substitutions -/

theorem spoRawPtoS_comp {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (ψ : T →ₐ[ℂ] T') (σ : SPORawS →ₐ[ℂ] T) (i : T) (hi : σ (chartX 5) * i = 1) (j : T')
    (hj : ψ (σ (chartX 5)) * j = 1) :
    ψ.comp (spoRawPtoS σ i hi) = spoRawPtoS (ψ.comp σ) j hj := by
  have hij : ψ i = j := by
    have h2 : ψ i * ψ (σ (chartX 5)) = 1 := by rw [mul_comm, ← map_mul, hi, map_one]
    exact left_inv_eq_right_inv h2 hj
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  erw [show Ideal.Quotient.mk _ (X k) = (chartX k : SPORawP) from rfl, spoRawPtoS_X, spoRawPtoS_X]
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [spoPtoSVals, hij]

theorem spoRawStoP_comp {T T' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T']
    (ψ : T →ₐ[ℂ] T') (σ : SPORawP →ₐ[ℂ] T) (i : T) (hi : σ (chartX 5) * i = 1) (j : T')
    (hj : ψ (σ (chartX 5)) * j = 1) :
    ψ.comp (spoRawStoP σ i hi) = spoRawStoP (ψ.comp σ) j hj := by
  have hij : ψ i = j := by
    have h2 : ψ i * ψ (σ (chartX 5)) = 1 := by rw [mul_comm, ← map_mul, hi, map_one]
    exact left_inv_eq_right_inv h2 hj
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  erw [show Ideal.Quotient.mk _ (X k) = (chartX k : SPORawS) from rfl, spoRawStoP_X, spoRawStoP_X]
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [spoStoPVals, hij]

theorem spoRawStoP_k {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) : spoRawStoP σ i hi (chartX 5) * σ (chartX 5) = 1 := by
  rw [spoRawStoP_X]; simp only [spoStoPVals, Matrix.cons_val]; rw [mul_comm]; exact hi

theorem spoRawPtoS_h {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) : spoRawPtoS σ i hi (chartX 5) * σ (chartX 5) = 1 := by
  rw [spoRawPtoS_X]; simp only [spoPtoSVals, Matrix.cons_val]; rw [mul_comm]; exact hi

/-- The raw substitutions are mutually inverse (`P → S → P`). -/
theorem spoRawPtoS_StoP {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) :
    spoRawPtoS (spoRawStoP σ i hi) (σ (chartX 5)) (spoRawStoP_k σ i hi) = σ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  show (spoRawPtoS (spoRawStoP σ i hi) (σ (chartX 5)) (spoRawStoP_k σ i hi)) (chartX k) =
    σ (chartX k)
  rw [spoRawPtoS_X]
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [spoPtoSVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    spoRawStoP_X, spoStoPVals]
  linear_combination σ (chartX 1) * hi

/-- The raw substitutions are mutually inverse (`S → P → S`). -/
theorem spoRawStoP_PtoS {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) :
    spoRawStoP (spoRawPtoS σ i hi) (σ (chartX 5)) (spoRawPtoS_h σ i hi) = σ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  show (spoRawStoP (spoRawPtoS σ i hi) (σ (chartX 5)) (spoRawPtoS_h σ i hi)) (chartX k) =
    σ (chartX k)
  rw [spoRawStoP_X]
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [spoStoPVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    spoRawPtoS_X, spoPtoSVals]
  linear_combination σ (chartX 1) * hi

/-! ## The substitution equivalence on coordinates -/

theorem bZeroQuadSubstEquiv_of_chartX (rels : Fin 2 → BZeroIncidenceAmbient) (k : Fin 6) :
    bZeroQuadSubstEquiv rels (AdjoinRoot.of _ (chartX k)) =
      if k = 4 then (chartX 4) ^ 2 else chartX k := by
  rw [show (chartX k : BZeroRawChartRing rels) = Ideal.Quotient.mk _ (X k) from rfl,
    bZeroQuadSubstEquiv_of]
  by_cases hk : k = 4
  · subst hk; simp [BZeroSaturationTask.substVar]
  · simp [BZeroSaturationTask.substVar, hk]

/-- The actual sparse quadratic chart map on the original coordinates. -/
theorem spFromQuad_of' (c : BZeroSpChart) (k : Fin 6) :
    bZeroSpFromQuad c (AdjoinRoot.of _ (chartX k)) =
      if k = 4 then bZeroSpFromSubst c (chartX 4) ^ 2 else bZeroSpFromSubst c (chartX k) := by
  rw [bZeroSpFromQuad_of, bZeroSpFromSubst_X, bZeroSpFromSubst_X]
  split_ifs <;> simp

/-- The actual second-slope quadratic chart map on the original coordinates. -/
theorem ssFromQuad_of' (c : BZeroSSChart) (k : Fin 6) :
    bZeroSSFromQuad c (AdjoinRoot.of _ (chartX k)) =
      if k = 4 then bZeroSSFromSubst c (chartX 4) ^ 2 else bZeroSSFromSubst c (chartX k) := by
  change bZeroSSFromSubst c (bZeroQuadSubstEquiv _ (AdjoinRoot.of _ (chartX k))) = _
  rw [bZeroQuadSubstEquiv_of_chartX]
  split_ifs <;> simp

theorem spFromQuad_root' (c : BZeroSpChart) :
    bZeroSpFromQuad c (AdjoinRoot.root _) = bZeroSpFromSubst c (chartX 4) := by
  simp only [bZeroSpFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  erw [show bZeroSparseSubstEquiv (AdjoinRoot.root _) = chartX 4 from
    bZeroQuadSubstEquiv_root _]

theorem ssFromQuad_root' (c : BZeroSSChart) :
    bZeroSSFromQuad c (AdjoinRoot.root _) = bZeroSSFromSubst c (chartX 4) := by
  simp only [bZeroSSFromQuad, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
  erw [show bZeroSecondSlopeSubstEquiv (AdjoinRoot.root _) = chartX 4 from
    bZeroQuadSubstEquiv_root _]

/-! ## The localized chart maps `λ` -/

theorem spoLamS_k (p : BZeroSPPiece) :
    ((IsScalarTower.toAlgHom ℂ (BZeroSpChartRing (spoS p)) (SPOS p)).comp
      (bZeroSpFromQuad (spoS p))) spQk = spoSigS p (chartX 5) := by
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [spFromQuad_of', if_neg (by decide)]
  rfl

theorem spoLamP_h (p : BZeroSPPiece) :
    ((IsScalarTower.toAlgHom ℂ (BZeroSSChartRing (spoP p)) (SPOP p)).comp
      (bZeroSSFromQuad (spoP p))) spQh = spoSigP p (chartX 5) := by
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [ssFromQuad_of', if_neg (by decide)]
  rfl

theorem spoLamS_unit (p : BZeroSPPiece) : ∀ y : Submonoid.powers spQk,
    IsUnit (((IsScalarTower.toAlgHom ℂ (BZeroSpChartRing (spoS p)) (SPOS p)).comp
      (bZeroSpFromQuad (spoS p))) y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  apply IsUnit.pow
  rw [spoLamS_k]
  exact ⟨⟨_, _, spoSigS_k p, by rw [mul_comm]; exact spoSigS_k p⟩, rfl⟩

theorem spoLamP_unit (p : BZeroSPPiece) : ∀ y : Submonoid.powers spQh,
    IsUnit (((IsScalarTower.toAlgHom ℂ (BZeroSSChartRing (spoP p)) (SPOP p)).comp
      (bZeroSSFromQuad (spoP p))) y) := by
  rintro ⟨_, n, rfl⟩
  rw [map_pow]
  apply IsUnit.pow
  rw [spoLamP_h]
  exact ⟨⟨_, _, spoSigP_h p, by rw [mul_comm]; exact spoSigP_h p⟩, rfl⟩

/-- `λ^S_p : T_S[1/k] → U_S[1/a]` (the localized actual chart map). -/
def spoLamS (p : BZeroSPPiece) : SPQuadSLoc →ₐ[ℂ] SPOS p :=
  IsLocalization.liftAlgHom (spoLamS_unit p)

/-- `λ^P_p : T_P[1/h] → U_P[1/h]`. -/
def spoLamP (p : BZeroSPPiece) : SPQuadPLoc →ₐ[ℂ] SPOP p :=
  IsLocalization.liftAlgHom (spoLamP_unit p)

theorem spoLamS_algebraMap (p : BZeroSPPiece) (x : SPQuadS) :
    spoLamS p (algebraMap _ _ x) = algebraMap _ (SPOS p) (bZeroSpFromQuad (spoS p) x) :=
  IsLocalization.lift_eq _ _

theorem spoLamP_algebraMap (p : BZeroSPPiece) (x : SPQuadP) :
    spoLamP p (algebraMap _ _ x) = algebraMap _ (SPOP p) (bZeroSSFromQuad (spoP p) x) :=
  IsLocalization.lift_eq _ _

theorem spoLamS_of (p : BZeroSPPiece) (k : Fin 6) :
    spoLamS p (algebraMap _ _ (AdjoinRoot.of _ (chartX k) : SPQuadS)) =
      if k = 4 then spoSigS p (chartX 4) ^ 2 else spoSigS p (chartX k) := by
  rw [spoLamS_algebraMap, spFromQuad_of']
  split_ifs <;> simp [spoSigS]

theorem spoLamP_of (p : BZeroSPPiece) (k : Fin 6) :
    spoLamP p (algebraMap _ _ (AdjoinRoot.of _ (chartX k) : SPQuadP)) =
      if k = 4 then spoSigP p (chartX 4) ^ 2 else spoSigP p (chartX k) := by
  rw [spoLamP_algebraMap, ssFromQuad_of']
  split_ifs <;> simp [spoSigP]

theorem spoLamS_root (p : BZeroSPPiece) :
    spoLamS p (algebraMap _ _ (AdjoinRoot.root _ : SPQuadS)) = spoSigS p (chartX 4) := by
  rw [spoLamS_algebraMap, spFromQuad_root']; rfl

theorem spoLamP_root (p : BZeroSPPiece) :
    spoLamP p (algebraMap _ _ (AdjoinRoot.root _ : SPQuadP)) = spoSigP p (chartX 4) := by
  rw [spoLamP_algebraMap, ssFromQuad_root']; rfl

theorem spoLamS_psi (p : BZeroSPPiece) (j : Fin 6) :
    spoLamS p (spPsiS (locX bZeroSk j)) =
      if j = 4 then spoSigS p (chartX 4) ^ 2 else spoSigS p (chartX j) := by
  rw [spPsiS_algebraMap, spOfS_apply]; exact spoLamS_of p j

theorem spoLamP_psi (p : BZeroSPPiece) (j : Fin 6) :
    spoLamP p (spPsiP (locX bZeroPh j)) =
      if j = 4 then spoSigP p (chartX 4) ^ 2 else spoSigP p (chartX j) := by
  rw [spPsiP_algebraMap, spOfP_apply]; exact spoLamP_of p j

theorem spoLamS_psi_inv (p : BZeroSPPiece) : spoLamS p (spPsiS (locInv bZeroSk)) = spoAinv p := by
  have h1 : spoLamS p (spPsiS (locInv bZeroSk)) * spoSigS p (chartX 5) = 1 := by
    have := spoLamS_psi p 5
    simp only [show (5 : Fin 6) ≠ 4 by decide, if_false] at this
    rw [← this, ← map_mul, ← map_mul, mul_comm]
    erw [locX_mul_locInv (J := Ideal.span (Set.range (bZeroIncidenceRelations .sparse))) 5]
    exact (congrArg (spoLamS p) (map_one spPsiS)).trans (map_one (spoLamS p))
  exact left_inv_eq_right_inv h1 (spoSigS_k p)

theorem spoLamP_psi_inv (p : BZeroSPPiece) : spoLamP p (spPsiP (locInv bZeroPh)) = spoHinv p := by
  have h1 : spoLamP p (spPsiP (locInv bZeroPh)) * spoSigP p (chartX 5) = 1 := by
    have := spoLamP_psi p 5
    simp only [show (5 : Fin 6) ≠ 4 by decide, if_false] at this
    rw [← this, ← map_mul, ← map_mul, mul_comm]
    erw [locX_mul_locInv (J := Ideal.span (Set.range (bZeroSecondRelations .slope))) 5]
    rw [map_one, map_one]
  exact left_inv_eq_right_inv h1 (spoSigP_h p)

/-! ## The chart comparisons are the base change of the raw reciprocal overlap -/

theorem spoF_fromQuad_of (p : BZeroSPPiece) (k : Fin 6) :
    spoF p (bZeroSSFromQuad (spoP p) (AdjoinRoot.of _ (chartX k))) =
      if k = 4 then spoRawPS p (chartX 4) ^ 2 else spoRawPS p (chartX k) := by
  rw [ssFromQuad_of', ← spoF_fromSubst]
  split_ifs <;> simp

theorem spoG_fromQuad_of (p : BZeroSPPiece) (k : Fin 6) :
    spoG p (bZeroSpFromQuad (spoS p) (AdjoinRoot.of _ (chartX k))) =
      if k = 4 then spoRawSP p (chartX 4) ^ 2 else spoRawSP p (chartX k) := by
  rw [spFromQuad_of', ← spoG_fromSubst]
  split_ifs <;> simp

/-- **`λ^S_p ∘ Θ = F_p ∘ (T_P → U_P)`.** -/
theorem spoLamS_theta (p : BZeroSPPiece) :
    (spoLamS p).comp spoTheta = (spoF p).comp (bZeroSSFromQuad (spoP p)) := by
  apply rawQuad_algHom_ext
  · intro k
    simp only [AlgHom.comp_apply]
    rw [spoF_fromQuad_of]
    erw [spoTheta_of, bZeroPtoSk_X]
    rw [spoRawPS, spoRawPtoS_X]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [bZeroPtoSkVals, Matrix.cons_val]; rw [spoLamS_psi]; simp [spoPtoSVals, spoRawPtoS_X]
    · simp only [bZeroPtoSkVals, Matrix.cons_val, map_mul]; rw [spoLamS_psi, spoLamS_psi]
      simp [spoPtoSVals, spoRawPtoS_X]
    · simp only [bZeroPtoSkVals, Matrix.cons_val]; rw [spoLamS_psi]; simp [spoPtoSVals, spoRawPtoS_X]
    · simp only [bZeroPtoSkVals, Matrix.cons_val]; rw [spoLamS_psi]; simp [spoPtoSVals, spoRawPtoS_X]
    · simp only [bZeroPtoSkVals, Matrix.cons_val]; rw [spoLamS_psi]
      simp [spoPtoSVals, spoRawPtoS_X]
    · simp only [bZeroPtoSkVals, Matrix.cons_val]; rw [spoLamS_psi_inv]; simp [spoPtoSVals, spoRawPtoS_X]
  · simp only [AlgHom.comp_apply, spoTheta_root_eq, spoLamS_root]
    rw [ssFromQuad_root', ← AlgHom.comp_apply, spoF_fromSubst, spoRawPS, spoRawPtoS_X]
    simp [spoPtoSVals, spoRawPtoS_X]

/-- **`λ^P_p ∘ Θ' = G_p ∘ (T_S → U_S)`.** -/
theorem spoLamP_theta' (p : BZeroSPPiece) :
    (spoLamP p).comp spoTheta' = (spoG p).comp (bZeroSpFromQuad (spoS p)) := by
  apply rawQuad_algHom_ext
  · intro k
    simp only [AlgHom.comp_apply]
    rw [spoG_fromQuad_of]
    erw [spoTheta'_of, bZeroStoPh_X]
    rw [spoRawSP, spoRawStoP_X]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [bZeroStoPhVals, Matrix.cons_val]; rw [spoLamP_psi]; simp [spoStoPVals, spoRawStoP_X]
    · simp only [bZeroStoPhVals, Matrix.cons_val, map_mul]; rw [spoLamP_psi, spoLamP_psi]
      simp [spoStoPVals, spoRawStoP_X]
    · simp only [bZeroStoPhVals, Matrix.cons_val]; rw [spoLamP_psi]; simp [spoStoPVals, spoRawStoP_X]
    · simp only [bZeroStoPhVals, Matrix.cons_val]; rw [spoLamP_psi]; simp [spoStoPVals, spoRawStoP_X]
    · simp only [bZeroStoPhVals, Matrix.cons_val]; rw [spoLamP_psi]
      simp [spoStoPVals, spoRawStoP_X]
    · simp only [bZeroStoPhVals, Matrix.cons_val]; rw [spoLamP_psi_inv]; simp [spoStoPVals, spoRawStoP_X]
  · simp only [AlgHom.comp_apply, spoTheta'_root_eq, spoLamP_root]
    rw [spFromQuad_root', ← AlgHom.comp_apply, spoG_fromSubst, spoRawSP, spoRawStoP_X]
    simp [spoStoPVals, spoRawStoP_X]

end
end E11Paper1.Chart4

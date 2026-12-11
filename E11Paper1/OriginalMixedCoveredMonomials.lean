module

public import E11Paper1.OriginalMixedCoveredUnits

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace OriginalMixedCoveredMonomials
open OriginalExceptionalFaceLattice (exceptionalDual faceEquiv faceRingIso faceSchemeIso exceptionalRay)
open OriginalExceptionalActualFace (NormalizedCoveredFace globalFaceEquiv actualSchemeIso actualRingIso boundaryFace atlasIndex)
open OriginalExceptionalActualCartierUnit (gammaUnit restrictedCharacter restrictedCharacter_value)
open OriginalExceptionalCoefficientPullback (rawProjection)
open OriginalExceptionalActualDescent (coverProjection)
open OriginalExceptionalActualCommonBase (commonCoverProjection U0)
open OriginalMixedActualBranch (eval eval_spec chartMap eval_chart_single)
open OriginalMixedSignedCharacters (gammaCharacter rootPower power_global rawCharacter unit_character)
open OriginalMixedFaceCharacters (corrected gamma_zero)
open OriginalCrossedSmoothAmbientBranches (L localExponent selected unitCharacter)
open OriginalSmoothFaceNormalization (D delta)

def gammaExponent (k f : Fin 4) : ℤ →+ exceptionalDual k f where
  toFun p := ⟨p • gammaCharacter k, fun l => by
    have h : spPair (p • gammaCharacter k) (exceptionalRay k f l) =
        p * spPair (gammaCharacter k) (exceptionalRay k f l) := by
      simp only [spPair, Pi.smul_apply, zsmul_eq_mul, mul_assoc, Finset.mul_sum]
      rfl
    rw [h, gamma_zero, mul_zero]⟩
  map_zero' := Subtype.ext (zero_smul _ _)
  map_add' p q := Subtype.ext (add_smul p q _)

private def gammaPowers (k f : Fin 4) :
    Multiplicative ℤ →* (OriginalExceptionalActualCartierUnit.FaceRing k f)ˣ where
  toFun p :=
    { val := AddMonoidAlgebra.single (gammaExponent k f p.toAdd) 1
      inv := AddMonoidAlgebra.single (gammaExponent k f (-p.toAdd)) 1
      val_inv := by rw [AddMonoidAlgebra.single_mul_single, ← map_add, add_neg_cancel, map_zero,
        mul_one, AddMonoidAlgebra.one_def]
      inv_val := by rw [AddMonoidAlgebra.single_mul_single, ← map_add, neg_add_cancel, map_zero,
        mul_one, AddMonoidAlgebra.one_def] }
  map_one' := by
    apply Units.ext
    change AddMonoidAlgebra.single (gammaExponent k f 0) (1 : ℂ) = 1
    rw [map_zero, AddMonoidAlgebra.one_def]
  map_mul' p q := by
    apply Units.ext
    change AddMonoidAlgebra.single (gammaExponent k f (p.toAdd + q.toAdd)) (1 : ℂ) =
      AddMonoidAlgebra.single (gammaExponent k f p.toAdd) 1 *
        AddMonoidAlgebra.single (gammaExponent k f q.toAdd) 1
    rw [map_add, AddMonoidAlgebra.single_mul_single, mul_one]

theorem gamma_power (k f : Fin 4) (p : ℤ) :
    ((gammaUnit k f ^ p : (OriginalExceptionalActualCartierUnit.FaceRing k f)ˣ) :
      OriginalExceptionalActualCartierUnit.FaceRing k f) =
      AddMonoidAlgebra.single (gammaExponent k f p) 1 := by
  have h : gammaPowers k f (Multiplicative.ofAdd (1 : ℤ)) = gammaUnit k f := by
    apply Units.ext
    change AddMonoidAlgebra.single (gammaExponent k f 1) (1 : ℂ) =
      AddMonoidAlgebra.single (restrictedCharacter k f (originalPencilDualGenerator 0 k)) 1
    congr 1
    apply Subtype.ext
    change (1 : ℤ) • gammaCharacter k = (restrictedCharacter k f _).val
    rw [one_smul, restrictedCharacter_value, OriginalExceptionalFaceCoefficients.actualCharacter_value]
    rfl
  have hp : (Multiplicative.ofAdd (1 : ℤ)) ^ p = Multiplicative.ofAdd p := by
    change p • (1 : ℤ) = p
    simp
  rw [← h, ← map_zpow, hp]
  rfl

theorem raw_single {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f)
    (m : OriginalExceptionalFaceLattice.sparseDual f) (c : ℂ) :
    eval (u ≫ rawProjection k f ≫ (faceSchemeIso k f).inv) (AddMonoidAlgebra.single m c) =
      eval (u ≫ rawProjection k f) (AddMonoidAlgebra.single ((faceEquiv k f).symm m) c) := by
  change eval (u ≫ rawProjection k f ≫ Spec.map
    (CommRingCat.ofHom (faceRingIso k f).symm.toRingHom)) (AddMonoidAlgebra.single m c) = _
  rw [← Category.assoc, eval_spec, RingHom.comp_apply]
  exact congrArg (eval (u ≫ rawProjection k f))
    (AddMonoidAlgebra.domCongr_single (R := ℂ) (faceEquiv k f).symm m c)

def rootUnit {X : Scheme} (v : X ⟶ Spec (CommRingCat.of U0)) : (Γ(X, ⊤))ˣ :=
  (quadraticUnitCoverRootUnit (originalPencilQuadraticUnit 0)).map (eval v).toMonoidHom

/-- Actual signed monomials absorb the Cartier power into the raw exponent.
The remaining unit comes from the original quadratic cover. -/
theorem normal_form {X : Scheme} (k f : Fin 4) (u : X ⟶ NormalizedCoveredFace k f)
    (m : UniversalSectorFan.Cone (selected f)) (c : ℂ) :
    eval (u ≫ chartMap k f)
      (AddMonoidAlgebra.single m (c * ↑((-1 : ℂˣ) ^ m.val 4))) =
      eval (u ≫ rawProjection k f) (AddMonoidAlgebra.single (corrected k f m) c) *
        ↑(rootUnit (u ≫ coverProjection k f) ^ rootPower m.val) := by
  let β := eval (u ≫ commonCoverProjection k f)
  let α := eval (u ≫ rawProjection k f)
  let q : (D k)ˣ := -1
  let s := m.val 4
  let p := rootPower m.val
  have hd : (delta k).map β.toMonoidHom =
      (gammaUnit k f).map α.toMonoidHom * rootUnit (u ≫ coverProjection k f) := by
    apply Units.ext
    exact OriginalMixedCoveredUnits.delta_eval k f u
  have hq : Units.map (algebraMap ℂ (D k)).toMonoidHom (-1 : ℂˣ) = q := by
    apply Units.ext
    change algebraMap ℂ (D k) (-1) = -1
    rw [map_neg, map_one]
  have hs : q ^ s * q ^ s = 1 := by
    rw [← zpow_add, show s + s = 2 * s by ring, zpow_mul, zpow_ofNat]
    simp [q, pow_two]
  have hsign : algebraMap ℂ (D k) (↑((-1 : ℂˣ) ^ s) : ℂ) = (↑(q ^ s) : D k) := by
    have hh := map_zpow (Units.map (algebraMap ℂ (D k)).toMonoidHom) (-1 : ℂˣ) s
    rw [hq] at hh
    exact congrArg (fun v : (D k)ˣ => (v : D k)) hh
  have hc : algebraMap ℂ (D k) (c * ↑((-1 : ℂˣ) ^ s)) *
      ↑(unitCharacter k (Multiplicative.ofAdd m.val)) =
      algebraMap ℂ (D k) c * ↑(delta k ^ p) := by
    rw [map_mul, hsign, unit_character]
    change (algebraMap ℂ (D k) c * ↑(q ^ s)) * ↑(q ^ s * delta k ^ p) = _
    rw [mul_assoc, ← Units.val_mul, ← mul_assoc (q ^ s), hs, one_mul]
  have hscalar : β (algebraMap ℂ (D k) c) = α (AddMonoidAlgebra.single 0 c) := by
    change eval (u ≫ commonCoverProjection k f) (algebraMap ℂ (D k) c) =
      eval (u ≫ rawProjection k f) (AddMonoidAlgebra.single 0 c)
    have he : OriginalSmoothNormalizedCoefficientPullback.coefficient k f (algebraMap ℂ (D k) c) =
        OriginalSmoothNormalizedCoefficientPullback.fromRaw k f (AddMonoidAlgebra.single 0 c) := by
      exact (MonoidPolynomialCoefficientBaseChange.fromSource_single
        (K := ℂ) (R := D k) (OriginalSmoothNormalizedCoefficientPullback.generators f)
        (OriginalSmoothActualCoefficientBase.polynomialHom k) 0 c).symm
    have hc' := OriginalExceptionalSmoothCoveredComparison.intrinsicComparison_coefficient k f
    have hr' := OriginalExceptionalSmoothCoveredComparison.intrinsicComparison_raw k f
    rw [← hc', ← Category.assoc, eval_spec, RingHom.comp_apply, he, ← RingHom.comp_apply,
      ← eval_spec, Category.assoc, hr', raw_single, map_zero]
  rw [eval_chart_single, hc, raw_single, map_mul]
  change (β (algebraMap ℂ (D k) c) * β ↑(delta k ^ p)) *
    α (AddMonoidAlgebra.single ((faceEquiv k f).symm (localExponent f m)) 1) = _
  have hp : β (↑(delta k ^ p) : D k) =
      α (AddMonoidAlgebra.single (gammaExponent k f p) 1) *
        ↑(rootUnit (u ≫ coverProjection k f) ^ p) := by
    have h := congrArg (fun v : (Γ(X, ⊤))ˣ => (↑(v ^ p) : Γ(X, ⊤))) hd
    rw [mul_zpow, ← map_zpow, ← map_zpow, Units.val_mul] at h
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, gamma_power] using h
  rw [hscalar, hp]
  let e := (faceEquiv k f).symm (localExponent f m)
  have hchar : (0 + gammaExponent k f p) + e = corrected k f m := by
    apply Subtype.ext
    change (0 + p • gammaCharacter k) + e.val = rawCharacter k m.val
    rw [zero_add, add_comm]
    rfl
  change (α (AddMonoidAlgebra.single 0 c) * (α (AddMonoidAlgebra.single (gammaExponent k f p) 1) *
    ↑(rootUnit (u ≫ coverProjection k f) ^ p))) * α (AddMonoidAlgebra.single e 1) = _
  calc
    _ = (α (AddMonoidAlgebra.single 0 c) * α (AddMonoidAlgebra.single (gammaExponent k f p) 1) *
          α (AddMonoidAlgebra.single e 1)) * ↑(rootUnit (u ≫ coverProjection k f) ^ p) := by ac_rfl
    _ = _ := by
      rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        mul_one, mul_one, hchar]

end OriginalMixedCoveredMonomials
end
end E11Paper1




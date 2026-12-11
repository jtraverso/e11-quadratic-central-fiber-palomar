module

public import E11Paper1.OriginalCrossedSmoothAmbientBranches

@[expose] public section

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace OriginalMixedSignedCharacters
open OriginalCrossedSmoothAmbientBranches (L exponent unitCharacter unitCharacter_apply)
open OriginalSmoothFaceNormalization (D delta bUnit scale delta_square rightUnit_map)
open OriginalExceptionalFaceLattice (exceptionalCoefficientMatrix sparseCoefficientMatrix
  original_coefficient_matrix height_character cartier_character)

def rootPower : L →+ ℤ where
  toFun m := m 3 - 2 * m 4
  map_zero' := by simp
  map_add' m n := by simp [Pi.add_apply]; ring

theorem unit_character (k : Fin 4) (m : L) :
    unitCharacter k (Multiplicative.ofAdd m) =
      (-1 : (D k)ˣ) ^ m 4 * delta k ^ rootPower m := by
  let q : (D k)ˣ := -1
  have hδ : delta k ^ (2 : ℕ) = -(bUnit k)⁻¹ := (delta_square k).trans (rightUnit_map k)
  have hb : bUnit k = q * delta k ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat, hδ,
      inv_neg, inv_inv]
    simp [q]
  have hq : q ^ (2 : ℤ) = 1 := by simp [q, zpow_ofNat, pow_two]
  have hs : scale k (exponent m) = q ^ (3 * m 0 + 2 * m 3) * delta k ^ (-(2 * m 0 + m 3)) := by
    change q ^ (m 0 + m 3) * (-(delta k)⁻¹) ^ (2 * m 0 + m 3) = _
    rw [show -(delta k)⁻¹ = q * (delta k)⁻¹ by simp [q], mul_zpow, inv_zpow,
      ← zpow_neg, ← mul_assoc, ← zpow_add]
    congr 2
    ring
  rw [unitCharacter_apply, hb, hs, mul_zpow, ← zpow_mul, mul_inv_rev, ← zpow_neg, ← zpow_neg]
  calc
    (q ^ (m 0 + m 4) * delta k ^ (-2 * (m 0 + m 4))) *
        (delta k ^ (- -(2 * m 0 + m 3)) * q ^ (-(3 * m 0 + 2 * m 3))) =
      (q ^ (m 0 + m 4) * q ^ (-(3 * m 0 + 2 * m 3))) *
        (delta k ^ (-2 * (m 0 + m 4)) * delta k ^ (- -(2 * m 0 + m 3))) := by ac_rfl
    _ = q ^ m 4 * delta k ^ rootPower m := by
      rw [← zpow_add, ← zpow_add, show m 0 + m 4 + -(3 * m 0 + 2 * m 3) =
        m 4 + 2 * (-(m 0 + m 3)) by ring, zpow_add, zpow_mul, hq, one_zpow, mul_one]
      congr 2
      change -2 * (m 0 + m 4) + - -(2 * m 0 + m 3) = m 3 - 2 * m 4
      ring

def gammaCharacter (k : Fin 4) : Fin 4 → ℤ :=
  exceptionalCoefficientMatrix.mulVec (originalPencilDualGenerator 0 k).val

def rawCharacter (k : Fin 4) (m : L) : Fin 4 → ℤ :=
  (OriginalExceptionalFaceLattice.characterEquiv k).symm (exponent m) + rootPower m • gammaCharacter k

def basePart (m : L) : GlobalLatticePoint := fun j => m (Fin.castSucc j)

theorem decompose (m : L) :
    m = OriginalSectorSigned.extend (basePart m) + m 4 • OriginalSectorFaces.globalRoot := by
  funext j
  fin_cases j <;> simp [OriginalSectorSigned.extend, basePart, OriginalSectorFaces.globalRoot, Pi.add_apply]

theorem power_extend (i : Fin 10) (m : GlobalLatticePoint) :
    rootPower (OriginalSectorFaces.characterEquiv i (OriginalSectorSigned.extend m)) = 0 := by
  rw [OriginalSectorSigned.character_extend, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  have hz : rootPower (OriginalSectorSigned.xCharacter j) = 0 := by
    fin_cases j <;> decide +kernel
  rw [hz, smul_zero]

theorem exponent_extend (i : Fin 10) (m : GlobalLatticePoint) :
    exponent (OriginalSectorFaces.characterEquiv i (OriginalSectorSigned.extend m)) =
      sparseCoefficientMatrix.mulVec ((globalConeMatrix (originalPencilCone i.succ)).transpose.mulVec m) := by
  have h (k j : Fin 4) : exponent (OriginalSectorSigned.xCharacter k) j = sparseCoefficientMatrix j k := by
    fin_cases k <;> fin_cases j <;> decide +kernel
  rw [OriginalSectorSigned.character_extend, map_sum]
  simp only [map_zsmul]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, h, Matrix.mulVec, dotProduct, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  change _ * exponent (OriginalSectorSigned.xCharacter k) j = sparseCoefficientMatrix j k * _
  rw [h]
  exact mul_comm _ _

theorem power_global (i : Fin 10) (m : L) :
    rootPower (OriginalSectorFaces.characterEquiv i m) = m 4 := by
  conv_lhs => rw [decompose m]
  rw [map_add, map_zsmul, OriginalSectorFaces.characterEquiv_root, map_add, map_zsmul, power_extend]
  have h : rootPower (UniversalSectorFan.character 4) = 1 := by decide +kernel
  rw [h, zero_add, zsmul_eq_mul, mul_one]
  rfl

theorem raw_character_global (k : Fin 4) (m : L) :
    rawCharacter k (OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor k) m) =
      exceptionalCoefficientMatrix.mulVec (basePart m) + m 4 • (fun _ => 1) := by
  let i := originalExceptionalNeighbor k
  apply (OriginalExceptionalFaceLattice.characterEquiv k).injective
  rw [rawCharacter, map_add, map_zsmul, AddEquiv.apply_symm_apply, power_global,
    gammaCharacter, cartier_character, map_add, map_zsmul, height_character]
  rw [OriginalExceptionalFaceLattice.characterEquiv_apply, Matrix.mulVec_mulVec,
    original_coefficient_matrix, ← Matrix.mulVec_mulVec]
  change exponent (OriginalSectorFaces.characterEquiv i m) + m 4 • (-spCharD) =
    sparseCoefficientMatrix.mulVec ((globalConeMatrix (originalPencilCone i.succ)).transpose.mulVec (basePart m)) +
      m 4 • (spCharS - spCharD)
  conv_lhs =>
    arg 1
    rw [decompose m, map_add, map_zsmul, OriginalSectorFaces.characterEquiv_root, map_add, map_zsmul,
      exponent_extend]
    change _ + m 4 • spCharS
  rw [smul_sub, smul_neg, sub_eq_add_neg, add_assoc]

theorem delta_from_original (k : Fin 4) :
    delta k =
      (OriginalExceptionalCommonRoot.eta k).map
        (algebraMap (OriginalExceptionalCommonRoot.Coefficients k) (D k)).toMonoidHom *
      quadraticUnitCoverRootUnit (OriginalExceptionalCommonRoot.leftUnit k) := by
  apply Units.ext
  exact OriginalExceptionalCommonRoot.unitCover_root k

private theorem sign_square {R : Type} [CommRing R] (n : ℤ) :
    (-1 : Rˣ) ^ n * (-1 : Rˣ) ^ n = 1 := by
  rw [← zpow_add, show n + n = 2 * n by ring, zpow_mul, zpow_ofNat]
  simp [pow_two]

theorem signed_global_single (k : Fin 4) (m : L) (c : ℂ) :
    OriginalCrossedSmoothAmbientBranches.commonMap k
      ((OriginalSectorSigned.toGlobal (originalExceptionalNeighbor k)).symm
        (AddMonoidAlgebra.single m c)) =
      AddMonoidAlgebra.single (exponent (OriginalSectorFaces.characterEquiv (originalExceptionalNeighbor k) m))
        (algebraMap ℂ (D k) c * ↑(delta k ^ m 4)) := by
  let i := originalExceptionalNeighbor k
  let n := OriginalSectorFaces.characterEquiv i m
  have h : (OriginalSectorSigned.toGlobal i).symm (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single n (c * ↑((-1 : ℂˣ) ^ n 4)) := by
    apply (OriginalSectorSigned.toGlobal i).injective
    rw [AlgEquiv.apply_symm_apply, OriginalSectorSigned.toGlobal_single]
    change AddMonoidAlgebra.single m c =
      AddMonoidAlgebra.single ((OriginalSectorFaces.characterEquiv i).symm n)
        ((c * ↑((-1 : ℂˣ) ^ n 4)) * ↑((-1 : ℂˣ) ^ n 4))
    rw [show (OriginalSectorFaces.characterEquiv i).symm n = m from
      (OriginalSectorFaces.characterEquiv i).symm_apply_apply m, mul_assoc,
      ← Units.val_mul, sign_square, Units.val_one, mul_one]
  change OriginalCrossedSmoothAmbientBranches.commonMap k
      ((OriginalSectorSigned.toGlobal i).symm (AddMonoidAlgebra.single m c)) =
    AddMonoidAlgebra.single (exponent n) (algebraMap ℂ (D k) c * ↑(delta k ^ m 4))
  rw [h, OriginalCrossedSmoothAmbientBranches.commonMap_single,
    unit_character, show rootPower n = m 4 from power_global i m, map_mul]
  have hsign : algebraMap ℂ (D k) (↑((-1 : ℂˣ) ^ n 4) : ℂ) =
      (↑((-1 : (D k)ˣ) ^ n 4) : D k) := by
    let φ := algebraMap ℂ (D k)
    have hneg : Units.map φ.toMonoidHom (-1 : ℂˣ) = (-1 : (D k)ˣ) := by
      apply Units.ext
      change φ (-1) = -1
      rw [map_neg, map_one]
    have hpow := map_zpow (Units.map φ.toMonoidHom) (-1 : ℂˣ) (n 4)
    rw [hneg] at hpow
    exact congrArg (fun u : (D k)ˣ => (u : D k)) hpow
  rw [hsign, mul_assoc, ← Units.val_mul, ← mul_assoc ((-1 : (D k)ˣ) ^ n 4),
    sign_square, one_mul]

end OriginalMixedSignedCharacters
end
end E11Paper1




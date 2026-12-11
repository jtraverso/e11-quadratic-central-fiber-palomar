module

public import E11Paper1.OriginalExceptionalActualFaceParameter

@[expose] public section

/-! Explicit unit normalization of the smooth toric face variables over the
ACTUAL common root cover. The original root is retained as delta*sigma. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothFaceNormalization
open OriginalExceptionalFaceLattice
open OriginalExceptionalCommonRoot

abbrev D (k : Fin 4) := QuadraticUnitCover (leftUnit k)
def delta (k : Fin 4) : (D k)ˣ :=
  (quadraticUnitCoverRootUnit (rightUnit k)).map (unitCoverEquiv k).toRingHom.toMonoidHom
def bUnit (k : Fin 4) : (D k)ˣ :=
  (rightBUnit k).map (algebraMap (Coefficients k) (D k)).toMonoidHom

theorem delta_square (k : Fin 4) : delta k ^ 2 =
    (rightUnit k).map (algebraMap (Coefficients k) (D k)).toMonoidHom := by
  apply Units.ext
  change (unitCoverEquiv k (quadraticUnitCoverRootUnit (rightUnit k) : QuadraticUnitCover (rightUnit k))) ^ 2 = _
  rw [← map_pow, quadraticUnitCoverRootUnit_sq, AlgEquiv.commutes]
  rfl

theorem rightUnit_map (k : Fin 4) :
    (rightUnit k).map (algebraMap (Coefficients k) (D k)).toMonoidHom = -(bUnit k)⁻¹ := by
  change (-(rightBUnit k)⁻¹).map (algebraMap (Coefficients k) (D k)).toMonoidHom = _
  calc
    _ = -(((rightBUnit k)⁻¹).map (algebraMap (Coefficients k) (D k)).toMonoidHom) :=
      Units.map_neg (algebraMap (Coefficients k) (D k)) _
    _ = _ := by rw [map_inv]; rfl

def scale (k : Fin 4) (m : Fin 4 → ℤ) : (D k)ˣ :=
  (-1 : (D k)ˣ) ^ m 2 * (-(delta k)⁻¹) ^ m 3

theorem scale_A (k : Fin 4) : scale k spCharA = bUnit k := by
  change (-1 : (D k)ˣ) ^ (1 : ℤ) * (-(delta k)⁻¹) ^ (2 : ℤ) = bUnit k
  rw [zpow_one, zpow_ofNat, pow_two, neg_mul_neg, ← pow_two, inv_pow,
    delta_square, rightUnit_map, inv_neg, inv_inv, neg_one_mul, neg_neg]

theorem scale_B (k : Fin 4) : scale k spCharB = 1 := by simp [scale, spCharB]
theorem scale_C (k : Fin 4) : scale k spCharC = 1 := by simp [scale, spCharC]
theorem scale_D (k : Fin 4) : scale k spCharD = -1 := by simp [scale, spCharD]
theorem scale_S (k : Fin 4) : scale k spCharS = (delta k)⁻¹ := by
  simp [scale, spCharS]

def degree (f : Fin 4) (l : Fin 4) : sparseDual f →+ ℤ where
  toFun m := m.val l
  map_zero' := rfl
  map_add' _ _ := rfl

def twist (k f : Fin 4) : AddMonoidAlgebra (D k) (sparseDual f) ≃ₐ[D k]
    AddMonoidAlgebra (D k) (sparseDual f) :=
  (gradedMonoidTwist (degree f 2) (-1)).trans
    (gradedMonoidTwist (degree f 3) (-(delta k)⁻¹))

theorem twist_single (k f : Fin 4) (m : sparseDual f) (a : D k) :
    twist k f (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single m (a * (scale k m.val : D k)) := by
  simp only [twist, AlgEquiv.trans_apply, gradedMonoidTwist_single]
  change AddMonoidAlgebra.single m ((a * ↑((-1 : (D k)ˣ) ^ m.val 2)) *
    ↑((-(delta k)⁻¹) ^ m.val 3)) = _
  rw [mul_assoc]
  rfl

def character : Fin 5 → (Fin 4 → ℤ) := ![spCharA,spCharB,spCharC,spCharD,spCharS]
theorem character_nonnegative (f : Fin 4) (v : Fin 5) (l : Fin 3) :
    0 ≤ spPair (character v) (sparseRay f l) := by
  fin_cases f <;> fin_cases v <;> fin_cases l <;> decide +kernel

def faceCharacter (f : Fin 4) (v : Fin 5) : sparseDual f :=
  ⟨character v, character_nonnegative f v⟩
def monomial (k f : Fin 4) (v : Fin 5) : AddMonoidAlgebra (D k) (sparseDual f) :=
  AddMonoidAlgebra.single (faceCharacter f v) 1

theorem twist_A (k f : Fin 4) : twist k f (monomial k f 0) =
    AddMonoidAlgebra.single (faceCharacter f 0) (bUnit k : D k) := by
  rw [monomial, twist_single]
  change AddMonoidAlgebra.single _ ((1 : D k) * (scale k spCharA : D k)) = _
  rw [scale_A, one_mul]

theorem twist_B (k f : Fin 4) : twist k f (monomial k f 1) = monomial k f 1 := by
  rw [monomial, twist_single]
  change AddMonoidAlgebra.single _ ((1 : D k) * (scale k spCharB : D k)) = _
  rw [scale_B]
  simp

theorem twist_C (k f : Fin 4) : twist k f (monomial k f 2) = monomial k f 2 := by
  rw [monomial, twist_single]
  change AddMonoidAlgebra.single _ ((1 : D k) * (scale k spCharC : D k)) = _
  rw [scale_C]
  simp

theorem twist_D (k f : Fin 4) : twist k f (monomial k f 3) =
    AddMonoidAlgebra.single (faceCharacter f 3) (-1 : D k) := by
  rw [monomial, twist_single]
  change AddMonoidAlgebra.single _ ((1 : D k) * (scale k spCharD : D k)) = _
  rw [scale_D]
  simp

/-- Equality of the literal root, not just of its zero ideal. -/
theorem literal_s (k f : Fin 4) :
    algebraMap (D k) (AddMonoidAlgebra (D k) (sparseDual f)) (delta k : D k) *
      twist k f (monomial k f 4) = monomial k f 4 := by
  rw [monomial, twist_single]
  change AddMonoidAlgebra.single 0 (delta k : D k) *
    AddMonoidAlgebra.single (faceCharacter f 4) ((1 : D k) * (scale k spCharS : D k)) = _
  rw [scale_S, AddMonoidAlgebra.single_mul_single, zero_add, one_mul, Units.mul_inv]

end OriginalSmoothFaceNormalization
end
end E11Paper1

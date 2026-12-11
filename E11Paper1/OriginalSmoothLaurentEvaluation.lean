module

public import E11Paper1.OriginalSmoothTargetLocalization
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 75000

namespace OriginalSmoothLaurentEvaluation
open OriginalSmoothTargetDenominator (coordinate root)
open OriginalSmoothTargetLocalization (Local localMap coordinate_unit root_unit sparse_unit sparse)
open UniversalSectorFan (Lattice K character)

def coefficient (i : Fin 10) : MvPolynomial (Fin 4) ℂ →+* Local i :=
  (localMap i).comp ((AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ))).comp
    ((Ideal.Quotient.mk _).comp (C.comp (originalPencilSmoothCoefficientEquiv i).symm.toRingHom)))

def scalar (i : Fin 10) : ℂ →+* Local i :=
  (coefficient i).comp MvPolynomial.C

@[simp] theorem coefficient_X (i : Fin 10) (k : Fin 4) :
    coefficient i (MvPolynomial.X k) = localMap i (coordinate i k) := rfl

theorem coefficient_sparse (i : Fin 10) :
    coefficient i (originalPencilSmoothSparsePolynomial i) = localMap i (sparse i) := by
  change localMap i (AdjoinRoot.of (X ^ 2 - C (originalPencilChartParameter i.succ))
    (Ideal.Quotient.mk _ (C ((originalPencilSmoothCoefficientEquiv i).symm.toRingHom
      (originalPencilSmoothSparsePolynomial i))))) = _
  have h : (originalPencilSmoothCoefficientEquiv i).symm.toRingHom
      (originalPencilSmoothSparsePolynomial i) = originalPencilSparseSection i.succ := by
    rw [← originalPencilSmoothCoefficientEquiv_sparse]
    exact (originalPencilSmoothCoefficientEquiv i).symm_apply_apply _
  rw [h]
  rfl

def units (i : Fin 10) : Fin 5 → (Local i)ˣ :=
  ![(coordinate_unit i 0).unit, (coordinate_unit i 1).unit, (coordinate_unit i 2).unit,
    (root_unit i).unit, (sparse_unit i).unit]

def characterUnits (i : Fin 10) : Multiplicative Lattice →* (Local i)ˣ where
  toFun m := ∏ k : Fin 5, units i k ^ m.toAdd k
  map_one' := by change (∏ k : Fin 5, units i k ^ (0 : ℤ)) = 1; simp
  map_mul' m n := by
    change (∏ k : Fin 5, units i k ^ (m.toAdd k + n.toAdd k)) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- Evaluate all Laurent monomials in the actual localization of the original chart. -/
def eval (i : Fin 10) : K →+* Local i :=
  AddMonoidAlgebra.liftNCRingHom (scalar i) ((Units.coeHom (Local i)).comp (characterUnits i))
    (fun _ _ => .all _ _)

def charValue (i : Fin 10) (v : Fin 6) : Local i :=
  eval i (AddMonoidAlgebra.single (character v) 1)

private theorem charValue_formula (i : Fin 10) (v : Fin 6) :
    charValue i v = ∏ k : Fin 5, (↑(units i k ^ character v k) : Local i) := by
  rw [charValue, eval, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  change Units.coeHom (Local i) (∏ k : Fin 5, units i k ^ character v k) = _
  rw [map_prod]
  rfl

theorem basis_values (i : Fin 10) :
    charValue i 0 = localMap i (coordinate i 0) ∧
    charValue i 1 = localMap i (coordinate i 1) ∧
    charValue i 2 = localMap i (coordinate i 2) ∧
    charValue i 4 = localMap i (root i) ∧ charValue i 5 = localMap i (sparse i) := by
  simp only [charValue_formula, Fin.prod_univ_succ, character, units]
  simp [IsUnit.unit_spec]

theorem signed_coordinate (i : Fin 10) : charValue i 3 = -localMap i (coordinate i 3) := by
  obtain ⟨h0, h1, h2, h4, h5⟩ := basis_values i
  have ht := congrArg (fun a => eval i (UniversalSectorFan.embed (UniversalSectorFan.rays 0) a))
    (UniversalSectorFan.toric_identity 0)
  simp only [map_mul, map_pow, UniversalSectorFan.embed_character] at ht
  change charValue i 0 * charValue i 1 * charValue i 2 * charValue i 3 =
    charValue i 4 ^ 2 * charValue i 5 at ht
  rw [h0, h1, h2, h4, h5] at ht
  have h := congrArg (localMap i) (OriginalSmoothTargetLocalization.quadratic_equation i)
  simp only [map_add, map_mul, map_pow, map_zero, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one] at h
  have hu := ((coordinate_unit i 0).mul (coordinate_unit i 1)).mul (coordinate_unit i 2)
  apply hu.mul_right_inj.mp
  rw [ht, mul_neg]
  apply eq_neg_iff_add_eq_zero.mpr
  rw [add_comm]
  change localMap i (coordinate i 0) * (localMap i (coordinate i 1) *
      (localMap i (coordinate i 2) * localMap i (coordinate i 3))) +
    localMap i (root i) ^ 2 * localMap i (sparse i) = 0 at h
  simpa only [mul_assoc] using h

end OriginalSmoothLaurentEvaluation
end
end E11Paper1

module

public import E11Paper1.UniversalSectorFanScheme
public import E11Paper1.UnimodularConeSemigroup

@[expose] public section

/-! Actual polynomial presentations of the fifteen universal affine charts.
The signs in P2/P4/Rs are those of the frozen S/P/Q/R parametrizations. -/

namespace E11Paper1
noncomputable section
open MvPolynomial
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace UniversalSectorFan

def pairingEquiv (i : Fin 15) : Lattice ≃+ Lattice :=
  unimodularLatticeAddEquiv (matrix i).transpose (Matrix.isUnit_det_transpose _ (det_isUnit i))

theorem pairingEquiv_apply (i : Fin 15) (m : Lattice) (l : Fin 5) :
    pairingEquiv i m l = pair (ray i l) m := by
  rw [pairingEquiv, unimodularLatticeAddEquiv_apply]
  simp [Matrix.mulVec, dotProduct, pair, ray, mul_comm]

def orthantEquiv (i : Fin 15) : Cone i ≃+ nonnegativeIntegralOrthant 5 where
  toFun m := ⟨pairingEquiv i m.val, by
    intro l
    rw [pairingEquiv_apply]
    exact m.property _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  invFun n := ⟨(pairingEquiv i).symm n.val, by
    intro r hr
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr
    rw [← pairingEquiv_apply, AddEquiv.apply_symm_apply]
    exact n.property l⟩
  left_inv m := Subtype.ext ((pairingEquiv i).symm_apply_apply m.val)
  right_inv n := Subtype.ext ((pairingEquiv i).apply_symm_apply n.val)
  map_add' m n := Subtype.ext (map_add (pairingEquiv i) m.val n.val)

def exponentEquiv (i : Fin 15) : Cone i ≃+ (Fin 5 →₀ ℕ) :=
  (orthantEquiv i).trans (nonnegativeOrthantFinsuppEquiv 5)

theorem exponentEquiv_apply (i : Fin 15) (m : Cone i) (l : Fin 5) :
    (exponentEquiv i m l : ℤ) = pair (ray i l) m.val := by
  change ((pairingEquiv i m.val l).toNat : ℤ) = _
  rw [pairingEquiv_apply]
  exact Int.toNat_of_nonneg (m.property _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))

def positiveCoefficientEquiv (i : Fin 15) : A i ≃ₐ[ℂ] HypAmbient :=
  AddMonoidAlgebra.domCongr ℂ ℂ (exponentEquiv i)

theorem positiveCoefficientEquiv_single (i : Fin 15) (m : Cone i) (a : ℂ) :
    positiveCoefficientEquiv i (AddMonoidAlgebra.single m a) = MvPolynomial.monomial (exponentEquiv i m) a :=
  AddMonoidAlgebra.domCongr_single _ _ _

def polyMonomial (i : Fin 15) (m : Lattice) : HypAmbient :=
  ∏ l : Fin 5, X l ^ (pair (ray i l) m).toNat

theorem positiveCoefficientEquiv_character (i : Fin 15) (v : Fin 6) :
    positiveCoefficientEquiv i (charMonomial i v) = polyMonomial i (character v) := by
  rw [charMonomial, positiveCoefficientEquiv_single, MvPolynomial.monomial_eq]
  simp only [map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Finset.prod_congr rfl
  intro l _
  congr 1
  apply Int.ofNat_inj.mp
  rw [exponentEquiv_apply, Int.toNat_of_nonneg (character_nonnegative i v l)]

def coordinateSign (c : Fin 15) (l : Fin 5) : ℂ :=
  if ((c = 9 ∨ c = 11) ∧ l = 3) ∨ (c = 14 ∧ l = 2) then -1 else 1

theorem coordinateSign_sq (c : Fin 15) (l : Fin 5) : coordinateSign c l * coordinateSign c l = 1 := by
  unfold coordinateSign
  split_ifs <;> norm_num

def signHom (c : Fin 15) : HypAmbient →ₐ[ℂ] HypAmbient := aeval (fun l => C (coordinateSign c l) * X l)

theorem signHom_involutive (c : Fin 15) : (signHom c).comp (signHom c) = AlgHom.id ℂ HypAmbient := by
  apply MvPolynomial.algHom_ext
  intro l
  simp only [AlgHom.comp_apply, AlgHom.id_apply, signHom, MvPolynomial.aeval_X, map_mul,
    MvPolynomial.aeval_C]
  change C (coordinateSign c l) * (C (coordinateSign c l) * X l) = X l
  rw [← mul_assoc, ← C_mul, coordinateSign_sq, C_1, one_mul]

def signEquiv (c : Fin 15) : HypAmbient ≃ₐ[ℂ] HypAmbient :=
  AlgEquiv.ofAlgHom (signHom c) (signHom c) (signHom_involutive c) (signHom_involutive c)

def coefficientEquiv (c : Fin 15) : A c ≃ₐ[ℂ] HypAmbient :=
  (positiveCoefficientEquiv c).trans (signEquiv c)

theorem coefficientEquiv_character (c : Fin 15) (v : Fin 6) :
    coefficientEquiv c (charMonomial c v) = signHom c (polyMonomial c (character v)) := by
  change signHom c (positiveCoefficientEquiv c (charMonomial c v)) = _
  rw [positiveCoefficientEquiv_character]

end UniversalSectorFan
end
end E11Paper1

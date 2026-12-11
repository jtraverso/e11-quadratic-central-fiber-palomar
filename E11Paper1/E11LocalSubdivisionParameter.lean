module

public import E11Paper1.AffinePrincipalZeroFiber
public import E11Paper1.LocalCone
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-!
# Local subdivision maps retaining the original E11 parameter

This module works in the declared local E11 lattice. The original cone is
not unimodular. Each refined cell nevertheless defines a monomial map from
polynomial affine space to its literal dual-semigroup spectrum, and the
same original height character pulls back to the coordinate product.
No identification with the manuscript's global family is assumed.
-/

abbrev E11OriginalLocalDualSemigroup :=
  integralDualConeSemigroup (e11RelativeCellMatrix ambientSimplexCell)

/-- A character nonnegative on the original cone is nonnegative on every
listed refined ray; no floating-point cone-containment test is used. -/
theorem e11OriginalLocalDual_nonnegative_on_ray
    (m : E11OriginalLocalDualSemigroup) (r : Ray) :
    0 ≤ ∑ k : Fin 4, e11RelativeRayCoord r k * m.val k := by
  have h0 := m.property 0
  have h1 := m.property 1
  have h2 := m.property 2
  have h3 := m.property 3
  dsimp [e11RelativeCellMatrix, ambientSimplexCell, e11RelativeRayCoord,
    Matrix.mulVec, dotProduct] at h0 h1 h2 h3
  norm_num [Fin.sum_univ_succ] at h0 h1 h2 h3
  cases r <;> norm_num [e11RelativeRayCoord, Fin.sum_univ_succ] <;> omega

/-- Exponents of an original-cone character in the polynomial coordinates
of a refined cell. Nonnegativity has been proved before taking `toNat`. -/
def e11LocalCellCharacterExponentHom (c : Cell) :
    E11OriginalLocalDualSemigroup →+ (Fin 4 →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm (fun j =>
    (∑ k : Fin 4, e11RelativeRayCoord (c j) k * m.val k).toNat)
  map_zero' := by ext j; simp
  map_add' m n := by
    ext j
    change (∑ k : Fin 4, e11RelativeRayCoord (c j) k * (m.val k + n.val k)).toNat =
      (∑ k : Fin 4, e11RelativeRayCoord (c j) k * m.val k).toNat +
        (∑ k : Fin 4, e11RelativeRayCoord (c j) k * n.val k).toNat
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact Int.toNat_add (e11OriginalLocalDual_nonnegative_on_ray m (c j))
      (e11OriginalLocalDual_nonnegative_on_ray n (c j))

/-- The actual original-cone height character in its local lattice. -/
def e11OriginalLocalHeightCharacter : E11OriginalLocalDualSemigroup :=
  ⟨fun _ => 1, by
    intro j
    fin_cases j <;> norm_num [integralDualConeSemigroup,
      e11RelativeCellMatrix, ambientSimplexCell, e11RelativeRayCoord,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]⟩

theorem e11OriginalLocalHeightCharacter_pairing (r : Ray) :
    (∑ k : Fin 4, e11RelativeRayCoord r k *
      e11OriginalLocalHeightCharacter.val k) = 1 := by
  cases r <;> norm_num [e11OriginalLocalHeightCharacter,
    e11RelativeRayCoord, Fin.sum_univ_succ]

theorem e11LocalCellCharacterExponentHom_height (c : Cell) :
    e11LocalCellCharacterExponentHom c e11OriginalLocalHeightCharacter =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => 1) := by
  ext j
  change (∑ k : Fin 4, e11RelativeRayCoord (c j) k *
    e11OriginalLocalHeightCharacter.val k).toNat = 1
  rw [e11OriginalLocalHeightCharacter_pairing]
  rfl

/-- Pullback homomorphism for the local modification into the original
toric cone. The target algebra is literally the polynomial ring. -/
def e11LocalSubdivisionCoordinateHom (R : Type) [CommRing R] (c : Cell) :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup →+* MvPolynomial (Fin 4) R :=
  AddMonoidAlgebra.mapDomainRingHom R (e11LocalCellCharacterExponentHom c)

def e11OriginalLocalBaseMonomial (R : Type) [CommRing R] :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup :=
  AddMonoidAlgebra.single e11OriginalLocalHeightCharacter 1

/-- Every local refinement map retains the same base monomial, whose
pullback is the squarefree coordinate product. -/
theorem e11LocalSubdivisionCoordinateHom_baseMonomial
    (R : Type) [CommRing R] (c : Cell) :
    e11LocalSubdivisionCoordinateHom R c (e11OriginalLocalBaseMonomial R) =
      coordinateBoundaryEquation R Finset.univ := by
  change AddMonoidAlgebra.mapDomain (e11LocalCellCharacterExponentHom c)
      (AddMonoidAlgebra.single e11OriginalLocalHeightCharacter 1) = _
  rw [AddMonoidAlgebra.mapDomain_single, e11LocalCellCharacterExponentHom_height]
  symm
  unfold coordinateBoundaryEquation
  change (∏ k : Fin 4, AddMonoidAlgebra.single (Finsupp.single k 1) (1 : R)) = _
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  ext j
  simp
  simp

def e11LocalSubdivisionMap (R : Type) [CommRing R] (c : Cell) :
    Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) :=
  Spec.map (CommRingCat.ofHom (e11LocalSubdivisionCoordinateHom R c))

/-- Scheme-level compatibility with the original-cone parameter. This is
stronger than equality of the two boundary ideals. -/
theorem e11LocalSubdivisionMap_overParameter
    (R : Type) [CommRing R] (c : Cell) :
    e11LocalSubdivisionMap R c ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (e11OriginalLocalBaseMonomial R))) =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (coordinateBoundaryEquation R Finset.univ))) := by
  unfold e11LocalSubdivisionMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp [principalParameterHom, e11LocalSubdivisionCoordinateHom]
    rw [MvPolynomial.C_apply, MvPolynomial.single_eq_monomial]
  · simp [principalParameterHom, e11LocalSubdivisionCoordinateHom_baseMonomial]

/-! ## Unit absorption: the exact Jacobian and its vanishing stratum -/

/-- Jacobian of `(x₀*u(x), x₁, x₂, x₃)` when `du` records the partials of
`u`. This records the differential matrix, not an etaleness hypothesis. -/
def unitAbsorptionJacobian {R : Type*} [CommRing R]
    (x u : R) (du : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![u + x * du 0, x * du 1, x * du 2, x * du 3;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem unitAbsorptionJacobian_det {R : Type*} [CommRing R]
    (x u : R) (du : Fin 4 → R) :
    (unitAbsorptionJacobian x u du).det = u + x * du 0 := by
  have htri : (unitAbsorptionJacobian x u du).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [unitAbsorptionJacobian]
  rw [Matrix.det_of_upperTriangular htri]
  norm_num [unitAbsorptionJacobian, Fin.prod_univ_succ]

/-- At a point of the chosen vanishing-coordinate stratum, the determinant
is a unit if the absorbed coefficient is a unit. -/
theorem unitAbsorptionJacobian_det_isUnit_on_stratum
    {R : Type*} [CommRing R] {x u : R} (du : Fin 4 → R)
    (hx : x = 0) (hu : IsUnit u) :
    IsUnit (unitAbsorptionJacobian x u du).det := by
  simpa [unitAbsorptionJacobian_det, hx] using hu

/-- A unit coefficient by itself does not make the coordinate change etale
on its entire domain: `u=1+x` is nonzero at `x=-1/2`, but the determinant
vanishes there. -/
theorem unitAbsorptionJacobian_counterexample :
    IsUnit (1 + (-1 / 2 : ℚ)) ∧
      (unitAbsorptionJacobian (-1 / 2 : ℚ) (1 + (-1 / 2 : ℚ))
        ![1, 0, 0, 0]).det = 0 := by
  constructor
  · norm_num
  · rw [unitAbsorptionJacobian_det]
    norm_num

end

end E11Paper1

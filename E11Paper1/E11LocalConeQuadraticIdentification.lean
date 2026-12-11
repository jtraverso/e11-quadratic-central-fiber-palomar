module

public import E11Paper1.E11LocalSubdivisionParameter
public import E11Paper1.QuadraticAffineSpectra

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

private theorem fin_four_succ_two : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide

/-!
# Identification of the original local cone with the quadratic chart

The literal integral dual cone is identified with the already formalized
E11 invariant-exponent monoid. This is local to the E11 cone; no global
toroidal realization is asserted.
-/

def e11OriginalCharacterExponent (m : E11OriginalLocalDualSemigroup) :
    Fin 4 → ℕ :=
  ![(m.val 0).toNat, (-m.val 0 + 2 * m.val 1).toNat,
    (-m.val 0 + 2 * m.val 2).toNat,
    (m.val 0 - 2 * m.val 1 - 2 * m.val 2 + 4 * m.val 3).toNat]

theorem e11OriginalCharacterExponent_invariant
    (m : E11OriginalLocalDualSemigroup) :
    E11InvariantExponent (e11OriginalCharacterExponent m) := by
  have h0 := e11OriginalLocalDual_nonnegative_on_ray m .v0
  have h1 := e11OriginalLocalDual_nonnegative_on_ray m .v1
  have h2 := e11OriginalLocalDual_nonnegative_on_ray m .v2
  have h3 := e11OriginalLocalDual_nonnegative_on_ray m .v3
  norm_num [e11RelativeRayCoord, Fin.sum_univ_succ, fin_four_succ_two] at h0 h1 h2 h3
  constructor
  · change ((m.val 0).toNat + (-m.val 0 + 2 * m.val 1).toNat +
      (-m.val 0 + 2 * m.val 2).toNat +
      (m.val 0 - 2 * m.val 1 - 2 * m.val 2 + 4 * m.val 3).toNat) % 4 = 0
    omega
  · intro i
    fin_cases i <;> dsimp [e11OriginalCharacterExponent] <;> omega

/-- Explicit inverse lattice coordinates recovered from the invariant
exponents; divisibility follows from the previously certified congruences. -/
def e11InvariantOriginalCharacter (n : e11InvariantExponentSubmonoid) :
    E11OriginalLocalDualSemigroup :=
  ⟨![(n.val 0 : ℤ), ((n.val 0 + n.val 1) / 2 : ℕ),
      ((n.val 0 + n.val 2) / 2 : ℕ), (e11ExponentSum n.val / 4 : ℕ)], by
    have hs := n.property.1
    have h1 := n.property.2 1
    have h2 := n.property.2 2
    have h3 := n.property.2 3
    simp only [e11ExponentSum] at hs
    intro j
    fin_cases j <;>
      dsimp [integralDualConeSemigroup, e11RelativeCellMatrix,
        ambientSimplexCell, e11RelativeRayCoord, Matrix.mulVec, dotProduct] <;>
      norm_num [Fin.sum_univ_succ, e11ExponentSum] <;> omega⟩

theorem e11InvariantOriginalCharacter_left_inv
    (m : E11OriginalLocalDualSemigroup) :
    e11InvariantOriginalCharacter
      ⟨e11OriginalCharacterExponent m, e11OriginalCharacterExponent_invariant m⟩ = m := by
  have h0 := e11OriginalLocalDual_nonnegative_on_ray m .v0
  have h1 := e11OriginalLocalDual_nonnegative_on_ray m .v1
  have h2 := e11OriginalLocalDual_nonnegative_on_ray m .v2
  have h3 := e11OriginalLocalDual_nonnegative_on_ray m .v3
  norm_num [e11RelativeRayCoord, Fin.sum_univ_succ, fin_four_succ_two] at h0 h1 h2 h3
  apply Subtype.ext
  funext j
  fin_cases j <;> simp [e11InvariantOriginalCharacter,
    e11OriginalCharacterExponent, e11ExponentSum] <;> omega

theorem e11InvariantOriginalCharacter_right_inv
    (n : e11InvariantExponentSubmonoid) :
    e11OriginalCharacterExponent (e11InvariantOriginalCharacter n) = n.val := by
  have hs := n.property.1
  have h1 := n.property.2 1
  have h2 := n.property.2 2
  have h3 := n.property.2 3
  simp only [e11ExponentSum] at hs
  funext j
  fin_cases j <;> simp [e11InvariantOriginalCharacter,
    e11OriginalCharacterExponent, e11ExponentSum] <;> omega

theorem e11OriginalCharacterExponent_eq_cellExponent
    (m : E11OriginalLocalDualSemigroup) :
    e11OriginalCharacterExponent m =
      fun j => e11LocalCellCharacterExponentHom ambientSimplexCell m j := by
  funext j
  fin_cases j <;>
    dsimp [e11OriginalCharacterExponent, e11LocalCellCharacterExponentHom,
      ambientSimplexCell, e11RelativeRayCoord] <;>
    norm_num [Fin.sum_univ_succ, fin_four_succ_two]; congr 1; ring

def e11OriginalLocalDualInvariantEquiv :
    E11OriginalLocalDualSemigroup ≃+ e11InvariantExponentSubmonoid where
  toFun m := ⟨e11OriginalCharacterExponent m, e11OriginalCharacterExponent_invariant m⟩
  invFun := e11InvariantOriginalCharacter
  left_inv := e11InvariantOriginalCharacter_left_inv
  right_inv n := Subtype.ext (e11InvariantOriginalCharacter_right_inv n)
  map_add' m n := by
    apply Subtype.ext
    change e11OriginalCharacterExponent (m + n) =
      e11OriginalCharacterExponent m + e11OriginalCharacterExponent n
    rw [e11OriginalCharacterExponent_eq_cellExponent,
      e11OriginalCharacterExponent_eq_cellExponent,
      e11OriginalCharacterExponent_eq_cellExponent]
    funext j
    exact congrArg (fun a : Fin 4 →₀ ℕ => a j)
      (map_add (e11LocalCellCharacterExponentHom ambientSimplexCell) m n)

theorem e11OriginalLocalDualInvariantEquiv_height :
    (e11OriginalLocalDualInvariantEquiv e11OriginalLocalHeightCharacter).val =
      fun _ => 1 := by
  funext j
  fin_cases j <;> norm_num [e11OriginalLocalDualInvariantEquiv,
    e11OriginalCharacterExponent, e11OriginalLocalHeightCharacter]

/-- Algebraic identification with the literal normalized quadratic
invariant chart, not merely matching numerical invariants. -/
def e11OriginalLocalConeAlgebraEquiv (R : Type) [CommRing R] :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup ≃ₐ[R]
      AddMonoidAlgebra R e11InvariantExponentSubmonoid :=
  AddMonoidAlgebra.domCongr R R e11OriginalLocalDualInvariantEquiv

/-- The actual variable `s` in the free quadratic presentation. -/
def e11QuadraticBaseVariable (R : Type) [CommRing R] :
    AddMonoidAlgebra R E11QuadraticFreeMonoid :=
  AddMonoidAlgebra.single (0, 1) 1

theorem e11OriginalLocalConeAlgebraEquiv_baseMonomial
    (R : Type) [CommRing R] :
    e11OriginalLocalConeAlgebraEquiv R (e11OriginalLocalBaseMonomial R) =
      e11QuadraticPresentationMap R (e11QuadraticBaseVariable R) := by
  unfold e11OriginalLocalConeAlgebraEquiv e11OriginalLocalBaseMonomial
  rw [AddMonoidAlgebra.domCongr_single]
  change AddMonoidAlgebra.single
      (e11OriginalLocalDualInvariantEquiv e11OriginalLocalHeightCharacter) 1 =
    AddMonoidAlgebra.mapDomain e11FreeInvariantExponentHom
      (AddMonoidAlgebra.single (0, 1) 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  apply Subtype.ext
  rw [e11OriginalLocalDualInvariantEquiv_height]
  funext j
  simp [e11FreeInvariantExponentHom, e11InvariantExponentNormalFormAddEquiv,
    e11InvariantExponentNormalFormHom, e11InvariantExponentOfNormalForm,
    e11NormalFormExponent, e11FreeNormalFormHom, e11FreeNormalForm] <;> rfl

theorem e11QuadraticBinomialQuotientEquiv_mk
    (R : Type) [CommRing R] (a : AddMonoidAlgebra R E11QuadraticFreeMonoid) :
    e11QuadraticBinomialQuotientEquiv R
      (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R) a) =
      e11QuadraticPresentationMap R a := by
  simp [e11QuadraticBinomialQuotientEquiv, e11QuadraticPresentationQuotientEquiv]
  rfl

def e11OriginalLocalConeBinomialAlgebraEquiv (R : Type) [CommRing R] :
    AddMonoidAlgebra R E11OriginalLocalDualSemigroup ≃ₐ[R]
      ((AddMonoidAlgebra R E11QuadraticFreeMonoid) ⧸ e11QuadraticBinomialIdeal R) :=
  (e11OriginalLocalConeAlgebraEquiv R).trans
    (e11QuadraticBinomialQuotientEquiv R).symm

/-- The identification preserves the actual quadratic-presentation base
variable, not just its principal ideal. -/
theorem e11OriginalLocalConeBinomialAlgebraEquiv_baseMonomial
    (R : Type) [CommRing R] :
    e11OriginalLocalConeBinomialAlgebraEquiv R (e11OriginalLocalBaseMonomial R) =
      Ideal.Quotient.mk (e11QuadraticBinomialIdeal R) (e11QuadraticBaseVariable R) := by
  apply (e11QuadraticBinomialQuotientEquiv R).injective
  simp only [e11OriginalLocalConeBinomialAlgebraEquiv, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply, e11QuadraticBinomialQuotientEquiv_mk]
  exact e11OriginalLocalConeAlgebraEquiv_baseMonomial R

/-- The original local cone spectrum is the already formalized E11
quadratic binomial spectrum. -/
def e11OriginalLocalConeQuadraticSpecIso (R : Type) [CommRing R] :
    Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) ≅
      Spec (CommRingCat.of ((AddMonoidAlgebra R E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal R)) :=
  (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    (e11OriginalLocalConeBinomialAlgebraEquiv R).toRingEquiv).op).symm

end

end E11Paper1

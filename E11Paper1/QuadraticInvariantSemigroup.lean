module

public import E11Paper1.SmoothKummerLatticeIndex

@[expose] public section

namespace E11Paper1

/-!
# Saturation of the quadratic invariant exponent semigroups

The exponent semigroup of each diagonal quotient chart is the intersection
of its character lattice with the nonnegative orthant.  This file proves
directly that such an intersection is saturated relative to its lattice and
specializes the statement to the smooth Kummer and E11 congruence lattices.
The separate algebraic-geometric theorem identifying saturation with
normality of the associated monoid algebra remains an explicit bridge.
-/

def NonnegativeIntegerExponent {r : ℕ} (b : Fin r → ℤ) : Prop :=
  ∀ i, 0 ≤ b i

def scaleIntegerExponent {r : ℕ} (n : ℕ) (b : Fin r → ℤ) : Fin r → ℤ :=
  fun i => (n : ℤ) * b i

def LatticeOrthantSemigroup {r : ℕ}
    (latticeMembership : (Fin r → ℤ) → Prop) (b : Fin r → ℤ) : Prop :=
  latticeMembership b ∧ NonnegativeIntegerExponent b

def IsSaturatedInLattice {r : ℕ}
    (latticeMembership semigroupMembership : (Fin r → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ b,
    latticeMembership b →
    semigroupMembership (scaleIntegerExponent n b) →
    semigroupMembership b

/-- Intersecting any lattice predicate with the nonnegative orthant gives a
semigroup saturated relative to that lattice. -/
theorem latticeOrthantSemigroup_saturated {r : ℕ}
    (latticeMembership : (Fin r → ℤ) → Prop) :
    IsSaturatedInLattice latticeMembership
      (LatticeOrthantSemigroup latticeMembership) := by
  intro n hn b hb hscaled
  refine ⟨hb, ?_⟩
  intro i
  have hi := hscaled.2 i
  change 0 ≤ (n : ℤ) * b i at hi
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  nlinarith

def SmoothInvariantAffineSemigroup {r : ℕ} (b : Fin r → ℤ) : Prop :=
  LatticeOrthantSemigroup SmoothCharacterLatticeCongruenceZ b

def E11InvariantAffineSemigroup (b : Fin 4 → ℤ) : Prop :=
  LatticeOrthantSemigroup E11CharacterLatticeCongruenceZ b

theorem smoothInvariantAffineSemigroup_saturated {r : ℕ} :
    IsSaturatedInLattice (r := r) (@SmoothCharacterLatticeCongruenceZ r)
      (@SmoothInvariantAffineSemigroup r) := by
  exact latticeOrthantSemigroup_saturated (@SmoothCharacterLatticeCongruenceZ r)

theorem e11InvariantAffineSemigroup_saturated :
    IsSaturatedInLattice E11CharacterLatticeCongruenceZ
      E11InvariantAffineSemigroup := by
  exact latticeOrthantSemigroup_saturated E11CharacterLatticeCongruenceZ

theorem smoothInvariantAffineSemigroup_iff
    {r : ℕ} (b : Fin r → ℤ) :
    SmoothInvariantAffineSemigroup b ↔
      b ∈ smoothCharacterCongruenceLattice r ∧
      NonnegativeIntegerExponent b := by
  rfl

theorem e11InvariantAffineSemigroup_iff (b : Fin 4 → ℤ) :
    E11InvariantAffineSemigroup b ↔
      b ∈ e11CharacterCongruenceLattice ∧
      NonnegativeIntegerExponent b := by
  rfl

end E11Paper1

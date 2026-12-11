module

public import E11Paper1.QuadraticKummerIntegralGenerators
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

namespace E11Paper1

/-!
# Quadratic Kummer lattices as additive subgroups

This module upgrades the integral generator predicates to actual additive
subgroups and identifies the ranges of explicit coefficient homomorphisms
with the lattices cut out by the manuscript's congruences.
-/

def smoothCharacterCongruenceLattice (r : ℕ) : AddSubgroup (Fin r → ℤ) where
  carrier := {b | SmoothCharacterLatticeCongruenceZ b}
  zero_mem' := by
    intro i j
    simp
  add_mem' := by
    intro a b ha hb i j
    have hai := ha i j
    have hbi := hb i j
    simp only [Pi.add_apply]
    omega
  neg_mem' := by
    intro a ha i j
    have hai := ha i j
    simp only [Pi.neg_apply]
    omega

abbrev SmoothGeneratorCoefficientSpace (r : ℕ) := ℤ × (Fin r → ℤ)

def smoothGeneratorMap (r : ℕ) :
    SmoothGeneratorCoefficientSpace r →+ (Fin r → ℤ) where
  toFun c := fun i => c.1 + 2 * c.2 i
  map_zero' := by
    funext i
    simp
  map_add' := by
    intro a b
    funext i
    simp
    ring

def smoothGeneratedLattice (r : ℕ) : AddSubgroup (Fin r → ℤ) :=
  (smoothGeneratorMap r).range

theorem mem_smoothGeneratedLattice_iff_generatorForm
    {r : ℕ} (b : Fin r → ℤ) :
    b ∈ smoothGeneratedLattice r ↔ SmoothIntegralGeneratorForm b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.1, c.2, fun _ => rfl⟩
  · rintro ⟨h, c, hc⟩
    refine ⟨(h, c), ?_⟩
    funext i
    exact (hc i).symm

theorem smooth_congruence_lattice_eq_generated
    {r : ℕ} (k : Fin r) :
    smoothCharacterCongruenceLattice r = smoothGeneratedLattice r := by
  ext b
  change SmoothCharacterLatticeCongruenceZ b ↔
    b ∈ smoothGeneratedLattice r
  rw [mem_smoothGeneratedLattice_iff_generatorForm]
  exact smooth_character_lattice_congruences_iff_generated k b

def e11CharacterCongruenceLattice : AddSubgroup (Fin 4 → ℤ) where
  carrier := {b | E11CharacterLatticeCongruenceZ b}
  zero_mem' := by
    constructor
    · norm_num [e11IntegerCoordinateSum]
    · intro i
      simp
  add_mem' := by
    intro a b ha hb
    constructor
    · have haSum := ha.1
      have hbSum := hb.1
      simp only [e11IntegerCoordinateSum, Pi.add_apply] at haSum hbSum ⊢
      omega
    · intro i
      have hai := ha.2 i
      have hbi := hb.2 i
      simp only [Pi.add_apply]
      omega
  neg_mem' := by
    intro a ha
    constructor
    · have haSum := ha.1
      simp only [e11IntegerCoordinateSum, Pi.neg_apply] at haSum ⊢
      omega
    · intro i
      have hai := ha.2 i
      simp only [Pi.neg_apply]
      omega

abbrev E11IntegralGeneratorCoefficientSpace := Fin 5 → ℤ

def e11IntegralGeneratorMap :
    E11IntegralGeneratorCoefficientSpace →+ (Fin 4 → ℤ) where
  toFun c := ![
    c 0 + 2 * c 1 + 2 * c 2 + 2 * c 3 + 4 * c 4,
    c 0 + 2 * c 1,
    c 0 + 2 * c 2,
    c 0 + 2 * c 3]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' := by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring

def e11GeneratedCharacterLattice : AddSubgroup (Fin 4 → ℤ) :=
  e11IntegralGeneratorMap.range

theorem mem_e11GeneratedCharacterLattice_iff_generatorForm
    (b : Fin 4 → ℤ) :
    b ∈ e11GeneratedCharacterLattice ↔
      E11ReducedIntegralGeneratorForm b := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, c 4, ?_⟩
    simp [e11IntegralGeneratorMap]
  · rintro ⟨h, c₁, c₂, c₃, d, h0, h1, h2, h3⟩
    refine ⟨![h, c₁, c₂, c₃, d], ?_⟩
    ext i
    fin_cases i <;> simp [e11IntegralGeneratorMap] at * <;> omega

theorem e11_character_congruence_lattice_eq_generated :
    e11CharacterCongruenceLattice = e11GeneratedCharacterLattice := by
  ext b
  change E11CharacterLatticeCongruenceZ b ↔
    b ∈ e11GeneratedCharacterLattice
  rw [mem_e11GeneratedCharacterLattice_iff_generatorForm]
  exact e11_character_lattice_congruences_iff_generated b

/-- A square four-generator presentation.  The omitted `4e₀` coefficient is
absorbed by changing the coefficient of `h` and each `2(e₀+eᵢ)`. -/
def e11SquareGeneratorMap : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun c := ![
    c 0 + 2 * c 1 + 2 * c 2 + 2 * c 3,
    c 0 + 2 * c 1,
    c 0 + 2 * c 2,
    c 0 + 2 * c 3]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' := by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring

def e11SquareGeneratedCharacterLattice : AddSubgroup (Fin 4 → ℤ) :=
  e11SquareGeneratorMap.range

theorem e11SquareGeneratorMap_injective :
    Function.Injective e11SquareGeneratorMap := by
  intro a b hab
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have h2 := congrFun hab 2
  have h3 := congrFun hab 3
  change a 0 + 2 * a 1 + 2 * a 2 + 2 * a 3 =
    b 0 + 2 * b 1 + 2 * b 2 + 2 * b 3 at h0
  change a 0 + 2 * a 1 = b 0 + 2 * b 1 at h1
  change a 0 + 2 * a 2 = b 0 + 2 * b 2 at h2
  change a 0 + 2 * a 3 = b 0 + 2 * b 3 at h3
  funext i
  fin_cases i
  · change a 0 = b 0
    omega
  · change a 1 = b 1
    omega
  · change a 2 = b 2
    omega
  · change a 3 = b 3
    omega

theorem e11SquareGeneratedCharacterLattice_eq_generated :
    e11SquareGeneratedCharacterLattice = e11GeneratedCharacterLattice := by
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨![c 0, c 1, c 2, c 3, 0], ?_⟩
    ext i
    fin_cases i <;> simp [e11SquareGeneratorMap, e11IntegralGeneratorMap]
  · rintro ⟨c, rfl⟩
    refine ⟨![c 0 - 2 * c 4, c 1 + c 4, c 2 + c 4, c 3 + c 4], ?_⟩
    ext i
    fin_cases i <;>
      simp [e11SquareGeneratorMap, e11IntegralGeneratorMap] <;> ring

theorem e11_character_congruence_lattice_eq_square_generated :
    e11CharacterCongruenceLattice = e11SquareGeneratedCharacterLattice := by
  rw [e11_character_congruence_lattice_eq_generated,
    e11SquareGeneratedCharacterLattice_eq_generated]

def e11SquareGeneratorMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 2, 2, 2;
     1, 2, 0, 0;
     1, 0, 2, 0;
     1, 0, 0, 2]

theorem e11SquareGeneratorMatrix_det : e11SquareGeneratorMatrix.det = -16 := by
  decide

set_option maxHeartbeats 800000 in
theorem e11SquareGeneratorMatrix_mulVec
    (c : Fin 4 → ℤ) :
    Matrix.mulVec e11SquareGeneratorMatrix c = e11SquareGeneratorMap c := by
  ext i
  fin_cases i <;>
    simp [e11SquareGeneratorMatrix, e11SquareGeneratorMap, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  all_goals ring_nf

/-- The square generator map regarded as a `ℤ`-linear map. -/
noncomputable def e11SquareGeneratorLinearMap :
    (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) :=
  AddMonoidHom.toIntLinearMap e11SquareGeneratorMap

theorem e11SquareGeneratorLinearMap_range :
    LinearMap.range e11SquareGeneratorLinearMap =
      e11SquareGeneratedCharacterLattice.toIntSubmodule := by
  rfl

/-- The standard lattice is linearly equivalent to the image of the square
generator map because that map is injective. -/
noncomputable def e11SquareRangeEquiv :
    (Fin 4 → ℤ) ≃ₗ[ℤ] e11SquareGeneratedCharacterLattice.toIntSubmodule :=
  LinearEquiv.ofInjective e11SquareGeneratorLinearMap
    e11SquareGeneratorMap_injective

theorem e11SquareRangeEquiv_apply (c : Fin 4 → ℤ) :
    (e11SquareRangeEquiv c : Fin 4 → ℤ) = e11SquareGeneratorMap c := by
  rfl

/-- The square-generated E11 character lattice has index exactly `16`. -/
theorem e11SquareGeneratedCharacterLattice_index :
    e11SquareGeneratedCharacterLattice.index = 16 := by
  let bE := Pi.basisFun ℤ (Fin 4)
  let bN := bE.map e11SquareRangeEquiv
  rw [AddSubgroup.index_eq_natAbs_det bE
    e11SquareGeneratedCharacterLattice bN]
  change (bE.det (fun i => (bN i : Fin 4 → ℤ))).natAbs = 16
  have hv : (fun i => (bN i : Fin 4 → ℤ)) =
      e11SquareGeneratorLinearMap ∘ bE := by
    funext i
    rfl
  rw [hv, Module.Basis.det_comp]
  simp only [Module.Basis.det_self, mul_one]
  change (LinearMap.det e11SquareGeneratorLinearMap).natAbs = 16
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin 4))]
  have hm : LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4))
      (Pi.basisFun ℤ (Fin 4)) e11SquareGeneratorLinearMap =
      e11SquareGeneratorMatrix := by
    apply Matrix.mulVec_injective
    funext c
    simp [LinearMap.toMatrix_eq_toMatrix', e11SquareGeneratorLinearMap,
      e11SquareGeneratorMatrix_mulVec]
  rw [hm, e11SquareGeneratorMatrix_det]
  decide

/-- The manuscript's E11 congruence lattice has index exactly `16`. -/
theorem e11CharacterCongruenceLattice_index :
    e11CharacterCongruenceLattice.index = 16 := by
  rw [e11_character_congruence_lattice_eq_square_generated]
  exact e11SquareGeneratedCharacterLattice_index

end E11Paper1

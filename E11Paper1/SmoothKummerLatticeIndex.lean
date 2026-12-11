module

public import E11Paper1.QuadraticKummerLatticeSubgroups

@[expose] public section

namespace E11Paper1

/-!
# Exact indices of the smooth quadratic Kummer lattices

For a nonempty smooth chart, the all-one vector together with the vectors
`2eᵢ` away from one distinguished coordinate gives a square presentation.
This module proves that presentation is injective, identifies its image with
the congruence lattice, and computes the actual subgroup indices in dimensions
one through four.
-/

def smoothSquareGeneratorMap {r : ℕ} (k : Fin r) :
    (Fin r → ℤ) →+ (Fin r → ℤ) where
  toFun c := fun i => if i = k then c k else c k + 2 * c i
  map_zero' := by
    funext i
    simp
  map_add' := by
    intro a b
    funext i
    by_cases hi : i = k
    · simp [hi]
    · simp [hi]
      ring

def smoothSquareGeneratedLattice {r : ℕ} (k : Fin r) :
    AddSubgroup (Fin r → ℤ) :=
  (smoothSquareGeneratorMap k).range

theorem smoothSquareGeneratorMap_injective {r : ℕ} (k : Fin r) :
    Function.Injective (smoothSquareGeneratorMap k) := by
  intro a b hab
  have hk := congrFun hab k
  have hk' : a k = b k := by
    simpa [smoothSquareGeneratorMap] using hk
  funext i
  by_cases hi : i = k
  · simpa [hi] using hk'
  · have hii := congrFun hab i
    simp [smoothSquareGeneratorMap, hi] at hii
    omega

theorem smoothSquareGeneratedLattice_eq_congruence
    {r : ℕ} (k : Fin r) :
    smoothSquareGeneratedLattice k = smoothCharacterCongruenceLattice r := by
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    change SmoothCharacterLatticeCongruenceZ (smoothSquareGeneratorMap k c)
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [smoothSquareGeneratorMap, hi, hj]
  · intro hb
    change SmoothCharacterLatticeCongruenceZ b at hb
    let c : Fin r → ℤ := fun i => if i = k then b k else (b i - b k) / 2
    refine ⟨c, ?_⟩
    funext i
    by_cases hi : i = k
    · simp [smoothSquareGeneratorMap, c, hi]
    · have hparity := hb i k
      simp [smoothSquareGeneratorMap, c, hi]
      omega

noncomputable def smoothSquareGeneratorLinearMap {r : ℕ} (k : Fin r) :
    (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
  AddMonoidHom.toIntLinearMap (smoothSquareGeneratorMap k)

def smoothSquareGeneratorMatrix {r : ℕ} (k : Fin r) :
    Matrix (Fin r) (Fin r) ℤ :=
  fun i j => if j = k then 1 else if i = j then 2 else 0

theorem smoothSquareGenerator_toMatrix {r : ℕ} (k : Fin r) :
    LinearMap.toMatrix (Pi.basisFun ℤ (Fin r)) (Pi.basisFun ℤ (Fin r))
      (smoothSquareGeneratorLinearMap k) = smoothSquareGeneratorMatrix k := by
  ext i j
  simp [smoothSquareGeneratorLinearMap,
    smoothSquareGeneratorMap, smoothSquareGeneratorMatrix, Pi.single_apply,
    eq_comm]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    by_cases hij : i = j <;> simp_all

noncomputable def smoothSquareRangeEquiv {r : ℕ} (k : Fin r) :
    (Fin r → ℤ) ≃ₗ[ℤ] (smoothSquareGeneratedLattice k).toIntSubmodule :=
  LinearEquiv.ofInjective (smoothSquareGeneratorLinearMap k)
    (smoothSquareGeneratorMap_injective k)

theorem smoothSquareGeneratedLattice_index_eq_det
    {r : ℕ} (k : Fin r) :
    (smoothSquareGeneratedLattice k).index =
      (smoothSquareGeneratorMatrix k).det.natAbs := by
  let bE := Pi.basisFun ℤ (Fin r)
  let bN := bE.map (smoothSquareRangeEquiv k)
  rw [AddSubgroup.index_eq_natAbs_det bE (smoothSquareGeneratedLattice k) bN]
  change (bE.det (fun i => (bN i : Fin r → ℤ))).natAbs = _
  have hv : (fun i => (bN i : Fin r → ℤ)) =
      smoothSquareGeneratorLinearMap k ∘ bE := by
    funext i
    rfl
  rw [hv, Module.Basis.det_comp]
  simp only [Module.Basis.det_self, mul_one]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin r)),
    smoothSquareGenerator_toMatrix]

theorem smoothSquareGeneratorMatrix_det_one :
    (smoothSquareGeneratorMatrix (0 : Fin 1)).det = 1 := by decide

theorem smoothSquareGeneratorMatrix_det_two :
    (smoothSquareGeneratorMatrix (0 : Fin 2)).det = 2 := by decide

theorem smoothSquareGeneratorMatrix_det_three :
    (smoothSquareGeneratorMatrix (0 : Fin 3)).det = 4 := by decide

theorem smoothSquareGeneratorMatrix_det_four :
    (smoothSquareGeneratorMatrix (0 : Fin 4)).det = 8 := by decide

theorem smoothCharacterCongruenceLattice_index_one :
    (smoothCharacterCongruenceLattice 1).index = 1 := by
  rw [← smoothSquareGeneratedLattice_eq_congruence (0 : Fin 1),
    smoothSquareGeneratedLattice_index_eq_det,
    smoothSquareGeneratorMatrix_det_one]
  decide

theorem smoothCharacterCongruenceLattice_index_two :
    (smoothCharacterCongruenceLattice 2).index = 2 := by
  rw [← smoothSquareGeneratedLattice_eq_congruence (0 : Fin 2),
    smoothSquareGeneratedLattice_index_eq_det,
    smoothSquareGeneratorMatrix_det_two]
  decide

theorem smoothCharacterCongruenceLattice_index_three :
    (smoothCharacterCongruenceLattice 3).index = 4 := by
  rw [← smoothSquareGeneratedLattice_eq_congruence (0 : Fin 3),
    smoothSquareGeneratedLattice_index_eq_det,
    smoothSquareGeneratorMatrix_det_three]
  decide

theorem smoothCharacterCongruenceLattice_index_four :
    (smoothCharacterCongruenceLattice 4).index = 8 := by
  rw [← smoothSquareGeneratedLattice_eq_congruence (0 : Fin 4),
    smoothSquareGeneratedLattice_index_eq_det,
    smoothSquareGeneratorMatrix_det_four]
  decide

theorem smoothCharacterCongruenceLattice_indices :
    (smoothCharacterCongruenceLattice 1).index = 1 ∧
    (smoothCharacterCongruenceLattice 2).index = 2 ∧
    (smoothCharacterCongruenceLattice 3).index = 4 ∧
    (smoothCharacterCongruenceLattice 4).index = 8 := by
  exact ⟨smoothCharacterCongruenceLattice_index_one,
    smoothCharacterCongruenceLattice_index_two,
    smoothCharacterCongruenceLattice_index_three,
    smoothCharacterCongruenceLattice_index_four⟩

end E11Paper1

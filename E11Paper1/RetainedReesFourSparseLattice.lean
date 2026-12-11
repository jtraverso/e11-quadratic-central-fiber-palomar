module

public import E11Paper1.RetainedReesFourChartIndices
public import E11Paper1.OriginalSectorWholeBaseTriangles

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial
open scoped BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OriginalSectorSparseLattice

def chart : Fin 8 → BZeroSpChart := ![.cA, .cB, .cC, .cD, .m1, .m2, .m3, .m4]

def index (c : Fin 8) : Fin 15 := ⟨c.val, by omega⟩

def rayMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,2; 1,0,0,0; 0,1,0,0; 1,1,1,1]

theorem rayMatrix_det : rayMatrix.det = -1 := by decide +kernel

def quotientRay (r : UniversalSectorFan.Lattice) : Fin 4 → ℤ :=
  ![r 0-r 4, r 1, r 2, r 3]

theorem common_ray (c : Fin 15) :
    UniversalSectorFan.ray c 0 = ![1,0,0,0,1] := by
  fin_cases c <;> decide +kernel

theorem ray_bridge (c : Fin 8) (l : Fin 4) :
    quotientRay (UniversalSectorFan.ray (index c) l.succ) =
      rayMatrix.mulVec (spRayVec (spChartRay (chart c) l)) := by
  fin_cases c <;> fin_cases l <;> decide +kernel

def character : (Fin 4 → ℤ) →+ UniversalSectorFan.Lattice where
  toFun m := ![m 3-m 2, m 0-m 2, m 1-m 2, 2*m 2-m 3, m 2-m 3]
  map_zero' := by ext l; fin_cases l <;> simp
  map_add' m n := by ext l; fin_cases l <;> simp <;> ring

def inverseCharacter : UniversalSectorFan.Lattice →+ (Fin 4 → ℤ) where
  toFun m := ![m 1+m 3-m 4, m 2+m 3-m 4, m 3-m 4, m 3-2*m 4]
  map_zero' := by ext l; fin_cases l <;> simp
  map_add' m n := by ext l; fin_cases l <;> simp <;> ring

theorem character_pair (m : Fin 4 → ℤ) (r : UniversalSectorFan.Lattice) :
    UniversalSectorFan.pair r (character m) =
      spPair m ![r 1, r 2, -r 0-r 1-r 2+2*r 3+r 4, r 0-r 3-r 4] := by
  simp [UniversalSectorFan.pair, character, spPair, Fin.sum_univ_four, Fin.sum_univ_five]
  ring

theorem inverse_character (m : Fin 4 → ℤ) : inverseCharacter (character m) = m := by
  ext l
  fin_cases l <;> simp [inverseCharacter, character] <;> ring

theorem character_decomposition (m : UniversalSectorFan.Lattice) :
    (m 0+m 4) • ![1,0,0,0,0] + character (inverseCharacter m) = m := by
  ext l
  fin_cases l <;> simp [character, inverseCharacter] <;> ring

theorem dual_bridge (c : Fin 8) (l : Fin 4) :
    character (spDual (chart c) l) = UniversalSectorFan.dual (index c) l.succ := by
  fin_cases c <;> fin_cases l <;> decide +kernel

theorem root_character : character spCharS = UniversalSectorFan.character 4 := by
  decide +kernel

end OriginalSectorSparseLattice
end
end E11Paper1.Chart4

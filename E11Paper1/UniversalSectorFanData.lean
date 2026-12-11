module

public import E11Paper1.OriginalSectorFinalCharts

@[expose] public section

/-! The universal fifteen-cone, five-dimensional ambient refinement. The
characters are (x0,x1,x2,-x3,s,B), with x0*x1*x2*(-x3)=s^2*B.
All determinants, dualities and strict support inequalities are kernel checked.
No numerical solver or external certificate is trusted by these proofs. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace UniversalSectorFan

abbrev Lattice := Fin 5 → ℤ
def matrix : Fin 15 → Matrix (Fin 5) (Fin 5) ℤ :=
  ![![![1, 2, 1, 1, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 0, 1, 0, 0], ![0, 2, 1, 1, 1], ![0, 0, 0, 1, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 2, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 1, 0, 1, 1], ![0, 1, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 1, 0, 1, 0], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 1, 0, 0, 0], ![0, 1, 0, 1, 1], ![0, 0, 1, 0, 1], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 0, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 0, 0, 0, 0]], ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0], ![0, 1, 1, 1, 0], ![1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 2, 1, 1], ![0, 1, 0, 0, 0], ![0, 1, 1, 1, 0], ![1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 1, 1], ![0, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 1], ![0, 1, 2, 1, 0], ![0, 1, 1, 1, 0], ![1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 1, 1, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![1, 1, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 2, 1], ![0, 0, 1, 1, 0], ![1, 1, 0, 0, 1]]]

def dual : Fin 15 → Fin 5 → Lattice :=
  ![![![0, 0, 0, 0, 1], ![1, 0, 0, -1, -1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![-1, -1, -1, 2, 1]], ![![0, 0, 0, 0, 1], ![0, 1, 0, -1, 0], ![1, 0, 0, 0, -1], ![0, 0, 1, 0, 0], ![-1, -1, -1, 2, 1]], ![![0, 0, 0, 0, 1], ![0, 0, 1, -1, 0], ![1, 0, 0, 0, -1], ![0, 1, 0, 0, 0], ![-1, -1, -1, 2, 1]], ![![0, 0, 0, 0, 1], ![-1, -1, -1, 1, 1], ![1, 0, 0, 0, -1], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0]], ![![0, 0, 0, 0, 1], ![0, 1, 0, 0, 0], ![-1, 0, 0, 1, 1], ![1, 0, 1, -1, -1], ![0, -1, -1, 1, 0]], ![![0, 0, 0, 0, 1], ![1, 1, 1, -1, -1], ![0, 0, 1, 0, 0], ![0, -1, -1, 1, 0], ![-1, 0, -1, 1, 1]], ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, -1], ![0, -1, 0, 1, 0], ![-1, 0, -1, 1, 1], ![0, 1, 1, -1, 0]], ![![0, 0, 0, 0, 1], ![0, 0, -1, 1, 0], ![-1, -1, -1, 2, 1], ![0, 1, 1, -1, 0], ![1, 0, 1, -1, -1]], ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 0, 0, -1], ![-1, -1, -1, 1, 1], ![-1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 1, 0, -1, -1], ![-1, -1, -1, 2, 1], ![-1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![1, 1, 1, -1, -1], ![-1, -1, 0, 1, 1], ![0, 0, -1, 1, 0], ![-1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, -1], ![0, 0, 1, -1, 0], ![-1, -1, -1, 2, 1], ![-1, 0, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![-1, -1, -1, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![1, 1, 1, 0, -1], ![-1, -1, -1, 1, 1], ![-1, -1, 0, 0, 1]], ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-1, -1, -1, 2, 1], ![1, 1, 1, -1, -1], ![-1, -1, 0, 0, 1]]]

def support : Fin 15 → Lattice :=
  ![![-4, 1, -2, 1, 1], ![-2, -1, -2, 1, -1], ![-3, 0, -4, 2, 0], ![-1, 2, 0, -2, -2], ![-3, 1, -2, 0, 0], ![-2, 1, -1, -1, -1], ![-2, 0, -2, 0, -1], ![-3, 0, -3, 1, 0], ![2, 2, 0, -2, -5], ![-1, -1, -2, 1, -2], ![0, 0, -2, 0, -3], ![0, 0, -4, 2, -3], ![6, 6, 1, -2, -9], ![5, 5, 0, -2, -8], ![1, 1, -4, 2, -4]]

def ray (i : Fin 15) (l : Fin 5) : Lattice := fun k => matrix i k l
def rays (i : Fin 15) : Finset Lattice := Finset.univ.image (ray i)
def pair (r : Lattice) : Lattice →+ ℤ where
  toFun m := ∑ k : Fin 5, m k * r k
  map_zero' := by simp
  map_add' m n := by simp [add_mul, Finset.sum_add_distrib]

theorem det_isUnit (i : Fin 15) : IsUnit (matrix i).det := by
  exact (by decide : ∀ i : Fin 15, IsUnit (matrix i).det) i

theorem dual_pairing (i : Fin 15) (k l : Fin 5) :
    pair (ray i l) (dual i k) = if k = l then 1 else 0 := by
  exact (by decide : ∀ (i : Fin 15) (k l : Fin 5),
    pair (ray i l) (dual i k) = if k = l then 1 else 0) i k l

theorem ray_injective (i : Fin 15) : Function.Injective (ray i) := by
  exact (by decide : ∀ i : Fin 15, Function.Injective (ray i)) i

def character : Fin 6 → Lattice :=
  ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0],
    ![-1,-1,-1,2,1], ![0,0,0,1,0], ![0,0,0,0,1]]

theorem character_nonnegative (i : Fin 15) (v : Fin 6) (l : Fin 5) :
    0 ≤ pair (ray i l) (character v) := by
  exact (by decide : ∀ (i : Fin 15) (v : Fin 6) (l : Fin 5),
    0 ≤ pair (ray i l) (character v)) i v l

theorem character_relation : character 0 + character 1 + character 2 + character 3 =
    2 • character 4 + character 5 := by decide

theorem strict_support (i j : Fin 15) (l : Fin 5) :
    0 ≤ pair (ray i l) (support j - support i) ∧
    (pair (ray i l) (support j - support i) = 0 ↔ ray i l ∈ rays j) := by
  exact (by decide : ∀ (i j : Fin 15) (l : Fin 5),
    0 ≤ pair (ray i l) (support j - support i) ∧
    (pair (ray i l) (support j - support i) = 0 ↔ ray i l ∈ rays j)) i j l

end UniversalSectorFan
end
end E11Paper1

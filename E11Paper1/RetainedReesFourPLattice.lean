module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.UniversalSectorPolynomialCharts
public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapTorus

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
namespace RetainedReesP

def index : BZeroSSChart → Fin 15 | .u1 => 8 | .u2 => 9 | .u3 => 10 | .u4 => 11

def character (m : Fin 3 → ℤ) : UniversalSectorFan.Lattice :=
  ∑ l : Fin 3, m l • UniversalSectorFan.dual 10 (ssI l)

theorem character_dual (c : BZeroSSChart) (l : Fin 3) :
    character (ssDual c l) = UniversalSectorFan.dual (index c) (ssI l) := by
  cases c <;> fin_cases l <;> decide +kernel

theorem sign_dual (c : BZeroSSChart) (l : Fin 3) :
    (ssSign c (ssDual c l) : ℂ) = UniversalSectorFan.coordinateSign (index c) (ssI l) := by
  cases c <;> fin_cases l <;>
    simp [ssSign, ssEps, ssDual, ssI, index, Fin.prod_univ_three, UniversalSectorFan.coordinateSign]

theorem dual_zero (c : BZeroSSChart) : UniversalSectorFan.dual (index c) 0 = UniversalSectorFan.dual 10 0 := by
  cases c <;> simp [index, UniversalSectorFan.dual]
theorem dual_four (c : BZeroSSChart) : UniversalSectorFan.dual (index c) 4 = UniversalSectorFan.dual 10 4 := by
  cases c <;> simp [index, UniversalSectorFan.dual]

theorem sign_zero (c : BZeroSSChart) : UniversalSectorFan.coordinateSign (index c) 0 = 1 := by
  simp [UniversalSectorFan.coordinateSign]
theorem sign_four (c : BZeroSSChart) : UniversalSectorFan.coordinateSign (index c) 4 = 1 := by
  simp [UniversalSectorFan.coordinateSign]
theorem sign_reference (l : Fin 5) : UniversalSectorFan.coordinateSign (index .u3) l = 1 := by
  change UniversalSectorFan.coordinateSign 10 l = 1
  simp [UniversalSectorFan.coordinateSign]

end RetainedReesP
end
end E11Paper1.Chart4

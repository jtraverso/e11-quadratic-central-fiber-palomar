module

public import E11Paper1.UniversalSectorFanData

@[expose] public section

/-! Exact ray labels for comparing the fifteen-chart refinements of all ten
ORIGINAL smooth sectors on their whole common faces. Generated tables are
finite witnesses only: every bridge to the existing matrices is proved by
kernel reduction, without native_decide or external arithmetic assumptions. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option Elab.async false
namespace OriginalSectorFaces

abbrev RayCode := Fin 32
abbrev Signature := Fin 8 → ℤ

def localRay : Fin 14 → UniversalSectorFan.Lattice :=
  ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![0, 0, 2, 1, 0], ![0, 1, 0, 0, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 1, 0], ![0, 2, 0, 1, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0], ![1, 0, 1, 1, 0], ![1, 1, 0, 1, 0], ![2, 0, 0, 1, 0]]

def localCode : Fin 15 → Fin 5 → Fin 14 :=
  ![![9, 13, 12, 11, 10], ![9, 8, 12, 7, 6], ![9, 4, 11, 7, 3], ![9, 1, 10, 6, 3], ![9, 12, 3, 11, 10], ![9, 12, 3, 10, 6], ![9, 12, 3, 6, 7], ![9, 12, 3, 7, 11], ![9, 3, 6, 1, 5], ![9, 7, 8, 6, 5], ![9, 7, 3, 6, 5], ![9, 7, 4, 3, 5], ![9, 5, 2, 1, 0], ![9, 5, 3, 1, 2], ![9, 5, 3, 4, 2]]

def rayData : RayCode → Signature :=
  ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 2, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 0, 0, 1], ![0, 0, 0, 2, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 1], ![0, 0, 1, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 0, 0, 1], ![0, 0, 2, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, 2, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 1], ![1, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 0, 0, 0, 1]]

def sectorCode : Fin 10 → Fin 14 → RayCode :=
  ![![5, 8, 14, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31], ![0, 1, 5, 6, 8, 14, 15, 17, 19, 20, 21, 22, 24, 25], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 19], ![5, 8, 9, 12, 13, 20, 22, 23, 25, 26, 27, 28, 30, 31], ![0, 1, 5, 6, 8, 9, 10, 12, 13, 20, 21, 22, 23, 25], ![5, 8, 9, 12, 13, 14, 17, 18, 19, 26, 27, 28, 29, 31], ![2, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19], ![0, 1, 9, 10, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25], ![0, 1, 2, 3, 4, 9, 10, 11, 13, 14, 15, 16, 18, 19], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]]

def baseWeights (r : UniversalSectorFan.Lattice) : Fin 4 → ℤ :=
  ![r 0, r 1, r 2, -r 0-r 1-r 2+2*r 3+r 4]

/-- Formal coefficients on the ORIGINAL seven rays, together with the same s valuation. -/
def sectorSignature (i : Fin 10) (r : UniversalSectorFan.Lattice) : Signature :=
  fun a => if h : a.val < 7 then
    ∑ k : Fin 4, if originalPencilCone i.succ k = (⟨a.val, h⟩ : GlobalVertex)
      then baseWeights r k else 0
    else r 3

theorem localCode_spec (c : Fin 15) (l : Fin 5) :
    localRay (localCode c l) = UniversalSectorFan.ray c l := by
  fin_cases c <;> fin_cases l <;> decide +kernel

theorem sectorCode_spec (i : Fin 10) (r : Fin 14) :
    rayData (sectorCode i r) = sectorSignature i (localRay r) := by
  fin_cases i <;> fin_cases r <;> decide +kernel

/-- Decode into the actual global base lattice plus the original root coordinate s. -/
def decode (a : Signature) : UniversalSectorFan.Lattice :=
  fun v => if h : v.val < 4 then
    ∑ w : GlobalVertex, a (Fin.castLE (by decide) w) * globalRayCoord w ⟨v.val, h⟩
    else a 7

def liftRay (i : Fin 10) (r : UniversalSectorFan.Lattice) : UniversalSectorFan.Lattice :=
  fun v => if h : v.val < 4 then
    ∑ k : Fin 4, baseWeights r k * globalRayCoord (originalPencilCone i.succ k) ⟨v.val, h⟩
    else r 3

theorem decode_sectorSignature (i : Fin 10) (r : Fin 14) :
    decode (sectorSignature i (localRay r)) = liftRay i (localRay r) := by
  fin_cases i <;> fin_cases r <;> decide +kernel

def rayCode (i : Fin 10) (c : Fin 15) (l : Fin 5) : RayCode := sectorCode i (localCode c l)

theorem rayCode_original (i : Fin 10) (c : Fin 15) (l : Fin 5) :
    decode (rayData (rayCode i c l)) = liftRay i (UniversalSectorFan.ray c l) := by
  rw [rayCode, sectorCode_spec, decode_sectorSignature, localCode_spec]

def raySupport (r : RayCode) : Finset GlobalVertex :=
  Finset.univ.filter (fun w => rayData r (Fin.castLE (by decide) w) ≠ 0)

def sectorRays (i : Fin 10) : Finset GlobalVertex := globalConeVertices (originalPencilCone i.succ)

theorem raySupport_spec (i : Fin 10) (r : Fin 14) : raySupport (sectorCode i r) =
    (Finset.univ.filter fun k : Fin 4 => baseWeights (localRay r) k ≠ 0).image
      (originalPencilCone i.succ) := by
  fin_cases i <;> fin_cases r <;> decide +kernel

theorem baseWeights_nonnegative (c : Fin 15) (l : Fin 5) (k : Fin 4) :
    0 ≤ baseWeights (UniversalSectorFan.ray c l) k := by
  fin_cases c <;> fin_cases l <;> fin_cases k <;> decide +kernel

def chartCodes (i : Fin 10) (c : Fin 15) : Finset RayCode := Finset.univ.image (rayCode i c)

def restrictedCodes (i j : Fin 10) (c : Fin 15) : Finset RayCode :=
  (chartCodes i c).filter (fun r => raySupport r ⊆ sectorRays j)

/-- A containing chart on the other side, including every boundary ray of the common face. -/
def matchingChart : Fin 10 → Fin 10 → Fin 15 → Fin 15 :=
  ![![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 1, 2, 1, 2, 7, 1, 2, 0, 7, 1, 14, 11, 9], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0], ![0, 1, 0, 3, 0, 5, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 14, 2, 0], ![0, 0, 1, 3, 5, 3, 1, 1, 3, 0, 1, 1, 12, 8, 9], ![0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 14, 2, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 8, 9], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0]], ![![9, 11, 8, 8, 9, 9, 10, 10, 12, 14, 13, 13, 12, 12, 12], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 1, 3, 1, 3, 5, 1, 3, 0, 5, 1, 12, 8, 9], ![9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 1, 3, 0, 0, 0, 1, 1, 8, 9, 8, 8, 12, 12, 12], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 12, 14], ![0, 1, 0, 3, 0, 5, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 12, 3, 0], ![0, 0, 1, 3, 1, 1, 1, 1, 3, 0, 1, 1, 12, 8, 9]], ![![14, 13, 12, 12, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12], ![9, 11, 8, 8, 9, 10, 10, 9, 13, 14, 13, 12, 12, 12, 12], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 3, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12], ![0, 2, 0, 3, 0, 2, 2, 0, 13, 14, 13, 12, 12, 12, 12], ![9, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12], ![0, 2, 3, 0, 0, 0, 2, 4, 12, 14, 13, 13, 12, 12, 12], ![9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 8, 8], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 1, 2, 3, 2, 3, 6, 2, 8, 9, 10, 11, 12, 13, 14]], ![![0, 1, 0, 3, 0, 5, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 14, 2, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 1, 2, 1, 2, 7, 1, 2, 0, 7, 1, 14, 11, 9], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 0, 1, 2, 1, 1, 1, 1, 2, 0, 1, 1, 14, 11, 9], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 12, 14], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 8, 9], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0]], ![![9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 12, 12], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 0, 1, 3, 1, 1, 1, 1, 3, 0, 1, 1, 12, 8, 9], ![9, 11, 8, 8, 9, 9, 10, 10, 12, 14, 13, 13, 12, 12, 12], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 2, 3, 0, 0, 0, 2, 2, 12, 14, 13, 13, 12, 12, 12], ![0, 1, 2, 0, 0, 0, 1, 1, 8, 9, 9, 11, 12, 12, 14], ![0, 2, 0, 3, 0, 4, 2, 0, 13, 14, 13, 12, 12, 12, 12], ![0, 1, 0, 3, 0, 1, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![0, 0, 1, 3, 1, 3, 5, 1, 3, 0, 5, 1, 12, 8, 9]], ![![0, 2, 0, 3, 0, 4, 2, 0, 13, 14, 13, 12, 12, 12, 12], ![0, 1, 0, 2, 0, 1, 1, 0, 11, 9, 9, 8, 14, 11, 8], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 0, 1, 2, 1, 1, 1, 1, 2, 0, 1, 1, 14, 11, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 1, 2, 1, 2, 7, 1, 2, 0, 7, 1, 14, 11, 9], ![0, 1, 2, 0, 0, 0, 1, 1, 8, 9, 9, 11, 12, 12, 14], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 8, 9], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 9, 1, 0]], ![![14, 12, 13, 12, 13, 12, 12, 13, 12, 12, 12, 12, 12, 12, 12], ![9, 8, 11, 8, 9, 8, 8, 9, 8, 8, 8, 11, 12, 12, 14], ![0, 0, 1, 2, 7, 2, 1, 1, 2, 0, 1, 1, 14, 11, 9], ![0, 2, 3, 0, 0, 0, 2, 2, 12, 14, 13, 13, 12, 12, 12], ![0, 1, 2, 0, 0, 0, 1, 1, 8, 9, 9, 11, 12, 12, 14], ![9, 11, 8, 8, 9, 9, 10, 10, 12, 14, 13, 13, 12, 12, 12], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![9, 11, 8, 8, 9, 9, 9, 9, 12, 14, 12, 12, 12, 12, 12], ![0, 1, 0, 2, 0, 7, 1, 0, 11, 9, 9, 8, 14, 11, 8], ![0, 0, 1, 2, 1, 2, 7, 1, 2, 0, 7, 1, 14, 11, 9]], ![![9, 11, 8, 8, 9, 9, 9, 9, 12, 14, 12, 12, 12, 12, 12], ![0, 1, 0, 3, 0, 5, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 12, 3, 0], ![9, 8, 11, 8, 9, 8, 8, 9, 8, 8, 8, 11, 12, 12, 14], ![0, 0, 1, 3, 5, 3, 1, 1, 3, 0, 1, 1, 12, 8, 9], ![0, 1, 2, 0, 0, 0, 1, 1, 8, 9, 9, 11, 12, 12, 14], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 1, 3, 1, 3, 5, 1, 3, 0, 5, 1, 12, 8, 9], ![0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 12, 3, 0]], ![![14, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], ![9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 8, 8], ![0, 0, 2, 3, 4, 3, 2, 2, 3, 0, 2, 2, 12, 13, 14], ![0, 2, 0, 0, 0, 0, 0, 0, 12, 14, 12, 12, 12, 12, 12], ![0, 1, 0, 3, 0, 1, 1, 0, 8, 9, 8, 8, 12, 8, 8], ![9, 11, 8, 8, 9, 9, 9, 9, 12, 14, 12, 12, 12, 12, 12], ![0, 1, 3, 0, 0, 0, 1, 5, 8, 9, 8, 8, 12, 12, 12], ![9, 11, 8, 8, 9, 10, 10, 9, 13, 14, 13, 12, 12, 12, 12], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], ![0, 0, 2, 3, 2, 3, 4, 2, 3, 0, 4, 2, 12, 13, 14]], ![![0, 3, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12], ![0, 2, 0, 3, 0, 2, 2, 0, 13, 14, 13, 12, 12, 12, 12], ![0, 1, 2, 3, 2, 3, 6, 2, 8, 9, 10, 11, 12, 13, 14], ![14, 13, 12, 12, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12], ![9, 11, 8, 8, 9, 10, 10, 9, 13, 14, 13, 12, 12, 12, 12], ![14, 13, 12, 12, 13, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12], ![9, 11, 8, 8, 9, 9, 10, 10, 12, 14, 13, 13, 12, 12, 12], ![14, 12, 12, 13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12], ![9, 8, 11, 8, 10, 8, 8, 10, 8, 8, 8, 11, 12, 13, 14], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]]]

theorem matchingChart_spec (i j : Fin 10) (c : Fin 15) :
    restrictedCodes i j c ⊆ restrictedCodes j i (matchingChart i j c) := by
  fin_cases i <;> fin_cases j <;> fin_cases c <;> decide +kernel

end OriginalSectorFaces
end
end E11Paper1

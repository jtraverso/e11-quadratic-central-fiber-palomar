module

public import E11Paper1.OriginalSectorSignedCharacters
public import E11Paper1.OriginalPencilFaceTransitions

@[expose] public section

/-! Actual Cartier units on complete ambient faces. Their exponents have
zero pairing with every ray of the ORIGINAL common face. The coefficient
unit therefore exists in the intrinsic face ring itself. -/

namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace OriginalSectorCartier
open OriginalSectorFaces OriginalSectorSigned

theorem pairing_extend (i : Fin 10) (r : UniversalSectorFan.Lattice)
    (m : GlobalLatticePoint) :
    UniversalSectorFan.pair (liftRay i r) (extend m) = ∑ k : Fin 4,
      baseWeights r k * originalCharacterRayPairingHom (originalPencilCone i.succ k) m := by
  simp [UniversalSectorFan.pair, liftRay, extend, baseWeights,
    originalCharacterRayPairingHom, globalPairing, Fin.sum_univ_five, Fin.sum_univ_four]
  ring

theorem cartier_zero (i j : Fin 10) (f : Finset RayCode)
    (hf : f ∈ facesOn i (sectorRays j)) :
    ∀ r ∈ globalRays f, UniversalSectorFan.pair r (shift i - shift j) = 0 := by
  intro r hr
  obtain ⟨c, hc, hj⟩ := (mem_facesOn i _ f).mp hf
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp (hc ha)
  rw [rayCode_original]
  change UniversalSectorFan.pair (liftRay i (UniversalSectorFan.ray c l))
    (extend (originalPencilCartierShift i.succ) - extend (originalPencilCartierShift j.succ)) = 0
  rw [← map_sub, pairing_extend]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : originalPencilCone i.succ k ∈ sectorRays j
  · rw [map_sub,
      originalPencilCartierShift_on_ray i.succ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩),
      originalPencilCartierShift_on_ray j.succ _ hk]
    simp
  · have hz : faceWeight i j c l = 0 := (faceWeight_zero i j c l).mpr (hj _ ha)
    rw [(faceWeight_original i j c l).mp hz k hk, zero_mul]

abbrev FaceRing (f : Finset RayCode) :=
  AddMonoidAlgebra ℂ (UniversalSectorFan.dualMonoid (globalRays f))

def unitExponent (i j : Fin 10) (f : Finset RayCode) (hf : f ∈ facesOn i (sectorRays j)) :
    UniversalSectorFan.dualMonoid (globalRays f) :=
  ⟨shift i - shift j, fun r hr => le_of_eq (cartier_zero i j f hf r hr).symm⟩

def inverseUnitExponent (i j : Fin 10) (f : Finset RayCode) (hf : f ∈ facesOn i (sectorRays j)) :
    UniversalSectorFan.dualMonoid (globalRays f) :=
  ⟨shift j - shift i, by
    intro r hr
    have h := cartier_zero i j f hf r hr
    have he : shift j - shift i = -(shift i - shift j) := by abel
    rw [he, map_neg, h, neg_zero]
    ⟩

def unit (i j : Fin 10) (f : Finset RayCode) (hf : f ∈ facesOn i (sectorRays j)) :
    (FaceRing f)ˣ where
  val := AddMonoidAlgebra.single (unitExponent i j f hf) 1
  inv := AddMonoidAlgebra.single (inverseUnitExponent i j f hf) 1
  val_inv := by
    have h : unitExponent i j f hf + inverseUnitExponent i j f hf = 0 := by
      apply Subtype.ext
      change (shift i - shift j) + (shift j - shift i) = 0
      abel
    rw [AddMonoidAlgebra.single_mul_single, h, one_mul, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [mul_comm]
    have h : unitExponent i j f hf + inverseUnitExponent i j f hf = 0 := by
      apply Subtype.ext
      change (shift i - shift j) + (shift j - shift i) = 0
      abel
    rw [AddMonoidAlgebra.single_mul_single, h, one_mul, AddMonoidAlgebra.one_def]

theorem unit_embed (i j : Fin 10) (f : Finset RayCode) (hf : f ∈ facesOn i (sectorRays j)) :
    UniversalSectorFan.embed (globalRays f) (unit i j f hf : FaceRing f) =
      AddMonoidAlgebra.single (shift i - shift j) 1 := UniversalSectorFan.embed_single _ _ _

end OriginalSectorCartier
end
end E11Paper1

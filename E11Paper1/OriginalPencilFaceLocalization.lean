module

public import E11Paper1.AddSemigroupFaceLocalization
public import E11Paper1.OriginalPencilConeCharts

@[expose] public section

namespace E11Paper1
noncomputable section
open scoped BigOperators
open CategoryTheory AlgebraicGeometry
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

/-! ALL faces of ALL eleven original cones, including the index-two E11 cone.
The actual integral dual algebra of the selected rays is proved to be a
principal localization of the original chart. No global gluing is assumed. -/

def originalCharacterRayPairingHom (v : GlobalVertex) : GlobalLatticePoint →+ ℤ where
  toFun m := globalPairing m (globalRayCoord v)
  map_zero' := by simp [globalPairing]
  map_add' m n := by simp [globalPairing]; ring

theorem originalCharacterRayPairing_matrix (i : Fin 11)
    (m : GlobalLatticePoint) (k : Fin 4) :
    originalCharacterRayPairingHom (originalPencilCone i k) m =
      Matrix.mulVec (globalConeMatrix (originalPencilCone i)).transpose m k := by
  simp [originalCharacterRayPairingHom, globalPairing, Matrix.mulVec,
    globalConeMatrix, dotProduct, Fin.sum_univ_succ]
  ring

def originalPencilRayDualMonoid (rays : Finset GlobalVertex) :
    AddSubmonoid GlobalLatticePoint where
  carrier := {m | ∀ v ∈ rays, 0 ≤ originalCharacterRayPairingHom v m}
  zero_mem' := by simp
  add_mem' := by
    intro m n hm hn v hv
    rw [map_add]
    exact add_nonneg (hm v hv) (hn v hv)

def OriginalPencilFaceMonoid (i : Fin 11) (face : Finset (Fin 4)) :=
  originalPencilRayDualMonoid (face.image (originalPencilCone i))

theorem mem_originalPencilFaceMonoid_iff (i : Fin 11) (face : Finset (Fin 4))
    (m : GlobalLatticePoint) :
    m ∈ OriginalPencilFaceMonoid i face ↔
      ∀ k ∈ face, 0 ≤ originalCharacterRayPairingHom (originalPencilCone i k) m := by
  constructor
  · intro hm k hk
    exact hm _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · intro hm v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact hm k hk

/-- Twice each dual basis vector: integral even for the determinant-two cone.
This explicit table is checked against the ORIGINAL ray matrices below. -/
def originalPencilDualDoubleGenerators : Fin 11 → Fin 4 → GlobalLatticePoint :=
  ![![![2, -2, -2, 1], ![0, 2, 0, -1], ![0, 0, 2, -1], ![0, 0, 0, 1]], ![![2, -2, -2, 2], ![0, 2, 0, -2], ![0, 0, 2, -2], ![0, 0, 0, -2]], ![![2, 0, -2, 0], ![0, 0, 2, -2], ![2, -2, -2, 0], ![-2, 2, 2, -2]], ![![2, 0, 0, -2], ![2, -2, -2, 0], ![-2, 0, 2, 0], ![0, 2, 0, -2]], ![![2, -2, 0, 0], ![0, 2, -2, 0], ![0, 0, -2, 2], ![0, 0, -4, 2]], ![![2, 0, -2, 0], ![0, 0, -2, 2], ![2, -2, -4, 2], ![-2, 2, 0, 0]], ![![2, 0, -2, 0], ![0, -2, 2, 0], ![0, -2, 0, 2], ![0, -4, 0, 2]], ![![2, -2, 0, 0], ![0, -2, 0, 2], ![2, -4, -2, 2], ![-2, 0, 2, 0]], ![![2, 0, -2, 0], ![-2, 2, 4, -2], ![-2, 2, 2, 0], ![-4, 4, 4, -2]], ![![0, 2, 2, -2], ![-2, 2, 2, 0], ![-2, 0, 2, 0], ![-2, 4, 2, -2]], ![![-2, 0, 0, 2], ![0, -2, -2, 2], ![-2, 0, 2, 0], ![-2, 2, 0, 0]]]

theorem originalPencilDualDoubleGenerators_pairing
    (i : Fin 11) (k l : Fin 4) :
    originalCharacterRayPairingHom (originalPencilCone i l)
      (originalPencilDualDoubleGenerators i k) = if k = l then 2 else 0 := by
  exact (by decide : ∀ (i : Fin 11) (k l : Fin 4),
    originalCharacterRayPairingHom (originalPencilCone i l)
      (originalPencilDualDoubleGenerators i k) = if k = l then 2 else 0) i k l

def originalPencilFaceSeparator (i : Fin 11) (face : Finset (Fin 4)) :
    GlobalLatticePoint :=
  ∑ k ∈ faceᶜ, originalPencilDualDoubleGenerators i k

theorem originalPencilFaceSeparator_pairing (i : Fin 11)
    (face : Finset (Fin 4)) (k : Fin 4) :
    originalCharacterRayPairingHom (originalPencilCone i k)
      (originalPencilFaceSeparator i face) = if k ∈ face then 0 else 2 := by
  classical
  rw [originalPencilFaceSeparator, map_sum]
  simp [originalPencilDualDoubleGenerators_pairing]

def originalPencilFaceDenominatorExponent (i : Fin 11) (face : Finset (Fin 4)) :
    OriginalPencilConeMonoid i :=
  ⟨originalPencilFaceSeparator i face, by
    intro k
    rw [← originalCharacterRayPairing_matrix, originalPencilFaceSeparator_pairing]
    split_ifs <;> norm_num⟩

theorem originalPencilFace_negative_separator (i : Fin 11)
    (face : Finset (Fin 4)) :
    -originalPencilFaceSeparator i face ∈ OriginalPencilFaceMonoid i face := by
  rw [mem_originalPencilFaceMonoid_iff]
  intro k hk
  rw [map_neg, originalPencilFaceSeparator_pairing, if_pos hk]
  simp

def originalPencilFaceClearingPower (i : Fin 11) (m : GlobalLatticePoint) : ℕ :=
  ∑ k : Fin 4, Int.natAbs (originalCharacterRayPairingHom (originalPencilCone i k) m)

theorem originalPencilFaceClearingPower_bounds (i : Fin 11)
    (m : GlobalLatticePoint) (k : Fin 4) :
    -originalCharacterRayPairingHom (originalPencilCone i k) m ≤
      (originalPencilFaceClearingPower i m : ℤ) := by
  have hnat : Int.natAbs (originalCharacterRayPairingHom (originalPencilCone i k) m) ≤
      originalPencilFaceClearingPower i m := by
    unfold originalPencilFaceClearingPower
    exact Finset.single_le_sum
      (f := fun l => Int.natAbs (originalCharacterRayPairingHom (originalPencilCone i l) m))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  calc
    -originalCharacterRayPairingHom (originalPencilCone i k) m ≤
        |originalCharacterRayPairingHom (originalPencilCone i k) m| := neg_le_abs _
    _ = (Int.natAbs (originalCharacterRayPairingHom (originalPencilCone i k) m) : ℤ) :=
      (Int.natCast_natAbs _).symm
    _ ≤ (originalPencilFaceClearingPower i m : ℤ) := by exact_mod_cast hnat

theorem originalPencilFace_clearing (i : Fin 11) (face : Finset (Fin 4))
    (m : OriginalPencilFaceMonoid i face) :
    m.val + originalPencilFaceClearingPower i m.val •
      originalPencilFaceSeparator i face ∈ OriginalPencilConeMonoid i := by
  intro k
  rw [← originalCharacterRayPairing_matrix, map_add, map_nsmul,
    originalPencilFaceSeparator_pairing]
  by_cases hk : k ∈ face
  · rw [if_pos hk, nsmul_zero, add_zero]
    exact (mem_originalPencilFaceMonoid_iff i face m.val).mp m.property k hk
  · rw [if_neg hk]
    have hb := originalPencilFaceClearingPower_bounds i m.val k
    have hn := Int.natCast_nonneg (originalPencilFaceClearingPower i m.val)
    simp only [nsmul_eq_mul]
    omega

def originalPencilFaceLocalizationData (i : Fin 11) (face : Finset (Fin 4)) :
    AddSemigroupLocalizationData (OriginalPencilConeMonoid i) (OriginalPencilFaceMonoid i face) where
  inclusion := by
    intro m hm
    rw [mem_originalPencilFaceMonoid_iff]
    intro k _
    rw [originalCharacterRayPairing_matrix]
    exact hm k
  denominator := originalPencilFaceDenominatorExponent i face
  negative_mem := originalPencilFace_negative_separator i face
  clearing := fun m => ⟨originalPencilFaceClearingPower i m.val, originalPencilFace_clearing i face m⟩

abbrev OriginalPencilFaceAlgebra (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :=
  AddMonoidAlgebra R (OriginalPencilFaceMonoid i face)

def originalPencilFaceRestriction (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    AddMonoidAlgebra R (OriginalPencilConeMonoid i) →+* OriginalPencilFaceAlgebra R i face :=
  addSemigroupFaceMap R (originalPencilFaceLocalizationData i face)

def originalPencilFaceDenominator (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    AddMonoidAlgebra R (OriginalPencilConeMonoid i) :=
  addSemigroupDenominator R (originalPencilFaceLocalizationData i face)

def originalPencilFaceLocalizationEquiv (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    Localization.Away (originalPencilFaceDenominator R i face) ≃+*
      OriginalPencilFaceAlgebra R i face :=
  addSemigroupFaceLocalizationEquiv R (originalPencilFaceLocalizationData i face)

theorem originalPencilFaceLocalizationEquiv_comp (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    (originalPencilFaceLocalizationEquiv R i face).toRingHom.comp
      (algebraMap (AddMonoidAlgebra R (OriginalPencilConeMonoid i))
        (Localization.Away (originalPencilFaceDenominator R i face))) =
      originalPencilFaceRestriction R i face :=
  addSemigroupFaceLocalizationEquiv_comp R (originalPencilFaceLocalizationData i face)

theorem originalPencilFaceRestriction_single (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) (m : OriginalPencilConeMonoid i) (c : R) :
    originalPencilFaceRestriction R i face (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single
        (addSemigroupInclusion (originalPencilFaceLocalizationData i face) m) c := by
  change AddMonoidAlgebra.mapDomain
    (addSemigroupInclusion (originalPencilFaceLocalizationData i face))
    (AddMonoidAlgebra.single m c) = _
  exact AddMonoidAlgebra.mapDomain_single

def originalPencilFaceSpecIso (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    Spec (CommRingCat.of (OriginalPencilFaceAlgebra R i face)) ≅
      Spec (CommRingCat.of (Localization.Away (originalPencilFaceDenominator R i face))) :=
  Scheme.Spec.mapIso (originalPencilFaceLocalizationEquiv R i face).toCommRingCatIso.op

def originalPencilFaceOpen (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    Spec (CommRingCat.of (OriginalPencilFaceAlgebra R i face)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R (OriginalPencilConeMonoid i))) :=
  (originalPencilFaceSpecIso R i face).hom ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (AddMonoidAlgebra R (OriginalPencilConeMonoid i))
        (Localization.Away (originalPencilFaceDenominator R i face))))

instance originalPencilFaceOpen_isOpenImmersion (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    IsOpenImmersion (originalPencilFaceOpen R i face) := by
  unfold originalPencilFaceOpen
  infer_instance

theorem originalPencilFaceOpen_eq_restriction (R : Type*) [CommRing R]
    (i : Fin 11) (face : Finset (Fin 4)) :
    originalPencilFaceOpen R i face =
      Spec.map (CommRingCat.ofHom (originalPencilFaceRestriction R i face)) := by
  change Spec.map (CommRingCat.ofHom
      (originalPencilFaceLocalizationEquiv R i face).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap (AddMonoidAlgebra R (OriginalPencilConeMonoid i))
        (Localization.Away (originalPencilFaceDenominator R i face)))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact originalPencilFaceLocalizationEquiv_comp R i face

end
end E11Paper1

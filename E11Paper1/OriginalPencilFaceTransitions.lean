module

public import E11Paper1.OriginalPencilFaceLocalization

@[expose] public section

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry
open scoped BigOperators
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

/-! Transitions on the dual of the ORIGINAL common ray set, not only the torus.
Actual cone inclusions are principal localizations. This module does not
assert geometric cone-intersection equality, global gluing or coverage. -/

def originalPencilRayFacePositions (i : Fin 11) (rays : Finset GlobalVertex) :
    Finset (Fin 4) :=
  Finset.univ.filter fun k => originalPencilCone i k ∈ rays

theorem originalPencilRayFacePositions_image (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    (originalPencilRayFacePositions i rays).image (originalPencilCone i) = rays := by
  ext v
  constructor
  · intro hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hk).2
  · intro hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hr hv)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

def originalPencilRayFaceLocalizationData (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    AddSemigroupLocalizationData (OriginalPencilConeMonoid i) (originalPencilRayDualMonoid rays) where
  inclusion := by
    intro m hm v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hr hv)
    rw [originalCharacterRayPairing_matrix]
    exact hm k
  denominator := originalPencilFaceDenominatorExponent i (originalPencilRayFacePositions i rays)
  negative_mem := by
    have h := originalPencilFace_negative_separator i (originalPencilRayFacePositions i rays)
    change _ ∈ originalPencilRayDualMonoid
      ((originalPencilRayFacePositions i rays).image (originalPencilCone i)) at h
    rw [originalPencilRayFacePositions_image i rays hr] at h
    exact h
  clearing := fun m => ⟨originalPencilFaceClearingPower i m.val,
    originalPencilFace_clearing i (originalPencilRayFacePositions i rays)
      ⟨m.val, by
        change m.val ∈ originalPencilRayDualMonoid
          ((originalPencilRayFacePositions i rays).image (originalPencilCone i))
        rw [originalPencilRayFacePositions_image i rays hr]
        exact m.property⟩⟩

def originalPencilRayFaceRestriction (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    OriginalPencilConeAlgebra i →+* AddMonoidAlgebra ℂ (originalPencilRayDualMonoid rays) :=
  addSemigroupFaceMap ℂ (originalPencilRayFaceLocalizationData i rays hr)

theorem originalPencilRayFaceRestriction_single (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i))
    (m : OriginalPencilConeMonoid i) (c : ℂ) :
    originalPencilRayFaceRestriction i rays hr (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single
        (addSemigroupInclusion (originalPencilRayFaceLocalizationData i rays hr) m) c := by
  change AddMonoidAlgebra.mapDomain
    (addSemigroupInclusion (originalPencilRayFaceLocalizationData i rays hr))
    (AddMonoidAlgebra.single m c) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem originalPencilRayFaceRestriction_isOpenImmersion (i : Fin 11)
    (rays : Finset GlobalVertex) (hr : rays ⊆ globalConeVertices (originalPencilCone i)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (originalPencilRayFaceRestriction i rays hr))) := by
  let d := originalPencilRayFaceLocalizationData i rays hr
  let e := addSemigroupFaceLocalizationEquiv ℂ d
  have he := addSemigroupFaceLocalizationEquiv_comp ℂ d
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (addSemigroupFaceMap ℂ d)))
  rw [← he, CommRingCat.ofHom_comp, Spec.map_comp]
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  infer_instance

def originalPencilCommonRays (i j : Fin 11) : Finset GlobalVertex :=
  globalConeVertices (originalPencilCone i) ∩ globalConeVertices (originalPencilCone j)

abbrev OriginalPencilCommonFaceAlgebra (i j : Fin 11) :=
  AddMonoidAlgebra ℂ (originalPencilRayDualMonoid (originalPencilCommonRays i j))

def originalPencilCommonFaceLeft (i j : Fin 11) :
    OriginalPencilConeAlgebra i →+* OriginalPencilCommonFaceAlgebra i j :=
  originalPencilRayFaceRestriction i (originalPencilCommonRays i j) Finset.inter_subset_left

def originalPencilCommonFaceRight (i j : Fin 11) :
    OriginalPencilConeAlgebra j →+* OriginalPencilCommonFaceAlgebra i j :=
  originalPencilRayFaceRestriction j (originalPencilCommonRays i j) Finset.inter_subset_right

theorem originalPencilCommonFaceLeft_isOpenImmersion (i j : Fin 11) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (originalPencilCommonFaceLeft i j))) :=
  originalPencilRayFaceRestriction_isOpenImmersion i _ _

theorem originalPencilCommonFaceRight_isOpenImmersion (i j : Fin 11) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (originalPencilCommonFaceRight i j))) :=
  originalPencilRayFaceRestriction_isOpenImmersion j _ _

theorem originalPencilCartierShift_on_ray (i : Fin 11) (v : GlobalVertex)
    (hv : v ∈ globalConeVertices (originalPencilCone i)) :
    originalCharacterRayPairingHom v (originalPencilCartierShift i) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  rw [originalCharacterRayPairing_matrix]
  exact originalPencilCartierShift_pairing i k

def originalPencilCommonFaceUnitExponent (i j : Fin 11) :
    originalPencilRayDualMonoid (originalPencilCommonRays i j) :=
  ⟨originalPencilCartierShift i - originalPencilCartierShift j, by
    intro v hv
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    rw [map_sub, originalPencilCartierShift_on_ray i v hi,
      originalPencilCartierShift_on_ray j v hj]
    norm_num⟩

def originalPencilCommonFaceInverseUnitExponent (i j : Fin 11) :
    originalPencilRayDualMonoid (originalPencilCommonRays i j) :=
  ⟨originalPencilCartierShift j - originalPencilCartierShift i, by
    intro v hv
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hv
    rw [map_sub, originalPencilCartierShift_on_ray j v hj,
      originalPencilCartierShift_on_ray i v hi]
    norm_num⟩

def originalPencilCommonFaceTransitionUnit (i j : Fin 11) :
    (OriginalPencilCommonFaceAlgebra i j)ˣ where
  val := AddMonoidAlgebra.single (originalPencilCommonFaceUnitExponent i j) 1
  inv := AddMonoidAlgebra.single (originalPencilCommonFaceInverseUnitExponent i j) 1
  val_inv := by
    have h : originalPencilCommonFaceUnitExponent i j +
        originalPencilCommonFaceInverseUnitExponent i j = 0 := by
      apply Subtype.ext
      change (_ - _) + (_ - _) = 0
      abel
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]
  inv_val := by
    have h : originalPencilCommonFaceInverseUnitExponent i j +
        originalPencilCommonFaceUnitExponent i j = 0 := by
      apply Subtype.ext
      change (_ - _) + (_ - _) = 0
      abel
    simp [AddMonoidAlgebra.single_mul_single, h, AddMonoidAlgebra.one_def]

theorem originalPencilCommonFaceTransition_central (i j : Fin 11) :
    originalPencilCommonFaceLeft i j (originalPencilCentralSection i) =
      (originalPencilCommonFaceTransitionUnit i j : OriginalPencilCommonFaceAlgebra i j) *
        originalPencilCommonFaceRight i j (originalPencilCentralSection j) := by
  simp only [originalPencilCommonFaceLeft, originalPencilCommonFaceRight,
    originalPencilCentralSection, originalPencilCommonFaceTransitionUnit]
  erw [originalPencilRayFaceRestriction_single, originalPencilRayFaceRestriction_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  change originalPencilCartierShift i =
    (originalPencilCartierShift i - originalPencilCartierShift j) + originalPencilCartierShift j
  exact (sub_add_cancel _ _).symm

theorem originalPencilCommonFaceTransition_sparse (i j : Fin 11) :
    originalPencilCommonFaceLeft i j (originalPencilSparseSection i) =
      (originalPencilCommonFaceTransitionUnit i j : OriginalPencilCommonFaceAlgebra i j) *
        originalPencilCommonFaceRight i j (originalPencilSparseSection j) := by
  rw [originalPencilSparseSection, originalPencilSparseSection, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [originalPencilCommonFaceLeft, originalPencilCommonFaceRight,
    originalPencilCommonFaceTransitionUnit]
  erw [originalPencilRayFaceRestriction_single, originalPencilRayFaceRestriction_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  change deltaVertexCoord v + originalPencilCartierShift i =
    (originalPencilCartierShift i - originalPencilCartierShift j) +
      (deltaVertexCoord v + originalPencilCartierShift j)
  abel

def originalPencilCommonFaceLeftPolynomial (i j : Fin 11) :
    Polynomial (OriginalPencilCommonFaceAlgebra i j) :=
  (rawAffinePencilPolynomial (originalPencilCentralSection i)
    (originalPencilSparseSection i)).map (originalPencilCommonFaceLeft i j)

def originalPencilCommonFaceRightPolynomial (i j : Fin 11) :
    Polynomial (OriginalPencilCommonFaceAlgebra i j) :=
  (rawAffinePencilPolynomial (originalPencilCentralSection j)
    (originalPencilSparseSection j)).map (originalPencilCommonFaceRight i j)

theorem originalPencilCommonFacePolynomial_transition (i j : Fin 11) :
    originalPencilCommonFaceLeftPolynomial i j =
      C (originalPencilCommonFaceTransitionUnit i j : OriginalPencilCommonFaceAlgebra i j) *
        originalPencilCommonFaceRightPolynomial i j := by
  unfold originalPencilCommonFaceLeftPolynomial originalPencilCommonFaceRightPolynomial
    rawAffinePencilPolynomial
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [originalPencilCommonFaceTransition_central, originalPencilCommonFaceTransition_sparse]
  simp only [map_mul]
  ring

theorem originalPencilCommonFaceIdeal_eq (i j : Fin 11) :
    Ideal.span {originalPencilCommonFaceLeftPolynomial i j} =
      Ideal.span {originalPencilCommonFaceRightPolynomial i j} := by
  rw [originalPencilCommonFacePolynomial_transition]
  exact Ideal.span_singleton_mul_left_unit
    ((originalPencilCommonFaceTransitionUnit i j).isUnit.map C) _

def originalPencilCommonFacePencilEquiv (i j : Fin 11) :
    (Polynomial (OriginalPencilCommonFaceAlgebra i j) ⧸
      Ideal.span {originalPencilCommonFaceLeftPolynomial i j}) ≃ₐ[OriginalPencilCommonFaceAlgebra i j]
    (Polynomial (OriginalPencilCommonFaceAlgebra i j) ⧸
      Ideal.span {originalPencilCommonFaceRightPolynomial i j}) :=
  Ideal.quotientEquivAlgOfEq _ (originalPencilCommonFaceIdeal_eq i j)

theorem originalPencilCommonFacePencilEquiv_mk (i j : Fin 11)
    (f : Polynomial (OriginalPencilCommonFaceAlgebra i j)) :
    originalPencilCommonFacePencilEquiv i j (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ f :=
  Ideal.quotientEquivAlgOfEq_mk _ _ f

end
end E11Paper1


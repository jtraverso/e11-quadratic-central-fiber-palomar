module

public import E11Paper1.E11ToricBoundaryTransition

@[expose] public section

namespace E11Paper1

noncomputable section

/-- Indicator of one global ray, expressed in the character lattice of a
chart. This is zero when the ray does not occur in that chart. -/
def e11AffineChartRayCharacter (i : E11AffineChartIndex) (r : RefinedRay) : Fin 4 → ℤ :=
  (e11AffineChartPairingEquiv i).symm
    (fun k => if e11AffineChartGlobalCell i k = r then 1 else 0)

theorem e11AffineChartPairingEquiv_rayCharacter (i : E11AffineChartIndex) (r : RefinedRay) :
    e11AffineChartPairingEquiv i (e11AffineChartRayCharacter i r) =
      fun k => if e11AffineChartGlobalCell i k = r then 1 else 0 :=
  (e11AffineChartPairingEquiv i).apply_symm_apply _

theorem e11AffineChartRayCharacter_pairing
    (i : E11AffineChartIndex) (r : RefinedRay) (k : Fin 4) :
    refinedRayCharacterPairing (e11AffineChartRayCharacter i r) (e11AffineChartGlobalCell i k) =
      if e11AffineChartGlobalCell i k = r then 1 else 0 := by
  have h := congrFun (e11AffineChartPairingEquiv_rayCharacter i r) k
  rw [e11AffineChartPairingEquiv_apply] at h
  simpa [e11AffineChartMatrix_eq_globalCellMatrix, Matrix.mulVec, Matrix.transpose_apply,
    globalRefinedCellLatticeMatrix, dotProduct, refinedRayCharacterPairing] using h

theorem e11AffineChartRayCharacter_pairing_of_mem_face
    (i : E11AffineChartIndex) (r : RefinedRay) (face : Finset (Fin 4)) (a : RefinedRay)
    (ha : a ∈ face.image (e11AffineChartGlobalCell i)) :
    refinedRayCharacterPairing (e11AffineChartRayCharacter i r) a = if a = r then 1 else 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  exact e11AffineChartRayCharacter_pairing i r k

theorem e11AffineChartRayCharacter_absent (i : E11AffineChartIndex) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell i)) :
    e11AffineChartRayCharacter i r = 0 := by
  apply (e11AffineChartPairingEquiv i).injective
  rw [e11AffineChartPairingEquiv_rayCharacter, map_zero]
  funext k
  have hk : e11AffineChartGlobalCell i k ≠ r := by
    intro h
    exact hr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩)
  simp [hk]

def e11AffineChartRayCharacterInFace (i : E11AffineChartIndex) (r : RefinedRay)
    (face : Finset (Fin 4)) : e11AffineChartFaceDualSemigroup i face :=
  ⟨e11AffineChartRayCharacter i r, by
    intro a ha
    rw [e11AffineChartRayCharacter_pairing_of_mem_face i r face a ha]
    split_ifs <;> norm_num⟩

def e11OtherRayCharacterInOverlap (i j : E11AffineChartIndex) (r : RefinedRay) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  ⟨e11AffineChartRayCharacter j r, by
    intro a ha
    rw [e11AffineChartOverlapFace_images_agree i j] at ha
    rw [e11AffineChartRayCharacter_pairing_of_mem_face j r _ a ha]
    split_ifs <;> norm_num⟩

def e11RayCharacterDifferenceInOverlap (i j : E11AffineChartIndex) (r : RefinedRay) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  ⟨e11AffineChartRayCharacter i r - e11AffineChartRayCharacter j r, by
    intro a ha
    have hb := ha
    rw [e11AffineChartOverlapFace_images_agree i j] at hb
    rw [show refinedRayCharacterPairing
        (e11AffineChartRayCharacter i r - e11AffineChartRayCharacter j r) a =
        refinedRayCharacterPairing (e11AffineChartRayCharacter i r) a -
          refinedRayCharacterPairing (e11AffineChartRayCharacter j r) a by
      simp [refinedRayCharacterPairing, mul_sub, Finset.sum_sub_distrib]]
    rw [e11AffineChartRayCharacter_pairing_of_mem_face i r _ a ha,
      e11AffineChartRayCharacter_pairing_of_mem_face j r _ a hb, sub_self]⟩

def e11RayCharacterNegativeDifferenceInOverlap (i j : E11AffineChartIndex) (r : RefinedRay) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  (e11AffineChartOverlapDualSemigroupEquiv j i) (e11RayCharacterDifferenceInOverlap j i r)

/-- Explicit transition unit for an individual globally labelled component,
not just for the product boundary. -/
def e11RayComponentTransitionMonomialUnit (R : Type) [CommRing R]
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    (AddMonoidAlgebra R (e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j)))ˣ where
  val := AddMonoidAlgebra.single (e11RayCharacterDifferenceInOverlap i j r) 1
  inv := AddMonoidAlgebra.single (e11RayCharacterNegativeDifferenceInOverlap i j r) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    apply Subtype.ext
    ext k
    simp [e11RayCharacterDifferenceInOverlap, e11RayCharacterNegativeDifferenceInOverlap,
      e11AffineChartOverlapDualSemigroupEquiv]
    simp
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    apply Subtype.ext
    ext k
    simp [e11RayCharacterDifferenceInOverlap, e11RayCharacterNegativeDifferenceInOverlap,
      e11AffineChartOverlapDualSemigroupEquiv]
    simp

theorem e11RayComponentTransitionMonomialUnit_mul (R : Type) [CommRing R]
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    (e11RayComponentTransitionMonomialUnit R i j r :
      AddMonoidAlgebra R (e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j))) *
      AddMonoidAlgebra.single (e11OtherRayCharacterInOverlap i j r) 1 =
    AddMonoidAlgebra.single
      (e11AffineChartRayCharacterInFace i r (e11AffineChartOverlapFace i j)) 1 := by
  change AddMonoidAlgebra.single (e11RayCharacterDifferenceInOverlap i j r) 1 * _ = _
  rw [AddMonoidAlgebra.single_mul_single]
  congr 1
  apply Subtype.ext
  ext k
  simp [e11RayCharacterDifferenceInOverlap, e11OtherRayCharacterInOverlap,
    e11AffineChartRayCharacterInFace]
  simp

theorem e11RayComponentMonomial_span_eq_on_overlap (R : Type) [CommRing R]
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    Ideal.span (Set.singleton (AddMonoidAlgebra.single
      (e11AffineChartRayCharacterInFace i r (e11AffineChartOverlapFace i j)) (1 : R))) =
    Ideal.span {AddMonoidAlgebra.single (e11OtherRayCharacterInOverlap i j r) (1 : R)} := by
  rw [← e11RayComponentTransitionMonomialUnit_mul R i j r]
  exact Ideal.span_singleton_mul_left_unit (e11RayComponentTransitionMonomialUnit R i j r).isUnit _

end
end E11Paper1

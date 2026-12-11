module

public import E11Paper1.E11GlobalRayComponentCoordinates

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R]

theorem e11AffineChartOverlapRingEquiv_rayComponent_normalForm
    (i j : E11AffineChartIndex) (r : RefinedRay) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j (e11AffineChartOverlapFace j i)
      (e11AffineChartOverlapRingEquiv R i j
        (e11AffineChartFaceRayComponentElement R i r (e11AffineChartOverlapFace i j))) =
    AddMonoidAlgebra.single (e11OtherRayCharacterInOverlap j i r) 1 := by
  simp only [e11AffineChartOverlapRingEquiv, RingEquiv.trans_apply]
  rw [RingEquiv.apply_symm_apply, e11AffineChartFaceRayComponentElement_intrinsic]
  change AddMonoidAlgebra.mapDomain (e11AffineChartOverlapDualSemigroupEquiv i j)
    (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

def e11AffineChartOverlapRayComponentUnit (i j : E11AffineChartIndex) (r : RefinedRay) :
    (E11AffineChartFaceLocalizationRing R j (e11AffineChartOverlapFace j i))ˣ :=
  Units.map (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
    (e11AffineChartOverlapFace j i)).symm.toRingHom (e11RayComponentTransitionMonomialUnit R j i r)

theorem e11AffineChartOverlapRayComponentUnit_mul (i j : E11AffineChartIndex) (r : RefinedRay) :
    (e11AffineChartOverlapRayComponentUnit R i j r :
      E11AffineChartFaceLocalizationRing R j (e11AffineChartOverlapFace j i)) *
      e11AffineChartOverlapRingEquiv R i j
        (e11AffineChartFaceRayComponentElement R i r (e11AffineChartOverlapFace i j)) =
    e11AffineChartFaceRayComponentElement R j r (e11AffineChartOverlapFace j i) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
    (e11AffineChartOverlapFace j i)).injective
  rw [map_mul, e11AffineChartOverlapRingEquiv_rayComponent_normalForm,
    e11AffineChartFaceRayComponentElement_intrinsic]
  change (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
      (e11AffineChartOverlapFace j i))
    ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
      (e11AffineChartOverlapFace j i)).symm (e11RayComponentTransitionMonomialUnit R j i r)) * _ = _
  rw [RingEquiv.apply_symm_apply]
  exact e11RayComponentTransitionMonomialUnit_mul R j i r

theorem e11AffineChartOverlapRayComponent_span_eq (i j : E11AffineChartIndex) (r : RefinedRay) :
    Ideal.span {(e11AffineChartOverlapRingEquiv R i j
      (e11AffineChartFaceRayComponentElement R i r (e11AffineChartOverlapFace i j)))} =
    Ideal.span {e11AffineChartFaceRayComponentElement R j r (e11AffineChartOverlapFace j i)} := by
  rw [← e11AffineChartOverlapRayComponentUnit_mul R i j r]
  exact (Ideal.span_singleton_mul_left_unit (e11AffineChartOverlapRayComponentUnit R i j r).isUnit _).symm

theorem e11AffineChartOverlapRayComponentIdeal_map (i j : E11AffineChartIndex) (r : RefinedRay) :
    Ideal.map (e11AffineChartOverlapRingEquiv R i j).toRingHom
      (Ideal.map (algebraMap _ (E11AffineChartFaceLocalizationRing R i (e11AffineChartOverlapFace i j)))
        (e11AffineChartRayComponentIdeal R i r)) =
    Ideal.map (algebraMap _ (E11AffineChartFaceLocalizationRing R j (e11AffineChartOverlapFace j i)))
      (e11AffineChartRayComponentIdeal R j r) := by
  simp only [e11AffineChartRayComponentIdeal, Ideal.map_span, Set.image_singleton]
  exact e11AffineChartOverlapRayComponent_span_eq R i j r

end
end E11Paper1

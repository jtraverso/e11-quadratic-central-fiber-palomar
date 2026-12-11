module

public import E11Paper1.E11GlobalRayComponentCharacters
public import E11Paper1.E11CoordinateComponentCharacter

@[expose] public section

namespace E11Paper1

noncomputable section

theorem e11AffineChartPairingEquiv_globalRay (i : E11AffineChartIndex)
    (m : Fin 4 → ℤ) (k : Fin 4) :
    e11AffineChartPairingEquiv i m k = refinedRayCharacterPairing m (e11AffineChartGlobalCell i k) := by
  simp [e11AffineChartPairingEquiv_apply, e11AffineChartMatrix_eq_globalCellMatrix,
    Matrix.mulVec, Matrix.transpose_apply, globalRefinedCellLatticeMatrix, refinedRayCharacterPairing,
    dotProduct]

theorem e11AffineChartGlobalCell_injective (i : E11AffineChartIndex) :
    Function.Injective (e11AffineChartGlobalCell i) := by
  intro k l h
  have he : (e11AffineChartPairingEquiv i)
      ((e11AffineChartPairingEquiv i).symm (Pi.single k 1)) k =
      (e11AffineChartPairingEquiv i)
        ((e11AffineChartPairingEquiv i).symm (Pi.single k 1)) l := by
    rw [e11AffineChartPairingEquiv_globalRay, e11AffineChartPairingEquiv_globalRay, h]
  by_contra hne
  simp [Ne.symm hne] at he

/-- The locally principal component indexed by a GLOBAL ray: its equation is
the corresponding coordinate if present, and one if absent. -/
def e11AffineChartRayComponentElement (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay) :
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i) :=
  ∏ k ∈ Finset.univ.filter (fun k => e11AffineChartGlobalCell i k = r), e11AffineChartCoordinate R i k

theorem e11AffineChartRayComponentElement_present (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (k : Fin 4) :
    e11AffineChartRayComponentElement R i (e11AffineChartGlobalCell i k) =
      e11AffineChartCoordinate R i k := by
  have hf : Finset.univ.filter (fun l => e11AffineChartGlobalCell i l = e11AffineChartGlobalCell i k) =
      {k} := by
    ext l
    simp [(e11AffineChartGlobalCell_injective i).eq_iff]
  simp [e11AffineChartRayComponentElement, hf]

theorem e11AffineChartRayComponentElement_absent (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell i)) :
    e11AffineChartRayComponentElement R i r = 1 := by
  have hf : Finset.univ.filter (fun k => e11AffineChartGlobalCell i k = r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
  simp [e11AffineChartRayComponentElement, hf]

def e11AffineChartRayComponentIdeal (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay) :
    Ideal (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) := Ideal.span {e11AffineChartRayComponentElement R i r}

theorem e11AffineChartRayComponentIdeal_present (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (k : Fin 4) :
    e11AffineChartRayComponentIdeal R i (e11AffineChartGlobalCell i k) =
      e11AffineChartCoordinateComponentIdeal R i k := by
  simp [e11AffineChartRayComponentIdeal, e11AffineChartRayComponentElement_present,
    e11AffineChartCoordinateComponentIdeal]

theorem e11AffineChartRayComponentIdeal_absent (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell i)) :
    e11AffineChartRayComponentIdeal R i r = ⊤ := by
  rw [e11AffineChartRayComponentIdeal, e11AffineChartRayComponentElement_absent R i r hr]
  exact Ideal.span_singleton_one

def e11AffineChartFaceRayComponentElement (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay) (face : Finset (Fin 4)) :
    E11AffineChartFaceLocalizationRing R i face := algebraMap _ _ (e11AffineChartRayComponentElement R i r)

theorem faceLocalizationPartialOrthantRingEquiv_coordinate (R : Type) [CommRing R]
    (face : Finset (Fin 4)) (k : Fin 4) :
    faceLocalizationPartialOrthantRingEquiv R face
      (algebraMap (MvPolynomial (Fin 4) R) (Localization.Away (faceComplementPolynomial R face))
        (MvPolynomial.X k)) = AddMonoidAlgebra.single (faceIntegralOrthantGenerator face k) 1 := by
  change faceLocalizationToPartialOrthantAlgebra R face _ = _
  unfold faceLocalizationToPartialOrthantAlgebra
  rw [IsLocalization.Away.lift_eq, polynomialToFaceIntegralOrthantAlgebra_X]

def e11AffineChartCoordinateCharacterInFace (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (k : Fin 4) : e11AffineChartFaceDualSemigroup i face :=
  (e11AffineChartFaceDualSemigroupEquiv i face).symm (faceIntegralOrthantGenerator face k)

theorem e11AffineChartFaceCoordinate_intrinsic (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) (k : Fin 4) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
      (algebraMap _ (E11AffineChartFaceLocalizationRing R i face) (e11AffineChartCoordinate R i k)) =
    AddMonoidAlgebra.single (e11AffineChartCoordinateCharacterInFace i face k) 1 := by
  simp only [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv, RingEquiv.trans_apply]
  rw [e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap]
  simp only [e11AffineChartCoordinate, AlgEquiv.apply_symm_apply]
  rw [faceLocalizationPartialOrthantRingEquiv_coordinate]
  change AddMonoidAlgebra.mapDomain (e11AffineChartFaceDualSemigroupEquiv i face).symm
    (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

theorem e11AffineChartFaceRayComponentElement_intrinsic (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (r : RefinedRay) (face : Finset (Fin 4)) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
      (e11AffineChartFaceRayComponentElement R i r face) =
    AddMonoidAlgebra.single (e11AffineChartRayCharacterInFace i r face) 1 := by
  simp only [e11AffineChartFaceRayComponentElement, e11AffineChartRayComponentElement,
    map_prod, e11AffineChartFaceCoordinate_intrinsic]
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  apply Subtype.ext
  apply (e11AffineChartPairingEquiv i).injective
  change (e11AffineChartPairingEquiv i) _ =
    (e11AffineChartPairingEquiv i) (e11AffineChartRayCharacter i r)
  rw [e11AffineChartPairingEquiv_rayCharacter]
  change (e11AffineChartPairingEquiv i) ((e11AffineChartFaceDualSemigroup i face).subtype
    (∑ k ∈ Finset.univ.filter (fun k => e11AffineChartGlobalCell i k = r),
      e11AffineChartCoordinateCharacterInFace i face k)) = _
  rw [map_sum]
  change (e11AffineChartPairingEquiv i)
    (∑ k ∈ Finset.univ.filter (fun k => e11AffineChartGlobalCell i k = r),
      (e11AffineChartPairingEquiv i).symm (faceIntegralOrthantGenerator face k : Fin 4 → ℤ)) = _
  simp only [map_sum, AddEquiv.apply_symm_apply]
  funext l
  simp [faceIntegralOrthantGenerator]
  simp

end
end E11Paper1

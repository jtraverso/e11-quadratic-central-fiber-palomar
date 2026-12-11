module

public import E11Paper1.MonoidCharacterTwist
public import E11Paper1.E11ExceptionalSubdivisionCoordinates

@[expose] public section

namespace E11Paper1

noncomputable section

variable (R : Type) [CommRing R]

def e11FaceCharacterDegree (i : E11AffineChartIndex) (face : Finset (Fin 4)) :
    e11AffineChartFaceDualSemigroup i face →+ ℤ where
  toFun m := m.val 0
  map_zero' := rfl
  map_add' _ _ := rfl

def e11ChartExponentCharacterDegree (i : E11AffineChartIndex) : (Fin 4 →₀ ℕ) →+ ℤ :=
  (e11FaceCharacterDegree i ∅).comp
    ((e11AffineChartFaceDualSemigroupEquiv i ∅).symm.toAddMonoidHom.comp
      (finsuppNatToFaceIntegralOrthant ∅))

theorem e11ChartExponentCharacterDegree_face (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (d : Fin 4 →₀ ℕ) :
    e11FaceCharacterDegree i face ((e11AffineChartFaceDualSemigroupEquiv i face).symm
      (finsuppNatToFaceIntegralOrthant face d)) = e11ChartExponentCharacterDegree i d := rfl

/-- Character multiplication on each actual polynomial-coordinate chart. -/
def e11ChartCharacterTwist (i : E11AffineChartIndex) (w : Rˣ) :
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) ≃+*
    UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) :=
  (unimodularAffineToricCoordinateRingEquiv R _ _).toRingEquiv.trans
    ((gradedMonoidTwist (e11ChartExponentCharacterDegree i) w).toRingEquiv.trans
      (unimodularAffineToricCoordinateRingEquiv R _ _).symm.toRingEquiv)

theorem e11ChartCharacterTwist_monomial (i : E11AffineChartIndex) (w : Rˣ)
    (d : Fin 4 →₀ ℕ) (r : R) :
    e11ChartCharacterTwist R i w
      ((unimodularAffineToricCoordinateRingEquiv R _ _).symm (MvPolynomial.monomial d r)) =
    (unimodularAffineToricCoordinateRingEquiv R _ _).symm
      (MvPolynomial.monomial d (r * (w ^ e11ChartExponentCharacterDegree i d : Rˣ))) := by
  change (unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)).symm
      (gradedMonoidTwist (e11ChartExponentCharacterDegree i) w
        ((unimodularAffineToricCoordinateRingEquiv R _ _)
          ((unimodularAffineToricCoordinateRingEquiv R _ _).symm (MvPolynomial.monomial d r)))) = _
  rw [AlgEquiv.apply_symm_apply]
  rw [show (MvPolynomial.monomial d r : MvPolynomial (Fin 4) R) =
    AddMonoidAlgebra.single d r from rfl, gradedMonoidTwist_single]
  rfl

/-- The same character on a face localization, using its intrinsic lattice. -/
def e11FaceCharacterTwist (i : E11AffineChartIndex) (face : Finset (Fin 4)) (w : Rˣ) :
    E11AffineChartFaceLocalizationRing R i face ≃+* E11AffineChartFaceLocalizationRing R i face :=
  (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).trans
    ((gradedMonoidTwist (e11FaceCharacterDegree i face) w).toRingEquiv.trans
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).symm)

theorem e11FaceCharacterTwist_normalForm (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (w : Rˣ) (x : E11AffineChartFaceLocalizationRing R i face) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
      (e11FaceCharacterTwist R i face w x) =
    gradedMonoidTwist (e11FaceCharacterDegree i face) w
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face x) := by
  simp [e11FaceCharacterTwist]

theorem e11CharacterTwist_localization_monomial (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (w : Rˣ) (d : Fin 4 →₀ ℕ) (r : R) :
    e11FaceCharacterTwist R i face w (algebraMap _ _
      ((unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i)).symm (MvPolynomial.monomial d r))) =
    algebraMap _ _ (e11ChartCharacterTwist R i w
      ((unimodularAffineToricCoordinateRingEquiv R _ _).symm (MvPolynomial.monomial d r))) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).injective
  rw [e11FaceCharacterTwist_normalForm, e11ChartCharacterTwist_monomial,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    gradedMonoidTwist_single, e11ChartExponentCharacterDegree_face]

/-- Equivariance of the actual localization map, for every ring element. -/
theorem e11CharacterTwist_localization (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (w : Rˣ) :
    (e11FaceCharacterTwist R i face w).toRingHom.comp (algebraMap _ _) =
      (algebraMap _ _).comp (e11ChartCharacterTwist R i w).toRingHom := by
  let e := unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)
  have h : ((e11FaceCharacterTwist R i face w).toRingHom.comp (algebraMap _ _)).comp
      e.symm.toRingEquiv.toRingHom =
    ((algebraMap _ _).comp (e11ChartCharacterTwist R i w).toRingHom).comp
      e.symm.toRingEquiv.toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r
      exact e11CharacterTwist_localization_monomial R i face w 0 r
    · intro d
      exact e11CharacterTwist_localization_monomial R i face w d 1
  apply RingHom.ext
  intro x
  have hx := RingHom.congr_fun h (e x)
  change (e11FaceCharacterTwist R i face w) (algebraMap _ _ (e.symm (e x))) =
    algebraMap _ _ (e11ChartCharacterTwist R i w (e.symm (e x))) at hx
  simpa only [AlgEquiv.symm_apply_apply] using! hx

/-- Intrinsic face transitions preserve the degree used by the torus action. -/
theorem e11CharacterTwist_overlap_intrinsic (i j : E11AffineChartIndex) (w : Rˣ) :
    (gradedMonoidTwist (e11FaceCharacterDegree j (e11AffineChartOverlapFace j i)) w).toRingHom.comp
      (e11AffineChartOverlapIntrinsicRingEquiv R i j).toRingHom =
    (e11AffineChartOverlapIntrinsicRingEquiv R i j).toRingHom.comp
      (gradedMonoidTwist (e11FaceCharacterDegree i (e11AffineChartOverlapFace i j)) w).toRingHom :=
  monoidCharacterTwist_mapDomain (e11AffineChartOverlapDualSemigroupEquiv i j).toAddMonoidHom
    _ _ (fun _ => rfl)

/-- The actual overlap ring isomorphisms commute with character multiplication. -/
theorem e11CharacterTwist_overlap (i j : E11AffineChartIndex) (w : Rˣ)
    (x : E11AffineChartFaceLocalizationRing R i (e11AffineChartOverlapFace i j)) :
    e11AffineChartOverlapRingEquiv R i j
      (e11FaceCharacterTwist R i (e11AffineChartOverlapFace i j) w x) =
    e11FaceCharacterTwist R j (e11AffineChartOverlapFace j i) w
      (e11AffineChartOverlapRingEquiv R i j x) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
    (e11AffineChartOverlapFace j i)).injective
  simp only [e11AffineChartOverlapRingEquiv, RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply, e11FaceCharacterTwist_normalForm]
  exact (RingHom.congr_fun (e11CharacterTwist_overlap_intrinsic R i j w) _).symm

end
end E11Paper1

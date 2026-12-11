module

public import E11Paper1.E11ToricConcreteGlueData
public import E11Paper1.IdealSheafFiniteDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-!
# Compatibility of the E11 toric boundary on overlaps

The product of the four coordinate parameters in a unimodular chart is the
monomial whose pairing with each ray of that chart is one.  On a common
face, two such characters have identical pairings, so their quotient is an
invertible monomial.  Consequently the two local products generate the same
ideal on the overlap.
-/

/-- The chartwise boundary character: its pairing with each of the four
primitive rays of the chart is one. -/
def e11AffineChartBoundaryCharacter (i : E11AffineChartIndex) :
    Fin 4 → ℤ :=
  (e11AffineChartPairingEquiv i).symm (fun _ => 1)

/-- The boundary character has the defining all-ones pairing vector. -/
theorem e11AffineChartPairingEquiv_boundaryCharacter
    (i : E11AffineChartIndex) :
    e11AffineChartPairingEquiv i (e11AffineChartBoundaryCharacter i) =
      fun _ => 1 :=
  (e11AffineChartPairingEquiv i).apply_symm_apply _

/-- The boundary character belongs to the dual semigroup of every face of
its chart. -/
def e11AffineChartBoundaryCharacterInFace
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) :
    e11AffineChartFaceDualSemigroup i face :=
  ⟨e11AffineChartBoundaryCharacter i, by
    rw [mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix]
    intro k hk
    rw [← e11AffineChartPairingEquiv_apply,
      e11AffineChartPairingEquiv_boundaryCharacter]
    norm_num⟩

/-- The all-ones exponent belongs to every partial orthant. -/
def faceIntegralOrthantOne (face : Finset (Fin 4)) :
    faceIntegralOrthant face :=
  ⟨fun _ => 1, by
    intro k hk
    norm_num⟩

/-- The intrinsic boundary character has all-ones chart coordinates. -/
theorem e11AffineChartFaceDualSemigroupEquiv_boundaryCharacter
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) :
    e11AffineChartFaceDualSemigroupEquiv i face
        (e11AffineChartBoundaryCharacterInFace i face) =
      faceIntegralOrthantOne face := by
  apply Subtype.ext
  exact e11AffineChartPairingEquiv_boundaryCharacter i

/-- In polynomial chart coordinates, the distinguished toric boundary
element is the product of all four variables. -/
theorem e11AffineChartBoundaryElement_equiv
    (R : Type) [CommRing R] (i : E11AffineChartIndex) :
    (unimodularAffineToricCoordinateRingEquiv R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
        (unimodularAffineToricBoundaryElement R
          (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)) =
      coordinateBoundaryEquation R Finset.univ := by
  unfold unimodularAffineToricCoordinateRingEquiv
    unimodularAffineToricBoundaryElement regularHeightOneBoundaryElement
  exact RingEquiv.apply_symm_apply _ _

/-- The all-coordinate polynomial product is the single all-ones monomial
in every partial-orthant algebra. -/
theorem polynomialToFaceIntegralOrthantAlgebra_boundary_eq_single
    (R : Type) [CommRing R] (face : Finset (Fin 4)) :
    polynomialToFaceIntegralOrthantAlgebra R face
        (coordinateBoundaryEquation R Finset.univ) =
      AddMonoidAlgebra.single (faceIntegralOrthantOne face) 1 := by
  rw [coordinateBoundaryEquation, map_prod]
  simp only [polynomialToFaceIntegralOrthantAlgebra_X]
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  apply Subtype.ext
  ext j
  simp [faceIntegralOrthantOne, faceIntegralOrthantGenerator]
  simp

/-- The localized all-coordinate product has the same single-monomial
normal form. -/
theorem faceLocalizationPartialOrthantRingEquiv_boundary_eq_single
    (R : Type) [CommRing R] (face : Finset (Fin 4)) :
    faceLocalizationPartialOrthantRingEquiv R face
        (algebraMap (MvPolynomial (Fin 4) R)
          (Localization.Away (faceComplementPolynomial R face))
          (coordinateBoundaryEquation R Finset.univ)) =
      AddMonoidAlgebra.single (faceIntegralOrthantOne face) 1 := by
  change faceLocalizationToPartialOrthantAlgebra R face
      (algebraMap (MvPolynomial (Fin 4) R)
        (Localization.Away (faceComplementPolynomial R face))
        (coordinateBoundaryEquation R Finset.univ)) = _
  unfold faceLocalizationToPartialOrthantAlgebra
  rw [IsLocalization.Away.lift_eq]
  exact polynomialToFaceIntegralOrthantAlgebra_boundary_eq_single R face

/-- On a face localization, the chart boundary element is the monomial of
the chartwise boundary character in the common global character lattice. -/
theorem e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_boundary
    (R : Type) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
        (algebraMap
          (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
            (e11AffineChartMatrix_det_isUnit i))
          (E11AffineChartFaceLocalizationRing R i face)
          (unimodularAffineToricBoundaryElement R
            (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))) =
      AddMonoidAlgebra.single
        (e11AffineChartBoundaryCharacterInFace i face) 1 := by
  simp only [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv,
    RingEquiv.trans_apply]
  rw [e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap,
    e11AffineChartBoundaryElement_equiv,
    faceLocalizationPartialOrthantRingEquiv_boundary_eq_single]
  change AddMonoidAlgebra.mapDomain
      (e11AffineChartFaceDualSemigroupEquiv i face).symm
      (AddMonoidAlgebra.single (faceIntegralOrthantOne face) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

/-- The chartwise boundary character pairs to one with every ray of its
maximal cell. -/
theorem e11AffineChartBoundaryCharacter_pairing
    (i : E11AffineChartIndex) (k : Fin 4) :
    refinedRayCharacterPairing (e11AffineChartBoundaryCharacter i)
        (e11AffineChartGlobalCell i k) = 1 := by
  have h := congrFun
    (e11AffineChartPairingEquiv_boundaryCharacter i) k
  rw [e11AffineChartPairingEquiv_apply] at h
  simpa [e11AffineChartMatrix_eq_globalCellMatrix,
    Matrix.mulVec, Matrix.transpose_apply,
    globalRefinedCellLatticeMatrix, refinedRayCharacterPairing, dotProduct] using! h

/-- The same pairing statement for any ray belonging to a coordinate face. -/
theorem e11AffineChartBoundaryCharacter_pairing_of_mem_face
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) (r : RefinedRay)
    (hr : r ∈ face.image (e11AffineChartGlobalCell i)) :
    refinedRayCharacterPairing (e11AffineChartBoundaryCharacter i) r = 1 := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
  exact e11AffineChartBoundaryCharacter_pairing i k

/-- On the `i` description of an overlap, the boundary character from chart
`j` is also an element of the same intrinsic face semigroup. -/
def e11OtherBoundaryCharacterInOverlap
    (i j : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  ⟨e11AffineChartBoundaryCharacter j, by
    intro r hr
    have hrj : r ∈ (e11AffineChartOverlapFace j i).image
        (e11AffineChartGlobalCell j) := by
      rw [← e11AffineChartOverlapFace_images_agree i j]
      exact hr
    rw [e11AffineChartBoundaryCharacter_pairing_of_mem_face j
      (e11AffineChartOverlapFace j i) r hrj]
    norm_num⟩

/-- Difference of the two local boundary characters on the `i` description
of an overlap.  It pairs to zero with every ray of the common face. -/
def e11BoundaryCharacterDifferenceInOverlap
    (i j : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  ⟨e11AffineChartBoundaryCharacter i - e11AffineChartBoundaryCharacter j, by
    intro r hr
    have hi := e11AffineChartBoundaryCharacter_pairing_of_mem_face i
      (e11AffineChartOverlapFace i j) r hr
    have hrj : r ∈ (e11AffineChartOverlapFace j i).image
        (e11AffineChartGlobalCell j) := by
      rw [← e11AffineChartOverlapFace_images_agree i j]
      exact hr
    have hj := e11AffineChartBoundaryCharacter_pairing_of_mem_face j
      (e11AffineChartOverlapFace j i) r hrj
    rw [show refinedRayCharacterPairing
        (e11AffineChartBoundaryCharacter i - e11AffineChartBoundaryCharacter j) r =
        refinedRayCharacterPairing (e11AffineChartBoundaryCharacter i) r -
          refinedRayCharacterPairing (e11AffineChartBoundaryCharacter j) r by
      simp [refinedRayCharacterPairing, mul_sub, Finset.sum_sub_distrib]]
    rw [hi, hj]
    norm_num⟩

/-- The negative difference also lies in the overlap semigroup, so the
difference monomial is a unit. -/
def e11BoundaryCharacterNegativeDifferenceInOverlap
    (i j : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) :=
  ⟨e11AffineChartBoundaryCharacter j - e11AffineChartBoundaryCharacter i, by
    intro r hr
    have hi := e11AffineChartBoundaryCharacter_pairing_of_mem_face i
      (e11AffineChartOverlapFace i j) r hr
    have hrj : r ∈ (e11AffineChartOverlapFace j i).image
        (e11AffineChartGlobalCell j) := by
      rw [← e11AffineChartOverlapFace_images_agree i j]
      exact hr
    have hj := e11AffineChartBoundaryCharacter_pairing_of_mem_face j
      (e11AffineChartOverlapFace j i) r hrj
    rw [show refinedRayCharacterPairing
        (e11AffineChartBoundaryCharacter j - e11AffineChartBoundaryCharacter i) r =
        refinedRayCharacterPairing (e11AffineChartBoundaryCharacter j) r -
          refinedRayCharacterPairing (e11AffineChartBoundaryCharacter i) r by
      simp [refinedRayCharacterPairing, mul_sub, Finset.sum_sub_distrib]]
    rw [hi, hj]
    norm_num⟩

/-- The quotient of the two chart boundary monomials is an explicit unit in
the common overlap algebra. -/
def e11BoundaryTransitionMonomialUnit
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    Units (AddMonoidAlgebra R
      (e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j))) where
  val := AddMonoidAlgebra.single
    (e11BoundaryCharacterDifferenceInOverlap i j) 1
  inv := AddMonoidAlgebra.single
    (e11BoundaryCharacterNegativeDifferenceInOverlap i j) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    apply Subtype.ext
    ext k
    simp [e11BoundaryCharacterDifferenceInOverlap,
      e11BoundaryCharacterNegativeDifferenceInOverlap]
    simp
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    apply Subtype.ext
    ext k
    simp [e11BoundaryCharacterDifferenceInOverlap,
      e11BoundaryCharacterNegativeDifferenceInOverlap]
    simp

/-- Multiplying the `j`-boundary monomial by the transition unit gives the
`i`-boundary monomial in the common overlap algebra. -/
theorem e11BoundaryTransitionMonomialUnit_mul
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (↑(e11BoundaryTransitionMonomialUnit R i j) :
        AddMonoidAlgebra R
          (e11AffineChartFaceDualSemigroup i
            (e11AffineChartOverlapFace i j))) *
        AddMonoidAlgebra.single
          (e11OtherBoundaryCharacterInOverlap i j) 1 =
      AddMonoidAlgebra.single
        (e11AffineChartBoundaryCharacterInFace i
          (e11AffineChartOverlapFace i j)) 1 := by
  change AddMonoidAlgebra.single
      (e11BoundaryCharacterDifferenceInOverlap i j) 1 *
        AddMonoidAlgebra.single
          (e11OtherBoundaryCharacterInOverlap i j) 1 = _
  rw [AddMonoidAlgebra.single_mul_single]
  congr 1
  apply Subtype.ext
  ext k
  simp [e11BoundaryCharacterDifferenceInOverlap,
    e11OtherBoundaryCharacterInOverlap,
    e11AffineChartBoundaryCharacterInFace]
  simp

/-- The two chart boundary monomials generate the same principal ideal on
their common intrinsic overlap. -/
theorem e11BoundaryMonomial_span_eq_on_overlap
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    Ideal.span
        {AddMonoidAlgebra.single
          (e11AffineChartBoundaryCharacterInFace i
            (e11AffineChartOverlapFace i j)) (1 : R)} =
      Ideal.span
        {AddMonoidAlgebra.single
          (e11OtherBoundaryCharacterInOverlap i j) (1 : R)} := by
  rw [← e11BoundaryTransitionMonomialUnit_mul R i j]
  exact Ideal.span_singleton_mul_left_unit
    (e11BoundaryTransitionMonomialUnit R i j).isUnit _

/-- Image of the chart boundary parameter in a coordinate-face
localization. -/
def e11AffineChartFaceBoundaryElement
    (R : Type) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceLocalizationRing R i face :=
  algebraMap
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))
    (E11AffineChartFaceLocalizationRing R i face)
    (unimodularAffineToricBoundaryElement R
      (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))

/-- After applying the overlap ring transition, the `i`-boundary parameter
has the intrinsic monomial normal form of the `i` character on the `j` side. -/
theorem e11AffineChartOverlapRingEquiv_boundary_normalForm
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
        (e11AffineChartOverlapFace j i)
        (e11AffineChartOverlapRingEquiv R i j
          (e11AffineChartFaceBoundaryElement R i
            (e11AffineChartOverlapFace i j))) =
      AddMonoidAlgebra.single
        (e11OtherBoundaryCharacterInOverlap j i) 1 := by
  simp only [e11AffineChartOverlapRingEquiv, RingEquiv.trans_apply]
  rw [RingEquiv.apply_symm_apply]
  rw [show
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
        (e11AffineChartOverlapFace i j)
        (e11AffineChartFaceBoundaryElement R i
          (e11AffineChartOverlapFace i j)) =
      AddMonoidAlgebra.single
        (e11AffineChartBoundaryCharacterInFace i
          (e11AffineChartOverlapFace i j)) 1 by
    simpa [e11AffineChartFaceBoundaryElement] using
      e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_boundary R i
        (e11AffineChartOverlapFace i j)]
  change AddMonoidAlgebra.mapDomain
      (e11AffineChartOverlapDualSemigroupEquiv i j)
      (AddMonoidAlgebra.single
        (e11AffineChartBoundaryCharacterInFace i
          (e11AffineChartOverlapFace i j)) 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

/-- The intrinsic transition unit transported back to the target overlap
localization ring. -/
def e11AffineChartOverlapBoundaryUnit
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    Units (E11AffineChartFaceLocalizationRing R j
      (e11AffineChartOverlapFace j i)) :=
  Units.map
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
      (e11AffineChartOverlapFace j i)).symm.toRingHom
    (e11BoundaryTransitionMonomialUnit R j i)

/-- The target boundary parameter is the transitioned source parameter
times an explicit unit. -/
theorem e11AffineChartOverlapBoundaryUnit_mul
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (↑(e11AffineChartOverlapBoundaryUnit R i j) :
        E11AffineChartFaceLocalizationRing R j
          (e11AffineChartOverlapFace j i)) *
        e11AffineChartOverlapRingEquiv R i j
          (e11AffineChartFaceBoundaryElement R i
            (e11AffineChartOverlapFace i j)) =
      e11AffineChartFaceBoundaryElement R j
        (e11AffineChartOverlapFace j i) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
    (e11AffineChartOverlapFace j i)).injective
  rw [map_mul, e11AffineChartOverlapRingEquiv_boundary_normalForm]
  rw [show
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
        (e11AffineChartOverlapFace j i)
        (e11AffineChartFaceBoundaryElement R j
          (e11AffineChartOverlapFace j i)) =
      AddMonoidAlgebra.single
        (e11AffineChartBoundaryCharacterInFace j
          (e11AffineChartOverlapFace j i)) 1 by
    simpa [e11AffineChartFaceBoundaryElement] using
      e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_boundary R j
        (e11AffineChartOverlapFace j i)]
  change (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
        (e11AffineChartOverlapFace j i))
        ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
          (e11AffineChartOverlapFace j i)).symm
          (↑(e11BoundaryTransitionMonomialUnit R j i))) *
      AddMonoidAlgebra.single (e11OtherBoundaryCharacterInOverlap j i) 1 = _
  rw [RingEquiv.apply_symm_apply]
  exact e11BoundaryTransitionMonomialUnit_mul R j i

/-- The two localized chart boundary parameters generate the same ideal
after transport by the overlap ring equivalence. -/
theorem e11AffineChartOverlapBoundary_span_eq
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    Ideal.span
        {e11AffineChartOverlapRingEquiv R i j
          (e11AffineChartFaceBoundaryElement R i
            (e11AffineChartOverlapFace i j))} =
      Ideal.span
        {e11AffineChartFaceBoundaryElement R j
          (e11AffineChartOverlapFace j i)} := by
  let u := e11AffineChartOverlapBoundaryUnit R i j
  let x := e11AffineChartOverlapRingEquiv R i j
    (e11AffineChartFaceBoundaryElement R i
      (e11AffineChartOverlapFace i j))
  have hmul : (↑u : E11AffineChartFaceLocalizationRing R j
        (e11AffineChartOverlapFace j i)) * x =
      e11AffineChartFaceBoundaryElement R j
        (e11AffineChartOverlapFace j i) := by
    simpa [u, x] using e11AffineChartOverlapBoundaryUnit_mul R i j
  change Ideal.span {x} = _
  calc
    Ideal.span {x} = Ideal.span {(↑u) * x} :=
      (Ideal.span_singleton_mul_left_unit u.isUnit x).symm
    _ = _ := by rw [hmul]

/-! ## Scheme-theoretic realization of affine boundary ideals -/

/-- The quasi-coherent ideal sheaf on `Spec A` corresponding to an ideal
`I ⊆ A`, with the coefficient ideal transported through the canonical
isomorphism `Γ(Spec A, ⊤) ≃ A`. -/
def specIdealSheafOfIdeal
    {A : Type u} [CommRing A] (I : Ideal A) :
    (Spec (CommRingCat.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

/-- The scheme-theoretic kernel of the closed immersion induced by the
quotient `A → A/I` is exactly the ideal sheaf associated to `I` on
`Spec A`. -/
theorem specQuotientKer_eq_specIdealSheafOfIdeal
    {A : Type u} [CommRing A] (I : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      specIdealSheafOfIdeal I := by
  rw [Scheme.ker_of_isAffine]
  apply congrArg Scheme.IdealSheafData.ofIdealTop
  let eA := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  let eQ := (Scheme.ΓSpecIso
    (CommRingCat.of (A ⧸ I))).commRingCatIsoToRingEquiv
  change RingHom.ker
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop.hom =
    I.map eA.symm
  rw [← RingHom.ker_equiv_comp
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop.hom eQ]
  rw [show eQ.toRingHom.comp
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop.hom =
    (Ideal.Quotient.mk I).comp eA.toRingHom by
      exact congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (Ideal.Quotient.mk I)))]
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact (Ideal.map_symm eA).symm

/-- The canonical ideal sheaf of an E11 affine-chart boundary is the
ideal sheaf associated to its already certified principal coordinate-ring
ideal. -/
theorem e11AffineChartBoundaryIdealSheaf_eq_specIdealSheafOfIdeal
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    e11AffineChartBoundaryIdealSheaf R i =
      specIdealSheafOfIdeal
        (unimodularAffineToricBoundaryIdeal R
          (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)) := by
  unfold e11AffineChartBoundaryIdealSheaf e11AffineChartBoundaryι
    unimodularAffineToricBoundaryι
  exact specQuotientKer_eq_specIdealSheafOfIdeal _

set_option maxHeartbeats 800000 in
/-- Pulling an affine ideal sheaf back through an open affine-spectrum map
induced by `g : A →+* B` extends the coefficient ideal along `g`. -/
theorem specIdealSheafOfIdeal_comap_specMap
    {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom g))]
    (I : Ideal A) :
    (specIdealSheafOfIdeal I).comap
        (Spec.map (CommRingCat.ofHom g)) =
      specIdealSheafOfIdeal (I.map g) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  simp only [specIdealSheafOfIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  let f := Spec.map (CommRingCat.ofHom g)
  let a := (f.appIso
    (⊤ : (Spec (CommRingCat.of B)).Opens)).commRingCatIsoToRingEquiv
  change Ideal.comap a.symm.toRingHom _ = _
  have hcomap (K : Ideal _) :
      Ideal.comap a.symm.toRingHom K = Ideal.map a.toRingHom K := by
    exact Ideal.comap_symm a
  rw [hcomap]
  simp only [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro x
  let z := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom x
  let p := ((Spec (CommRingCat.of A)).presheaf.map
    (homOfLE (le_top :
      f ''ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
        (⊤ : (Spec (CommRingCat.of A)).Opens))).op).hom
  have hn := f.naturality
    (homOfLE (le_top :
      f ''ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
        (⊤ : (Spec (CommRingCat.of A)).Opens))).op
  have hnPoint := congrArg (fun k => k.hom z) hn
  simp only [ConcreteCategory.comp_apply] at hnPoint
  dsimp [a]
  rw [Scheme.Hom.appIso_hom]
  simp only [ConcreteCategory.comp_apply]
  erw [hnPoint]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have hΓ := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom g)
  have hΓPoint := congrArg (fun k => k.hom x) hΓ
  simp only [ConcreteCategory.comp_apply] at hΓPoint
  exact hΓPoint.symm

/-- Pulling an affine ideal sheaf back through a spectrum isomorphism induced
by `e : A ≃+* B` transports the coefficient ideal by `e⁻¹`. -/
theorem specIdealSheafOfIdeal_comap_specIso
    {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal B) :
    (specIdealSheafOfIdeal J).comap (specIsoOfRingEquiv e).hom =
      specIdealSheafOfIdeal (J.map e.symm) := by
  letI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) := by
    change IsOpenImmersion (specIsoOfRingEquiv e).hom
    infer_instance
  change (specIdealSheafOfIdeal J).comap
      (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) =
    specIdealSheafOfIdeal (J.map e.symm.toRingHom)
  exact specIdealSheafOfIdeal_comap_specMap e.symm.toRingHom J

/-- Principal ideal sheaf generated by the chart boundary parameter on a
localized face chart. -/
def e11AffineChartFaceBoundaryPrincipalIdealSheaf
    (R : Type) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    (E11AffineChartFaceOpen R i face).IdealSheafData :=
  specIdealSheafOfIdeal
    (Ideal.span {e11AffineChartFaceBoundaryElement R i face})

set_option maxHeartbeats 800000 in
/-- The scheme-theoretically restricted chart boundary is exactly the
principal ideal sheaf generated by the localized boundary parameter. -/
theorem e11AffineChartFaceBoundaryIdealSheaf_eq_principal
    (R : Type) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    e11AffineChartFaceBoundaryIdealSheaf R i face =
      e11AffineChartFaceBoundaryPrincipalIdealSheaf R i face := by
  rw [e11AffineChartFaceBoundaryIdealSheaf_eq_comap,
    e11AffineChartBoundaryIdealSheaf_eq_specIdealSheafOfIdeal]
  unfold e11AffineChartFaceOpenι localizationAwaySpecι
  rw [specIdealSheafOfIdeal_comap_specMap]
  unfold e11AffineChartFaceBoundaryPrincipalIdealSheaf
  apply congrArg specIdealSheafOfIdeal
  unfold unimodularAffineToricBoundaryIdeal
    e11AffineChartFaceBoundaryElement
  rw [Ideal.map_span, Set.image_singleton]

set_option maxHeartbeats 800000 in
/-- On every pairwise overlap, the scheme transition pulls the target
principal boundary ideal sheaf back to the source principal boundary ideal
sheaf.  This is the ideal-sheaf lift of
`e11AffineChartOverlapBoundary_span_eq`. -/
theorem e11AffineChartOverlapBoundaryPrincipalIdealSheaf_compatible
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartFaceBoundaryPrincipalIdealSheaf R j
        (e11AffineChartOverlapFace j i)).comap
        (e11AffineChartOverlapSchemeIso R i j).hom =
      e11AffineChartFaceBoundaryPrincipalIdealSheaf R i
        (e11AffineChartOverlapFace i j) := by
  rw [e11AffineChartFaceBoundaryPrincipalIdealSheaf,
    e11AffineChartOverlapSchemeIso,
    specIdealSheafOfIdeal_comap_specIso]
  unfold e11AffineChartFaceBoundaryPrincipalIdealSheaf
  apply congrArg specIdealSheafOfIdeal
  rw [← e11AffineChartOverlapBoundary_span_eq R i j]
  rw [show
    Ideal.span
        {e11AffineChartOverlapRingEquiv R i j
          (e11AffineChartFaceBoundaryElement R i
            (e11AffineChartOverlapFace i j))} =
      (Ideal.span
        {e11AffineChartFaceBoundaryElement R i
          (e11AffineChartOverlapFace i j)}).map
        (e11AffineChartOverlapRingEquiv R i j) by
          rw [Ideal.map_span, Set.image_singleton]]
  rw [Ideal.map_symm]
  exact Ideal.comap_map_of_bijective
    (e11AffineChartOverlapRingEquiv R i j)
    (e11AffineChartOverlapRingEquiv R i j).bijective

/-- The actual scheme-theoretic boundary ideal sheaves constructed by
pullback agree under every pairwise E11 overlap transition. -/
theorem e11AffineChartOverlapBoundaryIdealSheaf_compatible
    (R : Type) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartFaceBoundaryIdealSheaf R j
        (e11AffineChartOverlapFace j i)).comap
        (e11AffineChartOverlapSchemeIso R i j).hom =
      e11AffineChartFaceBoundaryIdealSheaf R i
        (e11AffineChartOverlapFace i j) := by
  simpa only [e11AffineChartFaceBoundaryIdealSheaf_eq_principal] using
    e11AffineChartOverlapBoundaryPrincipalIdealSheaf_compatible R i j

/-! ## Local boundary descent datum -/

/-- An ideal sheaf is determined by its pullbacks to an affine open cover. -/
theorem idealSheaf_eq_of_comap_openCover
    {X : Scheme.{u}} (C : X.OpenCover)
    (hAffine : ∀ i, IsAffine (C.X i))
    (I J : X.IdealSheafData)
    (h : ∀ i, I.comap (C.f i) = J.comap (C.f i)) : I = J := by
  let U (i : C.I₀) : X.affineOpens :=
    ⟨(C.f i) ''ᵁ ⊤, by
      letI := hAffine i
      exact (isAffineOpen_top (C.X i)).image_of_isOpenImmersion (C.f i)⟩
  have hU : ⨆ i, (U i).1 = ⊤ := by
    simpa only [U, Scheme.Hom.image_top_eq_opensRange] using C.iSup_opensRange
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hU
  intro i
  haveI := hAffine i
  have hi := congrArg (fun K : (C.X i).IdealSheafData =>
    K.ideal ⟨⊤, isAffineOpen_top (C.X i)⟩) (h i)
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hi
  exact Ideal.comap_injective_of_surjective
    ((C.f i).appIso ⊤).inv.hom
    (by exact ((C.f i).appIso ⊤).commRingCatIsoToRingEquiv.symm.surjective) hi

/-- Inclusion of ideal sheaves can likewise be checked on an affine open
cover. -/
theorem idealSheaf_le_of_comap_openCover
    {X : Scheme.{u}} (C : X.OpenCover)
    (hAffine : ∀ i, IsAffine (C.X i))
    (I J : X.IdealSheafData)
    (h : ∀ i, I.comap (C.f i) ≤ J.comap (C.f i)) : I ≤ J := by
  let U (i : C.I₀) : X.affineOpens :=
    ⟨(C.f i) ''ᵁ ⊤, by
      letI := hAffine i
      exact (isAffineOpen_top (C.X i)).image_of_isOpenImmersion (C.f i)⟩
  have hU : ⨆ i, (U i).1 = ⊤ := by
    simpa only [U, Scheme.Hom.image_top_eq_opensRange] using C.iSup_opensRange
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U hU
  intro i
  haveI := hAffine i
  have hi := h i ⟨⊤, isAffineOpen_top (C.X i)⟩
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hi
  exact (Ideal.comap_le_comap_iff_of_surjective
    (f := ((C.f i).appIso ⊤).inv.hom)
    (by exact ((C.f i).appIso ⊤).commRingCatIsoToRingEquiv.symm.surjective)
    (I.ideal (U i)) (J.ideal (U i))).mp hi

/-- The canonical boundary ideal on a chart of face-localized E11 glue data,
transported from the corresponding standard affine chart. -/
def E11ToricFaceOverlapGlueData.chartBoundaryIdeal
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R)
    (j : G.data.J) : (G.data.U j).IdealSheafData :=
  (e11AffineChartBoundaryIdealSheaf R (G.indexEquiv j)).comap
    (G.chartIso j).hom

/-- The extra compatibility condition saying that the chosen face
transitions preserve the canonical boundary ideals. -/
def E11ToricFaceOverlapGlueData.BoundaryTransitionCompatible
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R) : Prop :=
  ∀ i j,
    (e11AffineChartFaceBoundaryIdealSheaf R (G.indexEquiv j)
        (G.overlapFace j i)).comap (G.faceTransition i j).hom =
      e11AffineChartFaceBoundaryIdealSheaf R (G.indexEquiv i)
        (G.overlapFace i j)

/-- Boundary ideals preserved by the face transitions give equal
restrictions of the transported chart ideals on the actual overlap objects
of the scheme glue data. -/
theorem E11ToricFaceOverlapGlueData.chartBoundaryIdeal_overlapCompatible
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R)
    (hboundary : G.BoundaryTransitionCompatible) (i j : G.data.J) :
    (G.chartBoundaryIdeal i).comap (G.data.f i j) =
      (G.chartBoundaryIdeal j).comap
        (G.data.t i j ≫ G.data.f j i) := by
  rw [E11ToricFaceOverlapGlueData.chartBoundaryIdeal,
    E11ToricFaceOverlapGlueData.chartBoundaryIdeal]
  rw [← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp]
  rw [← G.overlapIso_hom_faceOpenι i j]
  have hright :
      (G.data.t i j ≫ G.data.f j i) ≫ (G.chartIso j).hom =
        (G.overlapIso i j).hom ≫ (G.faceTransition i j).hom ≫
          e11AffineChartFaceOpenι R (G.indexEquiv j) (G.overlapFace j i) := by
    calc
      (G.data.t i j ≫ G.data.f j i) ≫ (G.chartIso j).hom =
          G.data.t i j ≫ (G.data.f j i ≫ (G.chartIso j).hom) :=
        Category.assoc _ _ _
      _ = G.data.t i j ≫ ((G.overlapIso j i).hom ≫
          e11AffineChartFaceOpenι R (G.indexEquiv j) (G.overlapFace j i)) := by
        rw [G.overlapIso_hom_faceOpenι j i]
      _ = (G.data.t i j ≫ (G.overlapIso j i).hom) ≫
          e11AffineChartFaceOpenι R (G.indexEquiv j) (G.overlapFace j i) :=
        (Category.assoc _ _ _).symm
      _ = ((G.overlapIso i j).hom ≫ (G.faceTransition i j).hom) ≫
          e11AffineChartFaceOpenι R (G.indexEquiv j) (G.overlapFace j i) := by
        rw [G.transition_compatible i j]
      _ = (G.overlapIso i j).hom ≫ (G.faceTransition i j).hom ≫
          e11AffineChartFaceOpenι R (G.indexEquiv j) (G.overlapFace j i) :=
        Category.assoc _ _ _
  rw [hright]
  rw [Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp]
  rw [← e11AffineChartFaceBoundaryIdealSheaf_eq_comap,
    ← e11AffineChartFaceBoundaryIdealSheaf_eq_comap]
  rw [hboundary i j]

/-- Local descent data for the E11 boundary.  It records the already
effective ambient scheme gluing together with preservation of the canonical
boundary ideal on every overlap. -/
structure E11ToricBoundaryLocalDescentData
    (R : Type u) [CommRing R] where
  glue : E11ToricFaceOverlapGlueData R
  boundaryTransitionCompatible : glue.BoundaryTransitionCompatible

/-- Every chart inclusion of a face-localized E11 atlas is quasi-compact,
because all charts and their pairwise overlaps are affine. -/
theorem E11ToricFaceOverlapGlueData.chartInclusion_quasiCompact
    {R : Type u} [CommRing R] (G : E11ToricFaceOverlapGlueData R)
    (i : G.data.J) : QuasiCompact (G.data.ι i) :=
  schemeGlueData_ι_quasiCompact_of_affine_overlaps G.data
    (fun j => IsAffine.of_isIso (G.chartIso j).hom)
    (fun i j => IsAffine.of_isIso (G.overlapIso i j).hom) i

namespace E11ToricBoundaryLocalDescentData

/-- The chart ideals carried by local boundary descent data agree on every
pairwise overlap of the ambient scheme glue data. -/
theorem overlapCompatible
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    (i j : D.glue.data.J) :
    (D.glue.chartBoundaryIdeal i).comap (D.glue.data.f i j) =
      (D.glue.chartBoundaryIdeal j).comap
        (D.glue.data.t i j ≫ D.glue.data.f j i) :=
  D.glue.chartBoundaryIdeal_overlapCompatible
    D.boundaryTransitionCompatible i j

/-- The chart restrictions determine at most one global ideal sheaf. -/
theorem globalIdeal_unique
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    {I J : D.glue.data.glued.IdealSheafData}
    (hI : ∀ j, I.comap (D.glue.data.ι j) = D.glue.chartBoundaryIdeal j)
    (hJ : ∀ j, J.comap (D.glue.data.ι j) = D.glue.chartBoundaryIdeal j) :
    I = J := by
  apply idealSheaf_eq_of_comap_openCover D.glue.data.openCover
    (fun j => @IsAffine.of_isIso _ _ (D.glue.chartIso j).hom
      (D.glue.chartIso j).isIso_hom inferInstance) I J
  intro j
  exact (hI j).trans (hJ j).symm

/-- A concrete global ideal-sheaf candidate: the intersection of the
scheme-theoretic closures of the local boundary ideals. -/
def globalIdealCandidate
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R) :
    D.glue.data.glued.IdealSheafData :=
  ⨅ j, (D.glue.chartBoundaryIdeal j).map (D.glue.data.ι j)

/-- Every restriction of the candidate is contained in the prescribed
boundary ideal on that chart. -/
theorem globalIdealCandidate_comap_le
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    (j : D.glue.data.J) :
    D.globalIdealCandidate.comap (D.glue.data.ι j) ≤
      D.glue.chartBoundaryIdeal j := by
  apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
  exact iInf_le _ j

/-- If the prescribed local ideals have any global realization, it is the
explicit intersection candidate. -/
theorem globalIdealCandidate_eq_of_effective
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    {I : D.glue.data.glued.IdealSheafData}
    (hI : ∀ j, I.comap (D.glue.data.ι j) = D.glue.chartBoundaryIdeal j) :
    D.globalIdealCandidate = I := by
  apply le_antisymm
  · apply idealSheaf_le_of_comap_openCover D.glue.data.openCover
      (fun j => @IsAffine.of_isIso _ _ (D.glue.chartIso j).hom
      (D.glue.chartIso j).isIso_hom inferInstance)
      D.globalIdealCandidate I
    intro j
    change D.globalIdealCandidate.comap (D.glue.data.ι j) ≤
      I.comap (D.glue.data.ι j)
    rw [hI j]
    exact D.globalIdealCandidate_comap_le j
  · apply le_iInf
    intro j
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mpr
    exact (hI j).le

/-- The explicit intersection candidate has exactly the prescribed ideal
on every chart. This proves the formerly missing reverse inclusion. -/
theorem globalIdealCandidate_chart_eq
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    (i : D.glue.data.J) :
    D.globalIdealCandidate.comap (D.glue.data.ι i) =
      D.glue.chartBoundaryIdeal i := by
  classical
  letI : Finite D.glue.data.J :=
    Finite.of_equiv E11AffineChartIndex D.glue.indexEquiv.symm
  exact (idealSheaf_finiteDescent_chart_eq D.glue.data
    D.glue.chartBoundaryIdeal D.overlapCompatible
    D.glue.chartInclusion_quasiCompact i).symm

/-- Effectivity means that one ideal sheaf on the glued scheme restricts
to every canonical chart ideal. -/
def IsEffective
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R) : Prop :=
  ∃ I : D.glue.data.glued.IdealSheafData, ∀ j,
    I.comap (D.glue.data.ι j) = D.glue.chartBoundaryIdeal j

/-- All compatible face-localized E11 boundary data descend effectively. -/
theorem isEffective
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R) :
    D.IsEffective :=
  ⟨D.globalIdealCandidate, D.globalIdealCandidate_chart_eq⟩

/-- The remaining effectivity check can be reduced to the reverse inclusion
for the explicit candidate on each chart. -/
theorem isEffective_of_chart_le_candidate
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    (h : ∀ j, D.glue.chartBoundaryIdeal j ≤
      D.globalIdealCandidate.comap (D.glue.data.ι j)) :
    D.IsEffective := by
  refine ⟨D.globalIdealCandidate, ?_⟩
  intro j
  exact le_antisymm (D.globalIdealCandidate_comap_le j) (h j)

/-- Effectivity is equivalent to the sole missing inclusion for the
explicit global candidate. -/
theorem isEffective_iff_chart_le_candidate
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R) :
    D.IsEffective ↔
      ∀ j, D.glue.chartBoundaryIdeal j ≤
        D.globalIdealCandidate.comap (D.glue.data.ι j) := by
  constructor
  · rintro ⟨I, hI⟩ j
    rw [D.globalIdealCandidate_eq_of_effective hI, hI j]
  · exact D.isEffective_of_chart_le_candidate

/-- An effective local boundary datum yields the global boundary descent
object consumed by the existing SNC interface. -/
noncomputable def effectivize
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R)
    (h : D.IsEffective) : E11ToricBoundaryDescentData R := by
  choose I hI using h
  exact
    { glue := D.glue
      ideal := I
      chartIdeal_eq := hI }

/-- The canonical effective descent object uses the explicit global ideal
candidate, without choosing a witness of an existence hypothesis. -/
def toGlobalDescentData
    {R : Type u} [CommRing R] (D : E11ToricBoundaryLocalDescentData R) :
    E11ToricBoundaryDescentData R where
  glue := D.glue
  ideal := D.globalIdealCandidate
  chartIdeal_eq := D.globalIdealCandidate_chart_eq

end E11ToricBoundaryLocalDescentData

set_option maxHeartbeats 800000 in
/-- The concrete E11 face transitions preserve the canonical boundary ideal
sheaves.  Off the diagonal this is the certified monomial-unit transition;
on the diagonal it is the identity. -/
theorem e11ToricFaceOverlapGlueData_boundaryTransitionCompatible
    (R : Type) [CommRing R] :
    (e11ToricFaceOverlapGlueData R).BoundaryTransitionCompatible := by
  classical
  intro i j
  change (e11AffineChartFaceBoundaryIdealSheaf R j
      (e11AffineChartOverlapFace j i)).comap (e11ToricFaceTransition R i j).hom =
    e11AffineChartFaceBoundaryIdealSheaf R i (e11AffineChartOverlapFace i j)
  by_cases h : i = j
  · subst j
    have hdiag : (e11ToricFaceTransition R i i).hom =
        𝟙 (E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i i)) := by
      unfold e11ToricFaceTransition
      split
      · rfl
      · contradiction
    rw [hdiag]
    exact Scheme.IdealSheafData.comap_id
      (e11AffineChartFaceBoundaryIdealSheaf R i (e11AffineChartOverlapFace i i))
  · have htransition : e11ToricFaceTransition R i j =
        e11AffineChartOverlapSchemeIso R i j := by
      unfold e11ToricFaceTransition
      split
      · contradiction
      · rfl
    rw [htransition]
    exact e11AffineChartOverlapBoundaryIdealSheaf_compatible R i j

/-- The canonical 96-chart E11 atlas carries explicit local boundary
descent data with all pairwise compatibility equations proved. -/
def e11ToricBoundaryLocalDescentData
    (R : Type) [CommRing R] : E11ToricBoundaryLocalDescentData R where
  glue := e11ToricFaceOverlapGlueData R
  boundaryTransitionCompatible :=
    e11ToricFaceOverlapGlueData_boundaryTransitionCompatible R

/-- The effective global coordinate boundary of the concrete 96-chart
E11 scheme. -/
def e11ToricBoundaryDescentData
    (R : Type) [CommRing R] : E11ToricBoundaryDescentData R :=
  (e11ToricBoundaryLocalDescentData R).toGlobalDescentData

/-- T1 for the canonical glued E11 pair: its structure morphism is smooth
and its global closed boundary has the certified coordinate SNC model. -/
theorem e11ToricBoundaryDescentData_smooth_snc
    (R : Type) [CommRing R] :
    Smooth (e11ToricBoundaryDescentData R).glue.globalStructureMap ∧
      IsE11CoordinateSNCBoundary
        (e11ToricBoundaryDescentData R).glue.toE11ToricAtlasGlueData
        (e11ToricBoundaryDescentData R).ideal.subschemeι :=
  ⟨(e11ToricBoundaryDescentData R).glue.globalStructureMap_smooth,
    (e11ToricBoundaryDescentData R).toBoundary⟩

end

end E11Paper1

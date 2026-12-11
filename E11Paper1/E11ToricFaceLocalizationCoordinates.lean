module

public import E11Paper1.PartialOrthantLocalization

@[expose] public section

namespace E11Paper1

noncomputable section

open CategoryTheory AlgebraicGeometry

/-- Contravariant affine-spectrum isomorphism induced by a ring equivalence.
Kept generic to prevent repeated unfolding of the dependent E11 rings during
elaboration. -/
def specIsoOfRingEquiv
    {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of B) :=
  Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

theorem specIsoOfRingEquiv_trans
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (e : A ≃+* B) (f : B ≃+* C) :
    specIsoOfRingEquiv e ≪≫ specIsoOfRingEquiv f =
      specIsoOfRingEquiv (e.trans f) := by
  apply Iso.ext
  unfold specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom e.symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom f.symm.toRingHom) =
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (e.trans f).symm.toRingHom)
  rw [← AlgebraicGeometry.Spec.map_comp,
    AlgebraicGeometry.Spec.map_inj]
  rfl

theorem specIsoOfRingEquiv_refl
    (A : Type u) [CommRing A] :
    specIsoOfRingEquiv (RingEquiv.refl A) =
      Iso.refl (Spec (CommRingCat.of A)) := by
  apply Iso.ext
  unfold specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map (𝟙 (CommRingCat.of A)) = 𝟙 _
  simp

universe u

/-!
# Polynomial coordinates on E11 face localizations

The chart coordinate ring is already canonically equivalent to a polynomial
ring.  Since the chart face element maps to the product of the complementary
variables, the universal property of localization upgrades that equivalence
to the corresponding localization-away rings.
-/

/-- The polynomial-coordinate equivalence sends the powers of the chart face
element to the powers of the complementary-variable product. -/
theorem e11AffineChartFaceElement_powers_map
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    (Submonoid.powers (e11AffineChartFaceElement R i face)).map
        (unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)).toRingEquiv.toMonoidHom =
      Submonoid.powers (faceComplementPolynomial R face) := by
  rw [Submonoid.map_powers]
  congr 1
  simpa [faceComplementPolynomial] using
    e11AffineChartFaceElement_equiv R i face

/-- A chart face-localization ring is canonically the polynomial ring
localized at the product of variables complementary to the face. -/
def e11AffineChartFaceLocalizationPolynomialEquiv
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceLocalizationRing R i face ≃+*
      Localization.Away (faceComplementPolynomial R face) :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (e11AffineChartFaceElement R i face))
    (T := Submonoid.powers (faceComplementPolynomial R face))
    (E11AffineChartFaceLocalizationRing R i face)
    (Localization.Away (faceComplementPolynomial R face))
    (unimodularAffineToricCoordinateRingEquiv R
      (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)).toRingEquiv
    (e11AffineChartFaceElement_powers_map R i face)

/-- On the base chart ring, the localization equivalence agrees with the
existing polynomial-coordinate equivalence. -/
theorem e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4))
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    e11AffineChartFaceLocalizationPolynomialEquiv R i face
        (algebraMap _ (E11AffineChartFaceLocalizationRing R i face) x) =
      algebraMap _ (Localization.Away (faceComplementPolynomial R face))
        ((unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)) x) := by
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (S := E11AffineChartFaceLocalizationRing R i face)
    (Q := Localization.Away (faceComplementPolynomial R face))
    (e11AffineChartFaceElement_powers_map R i face) x

theorem e11AffineChartFaceLocalizationPolynomialEquiv_baseAlgebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (r : R) :
    e11AffineChartFaceLocalizationPolynomialEquiv R i face
        (algebraMap R (E11AffineChartFaceLocalizationRing R i face) r) =
      algebraMap R
        (Localization.Away (faceComplementPolynomial R face)) r := by
  let A := UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)
  let L := E11AffineChartFaceLocalizationRing R i face
  let P := MvPolynomial (Fin 4) R
  let Q := Localization.Away (faceComplementPolynomial R face)
  let e := unimodularAffineToricCoordinateRingEquiv R
    (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  calc
    e11AffineChartFaceLocalizationPolynomialEquiv R i face
          (algebraMap R L r) =
        e11AffineChartFaceLocalizationPolynomialEquiv R i face
          (algebraMap A L (algebraMap R A r)) := by
            rw [IsScalarTower.algebraMap_apply R A L]
    _ = algebraMap P Q (e (algebraMap R A r)) :=
      e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap
        R i face (algebraMap R A r)
    _ = algebraMap P Q (algebraMap R P r) := by rw [e.commutes]
    _ = algebraMap R Q r :=
      (IsScalarTower.algebraMap_apply R P Q r).symm

/-- A chart face localization is canonically the monoid algebra of its
intrinsic dual face semigroup in the common global character lattice. -/
def e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    E11AffineChartFaceLocalizationRing R i face ≃+*
      AddMonoidAlgebra R (e11AffineChartFaceDualSemigroup i face) :=
  (e11AffineChartFaceLocalizationPolynomialEquiv R i face).trans <|
    (faceLocalizationPartialOrthantRingEquiv R face).trans <|
      AddMonoidAlgebra.mapDomainRingEquiv R
        (e11AffineChartFaceDualSemigroupEquiv i face).symm

theorem e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (r : R) :
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face
        (algebraMap R (E11AffineChartFaceLocalizationRing R i face) r) =
      algebraMap R
        (AddMonoidAlgebra R (e11AffineChartFaceDualSemigroup i face)) r := by
  simp only [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv,
    RingEquiv.trans_apply]
  rw [e11AffineChartFaceLocalizationPolynomialEquiv_baseAlgebraMap,
    faceLocalizationPartialOrthantRingEquiv_algebraMap]
  change AddMonoidAlgebra.mapDomain
      (e11AffineChartFaceDualSemigroupEquiv i face).symm
      (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 r
  rw [AddMonoidAlgebra.mapDomain_single]
  simp

theorem e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_symm_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (r : R) :
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).symm
        (algebraMap R
          (AddMonoidAlgebra R (e11AffineChartFaceDualSemigroup i face)) r) =
      algebraMap R (E11AffineChartFaceLocalizationRing R i face) r := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).injective
  rw [(e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i face).apply_symm_apply]
  exact
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_algebraMap
      R i face r).symm

/-- The two intrinsic overlap semigroup algebras are identified by the
literal equality of their globally defined semigroups. -/
def e11AffineChartOverlapIntrinsicRingEquiv
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    AddMonoidAlgebra R
        (e11AffineChartFaceDualSemigroup i
          (e11AffineChartOverlapFace i j)) ≃+*
      AddMonoidAlgebra R
        (e11AffineChartFaceDualSemigroup j
          (e11AffineChartOverlapFace j i)) := by
  exact AddMonoidAlgebra.mapDomainRingEquiv R
    (e11AffineChartOverlapDualSemigroupEquiv i j)

theorem e11AffineChartOverlapIntrinsicRingEquiv_algebraMap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) (r : R) :
    e11AffineChartOverlapIntrinsicRingEquiv R i j
        (algebraMap R
          (AddMonoidAlgebra R
            (e11AffineChartFaceDualSemigroup i
              (e11AffineChartOverlapFace i j))) r) =
      algebraMap R
        (AddMonoidAlgebra R
          (e11AffineChartFaceDualSemigroup j
            (e11AffineChartOverlapFace j i))) r := by
  change AddMonoidAlgebra.mapDomain
      (e11AffineChartOverlapDualSemigroupEquiv i j)
      (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 r
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem e11AffineChartOverlapIntrinsicRingEquiv_trans_swap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapIntrinsicRingEquiv R i j).trans
        (e11AffineChartOverlapIntrinsicRingEquiv R j i) =
      RingEquiv.refl
        (AddMonoidAlgebra R
          (e11AffineChartFaceDualSemigroup i
            (e11AffineChartOverlapFace i j))) := by
  unfold e11AffineChartOverlapIntrinsicRingEquiv
  rw [← AddMonoidAlgebra.mapDomainRingEquiv_trans,
    e11AffineChartOverlapDualSemigroupEquiv_trans_swap]
  ext x m
  simp

/-- Canonical ring transition between the two face-localized coordinate
rings of a pair of global E11 charts. -/
def e11AffineChartOverlapRingEquiv
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j) ≃+*
      E11AffineChartFaceLocalizationRing R j
        (e11AffineChartOverlapFace j i) :=
  (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
      (e11AffineChartOverlapFace i j)).trans <|
    (e11AffineChartOverlapIntrinsicRingEquiv R i j).trans <|
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
        (e11AffineChartOverlapFace j i)).symm

theorem e11AffineChartOverlapRingEquiv_trans_swap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapRingEquiv R i j).trans
        (e11AffineChartOverlapRingEquiv R j i) =
      RingEquiv.refl
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i j)) := by
  unfold e11AffineChartOverlapRingEquiv
  ext x
  simp only [RingEquiv.trans_apply, RingEquiv.refl_apply]
  rw [RingEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun
    (e11AffineChartOverlapIntrinsicRingEquiv_trans_swap R i j)
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
      (e11AffineChartOverlapFace i j) x)
  simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at h
  rw [h, RingEquiv.symm_apply_apply]

/-- The canonical affine-scheme transition induced contravariantly by the
common intrinsic overlap semigroup. -/
def e11AffineChartOverlapSchemeIso
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    E11AffineChartFaceOpen R i (e11AffineChartOverlapFace i j) ≅
      E11AffineChartFaceOpen R j (e11AffineChartOverlapFace j i) :=
  specIsoOfRingEquiv (e11AffineChartOverlapRingEquiv R i j)

theorem e11AffineChartOverlapSchemeIso_hom_comp_swap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapSchemeIso R i j).hom ≫
        (e11AffineChartOverlapSchemeIso R j i).hom =
      𝟙 _ := by
  have h := e11AffineChartOverlapRingEquiv_trans_swap R i j
  have hs := congrArg specIsoOfRingEquiv h
  rw [← specIsoOfRingEquiv_trans, specIsoOfRingEquiv_refl] at hs
  simpa only [e11AffineChartOverlapSchemeIso, Iso.trans_hom, Iso.refl_hom] using
    congrArg Iso.hom hs

theorem e11AffineChartOverlapRingEquiv_algebraMap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) (r : R) :
    e11AffineChartOverlapRingEquiv R i j
        (algebraMap R
          (E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i j)) r) =
      algebraMap R
        (E11AffineChartFaceLocalizationRing R j
          (e11AffineChartOverlapFace j i)) r := by
  simp only [e11AffineChartOverlapRingEquiv, RingEquiv.trans_apply]
  rw [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_algebraMap,
    e11AffineChartOverlapIntrinsicRingEquiv_algebraMap,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_symm_algebraMap]

theorem e11AffineChartOverlapRingEquiv_symm_algebraMap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) (r : R) :
    (e11AffineChartOverlapRingEquiv R i j).symm
        (algebraMap R
          (E11AffineChartFaceLocalizationRing R j
            (e11AffineChartOverlapFace j i)) r) =
      algebraMap R
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i j)) r := by
  apply (e11AffineChartOverlapRingEquiv R i j).injective
  rw [(e11AffineChartOverlapRingEquiv R i j).apply_symm_apply]
  exact (e11AffineChartOverlapRingEquiv_algebraMap R i j r).symm

theorem e11AffineChartFaceStructureMap_eq_specMap_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) :
    e11AffineChartFaceStructureMap R i face =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (E11AffineChartFaceLocalizationRing R i face))) := by
  unfold e11AffineChartFaceStructureMap e11AffineChartFaceOpenι
    localizationAwaySpecι e11AffineChartStructureMap
    unimodularAffineToricChartStructureMap
  rw [← AlgebraicGeometry.Spec.map_comp]
  rw [AlgebraicGeometry.Spec.map_inj]
  ext r
  exact IsScalarTower.algebraMap_apply R
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))
    (E11AffineChartFaceLocalizationRing R i face) r

theorem e11AffineChartOverlapSchemeIso_hom_structureMap
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapSchemeIso R i j).hom ≫
        e11AffineChartFaceStructureMap R j
          (e11AffineChartOverlapFace j i) =
      e11AffineChartFaceStructureMap R i
        (e11AffineChartOverlapFace i j) := by
  rw [e11AffineChartFaceStructureMap_eq_specMap_algebraMap,
    e11AffineChartFaceStructureMap_eq_specMap_algebraMap]
  unfold e11AffineChartOverlapSchemeIso specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (algebraMap R
            (E11AffineChartFaceLocalizationRing R j
              (e11AffineChartOverlapFace j i)))) =
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        (algebraMap R
          (E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i j))))
  rw [← AlgebraicGeometry.Spec.map_comp,
    AlgebraicGeometry.Spec.map_inj]
  ext r
  exact e11AffineChartOverlapRingEquiv_symm_algebraMap R i j r

/-- Ring transition on an intrinsic triple overlap under cyclic permutation
of the three charts. -/
def e11AffineChartTripleOverlapCyclicRingEquiv
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    AddMonoidAlgebra R (e11AffineChartTripleOverlapDualSemigroup i j k) ≃+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup j k i) :=
  AddMonoidAlgebra.mapDomainRingEquiv R
    (e11AffineChartTripleOverlapDualSemigroupCyclicEquiv i j k)

theorem e11AffineChartTripleOverlapCyclicRingEquiv_cocycle
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapCyclicRingEquiv R i j k).trans
        ((e11AffineChartTripleOverlapCyclicRingEquiv R j k i).trans
          (e11AffineChartTripleOverlapCyclicRingEquiv R k i j)) =
      RingEquiv.refl
        (AddMonoidAlgebra R
          (e11AffineChartTripleOverlapDualSemigroup i j k)) := by
  unfold e11AffineChartTripleOverlapCyclicRingEquiv
  rw [← AddMonoidAlgebra.mapDomainRingEquiv_trans,
    ← AddMonoidAlgebra.mapDomainRingEquiv_trans,
    e11AffineChartTripleOverlapDualSemigroupCyclicEquiv_cocycle]
  ext x n
  simp

/-- Affine-scheme transition on an intrinsic triple overlap. -/
def e11AffineChartTripleOverlapCyclicSchemeIso
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    Spec (CommRingCat.of
        (AddMonoidAlgebra R
          (e11AffineChartTripleOverlapDualSemigroup i j k))) ≅
      Spec (CommRingCat.of
        (AddMonoidAlgebra R
          (e11AffineChartTripleOverlapDualSemigroup j k i))) :=
  specIsoOfRingEquiv
    (e11AffineChartTripleOverlapCyclicRingEquiv R i j k)

theorem e11AffineChartTripleOverlapCyclicSchemeIso_cocycle
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapCyclicSchemeIso R i j k).hom ≫
        (e11AffineChartTripleOverlapCyclicSchemeIso R j k i).hom ≫
          (e11AffineChartTripleOverlapCyclicSchemeIso R k i j).hom =
      𝟙 _ := by
  have h := e11AffineChartTripleOverlapCyclicRingEquiv_cocycle R i j k
  have hs := congrArg specIsoOfRingEquiv h
  rw [← specIsoOfRingEquiv_trans, ← specIsoOfRingEquiv_trans,
    specIsoOfRingEquiv_refl] at hs
  simpa only [e11AffineChartTripleOverlapCyclicSchemeIso, Iso.trans_hom, Iso.refl_hom,
    Category.assoc] using
    congrArg Iso.hom hs

end

end E11Paper1

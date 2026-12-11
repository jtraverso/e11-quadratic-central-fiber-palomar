module

public import E11Paper1.E11ToricFaceLocalizationCoordinates
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

/-!
# Affine pullbacks for E11 triple overlaps

This module connects the intrinsic triple-overlap cocycle to the literal
pullbacks required by `Scheme.GlueData`.  The first comparison is completely
generic: the pullback of two principal affine opens is the spectrum of the
tensor product of their localization rings.  The tensor product is then a
single iterated localization.
-/

/-- The literal scheme pullback of two principal affine opens is the spectrum
of the tensor product of their localization rings. -/
def localizationAwayPullbackIso
    (A : Type u) [CommRing A] (f g : A) :
    pullback (localizationAwaySpecι A f) (localizationAwaySpecι A g) ≅
      Spec (CommRingCat.of
        (Localization.Away f ⊗[A] Localization.Away g)) :=
  pullbackSpecIso A (Localization.Away f) (Localization.Away g)

/-- First projection formula after replacing the tensor-product ring of a
literal affine pullback by an equivalent intrinsic ring. -/
theorem localizationAwayPullbackIso_trans_specIso_hom_fst
    (A : Type u) [CommRing A] (f g : A)
    (Q : Type u) [CommRing Q]
    (e : Localization.Away f ⊗[A] Localization.Away g ≃+* Q) :
    ((localizationAwayPullbackIso A f g) ≪≫
        specIsoOfRingEquiv e).hom ≫
      Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) =
      pullback.fst _ _ := by
  unfold localizationAwayPullbackIso localizationAwaySpecι
  rw [Iso.trans_hom, Category.assoc, ← pullbackSpecIso_hom_fst]
  congr 1
  unfold specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom e.symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) =
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)
  rw [← AlgebraicGeometry.Spec.map_comp,
    AlgebraicGeometry.Spec.map_inj]
  ext x
  exact e.symm_apply_apply _

/-- Second projection formula after replacing the tensor-product ring of a
literal affine pullback by an equivalent intrinsic ring. -/
theorem localizationAwayPullbackIso_trans_specIso_hom_snd
    (A : Type u) [CommRing A] (f g : A)
    (Q : Type u) [CommRing Q]
    (e : Localization.Away f ⊗[A] Localization.Away g ≃+* Q) :
    ((localizationAwayPullbackIso A f g) ≪≫
        specIsoOfRingEquiv e).hom ≫
      Spec.map (CommRingCat.ofHom
        (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)) =
      pullback.snd _ _ := by
  unfold localizationAwayPullbackIso localizationAwaySpecι
  rw [Iso.trans_hom, Category.assoc, ← pullbackSpecIso_hom_snd]
  congr 1
  unfold specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom e.symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)) =
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
  rw [← AlgebraicGeometry.Spec.map_comp,
    AlgebraicGeometry.Spec.map_inj]
  ext x
  exact e.symm_apply_apply _

/-- The tensor product of two principal localizations is the localization of
the first one at the image of the second element. -/
def localizationAwayTensorIteratedEquiv
    (A : Type u) [CommRing A] (f g : A) :
    Localization.Away f ⊗[A] Localization.Away g ≃ₐ[Localization.Away f]
      Localization.Away (algebraMap A (Localization.Away f) g) :=
  IsLocalization.Away.tensorEquiv
    (Localization.Away f) g (Localization.Away g)

/-- Two principal localizations are canonically isomorphic when each
denominator becomes a unit in the localization at the other. -/
def localizationAwayRingEquivOfMutualIsUnit
    (A : Type u) [CommRing A] (f g : A)
    (hf : IsUnit (algebraMap A (Localization.Away g) f))
    (hg : IsUnit (algebraMap A (Localization.Away f) g)) :
    Localization.Away f ≃+* Localization.Away g := by
  let forward : Localization.Away f →+* Localization.Away g :=
    IsLocalization.Away.lift f hf
  let backward : Localization.Away g →+* Localization.Away f :=
    IsLocalization.Away.lift g hg
  have hleft : backward.comp forward = RingHom.id (Localization.Away f) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    simp [forward, backward]
  have hright : forward.comp backward = RingHom.id (Localization.Away g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    simp [forward, backward]
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun x ↦ RingHom.congr_fun hleft x
      right_inv := fun x ↦ RingHom.congr_fun hright x
      map_mul' := forward.map_mul
      map_add' := forward.map_add }

/-- The mutual-unit localization equivalence fixes the common base ring. -/
theorem localizationAwayRingEquivOfMutualIsUnit_algebraMap
    (A : Type u) [CommRing A] (f g : A)
    (hf : IsUnit (algebraMap A (Localization.Away g) f))
    (hg : IsUnit (algebraMap A (Localization.Away f) g)) (x : A) :
    localizationAwayRingEquivOfMutualIsUnit A f g hf hg
        (algebraMap A (Localization.Away f) x) =
      algebraMap A (Localization.Away g) x := by
  unfold localizationAwayRingEquivOfMutualIsUnit
  exact IsLocalization.Away.lift_eq
    (S := Localization.Away f) (P := Localization.Away g)
    (g := algebraMap A (Localization.Away g)) f hf x

/-- The coordinate face of the triple intersection, viewed from chart `i`. -/
def e11AffineChartTripleOverlapFace
    (i j k : E11AffineChartIndex) : Finset (Fin 4) :=
  e11AffineChartOverlapFace i j ∩ e11AffineChartOverlapFace i k

/-- The rays of the chartwise triple face are exactly the intrinsic triple
intersection of global ray sets. -/
theorem e11AffineChartTripleOverlapFace_image
    (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapFace i j k).image
        (e11AffineChartGlobalCell i) =
      e11AffineChartTripleOverlapRays i j k := by
  classical
  ext r
  change r ∈
      (e11AffineChartOverlapFace i j ∩
        e11AffineChartOverlapFace i k).image
          (e11AffineChartGlobalCell i) ↔
    r ∈ (globalRefinedCellVertices (e11AffineChartGlobalCell i) ∩
      globalRefinedCellVertices (e11AffineChartGlobalCell j)) ∩
        globalRefinedCellVertices (e11AffineChartGlobalCell k)
  constructor
  · intro hr
    obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
    have ha' := Finset.mem_inter.mp ha
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨a, Finset.mem_univ _, har⟩,
        har ▸ (Finset.mem_filter.mp ha'.1).2⟩,
      har ▸ (Finset.mem_filter.mp ha'.2).2⟩
  · intro hr
    have hr' := Finset.mem_inter.mp hr
    have hij := Finset.mem_inter.mp hr'.1
    obtain ⟨a, _ha, har⟩ := Finset.mem_image.mp hij.1
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, har⟩
    · exact har ▸ hij.2
    · exact har ▸ hr'.2

/-- The square-free complementary monomial of an intersection divides the
product of the two complementary monomials. -/
theorem faceComplementPolynomial_inter_dvd_mul
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    faceComplementPolynomial R (face₁ ∩ face₂) ∣
      faceComplementPolynomial R face₁ * faceComplementPolynomial R face₂ := by
  classical
  unfold faceComplementPolynomial
  rw [Finset.compl_inter]
  refine ⟨∏ a ∈ face₁ᶜ ∩ face₂ᶜ, MvPolynomial.X a, ?_⟩
  rw [← Finset.prod_union_inter]

/-- Conversely, the product of two complementary monomials divides the
square of the square-free complementary monomial of their intersection. -/
theorem faceComplementPolynomial_mul_dvd_inter_sq
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    faceComplementPolynomial R face₁ * faceComplementPolynomial R face₂ ∣
      faceComplementPolynomial R (face₁ ∩ face₂) ^ 2 := by
  classical
  unfold faceComplementPolynomial
  rw [Finset.compl_inter, pow_two]
  exact mul_dvd_mul
    (Finset.prod_dvd_prod_of_subset face₁ᶜ (face₁ᶜ ∪ face₂ᶜ)
      (fun a ↦ MvPolynomial.X a) Finset.subset_union_left)
    (Finset.prod_dvd_prod_of_subset face₂ᶜ (face₁ᶜ ∪ face₂ᶜ)
      (fun a ↦ MvPolynomial.X a) Finset.subset_union_right)

/-- The product complement becomes a unit after localizing at the
square-free complement of the intersection. -/
theorem faceComplementPolynomial_mul_isUnit_inter
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    IsUnit (algebraMap (MvPolynomial (Fin 4) R)
      (Localization.Away
        (faceComplementPolynomial R (face₁ ∩ face₂)))
      (faceComplementPolynomial R face₁ *
        faceComplementPolynomial R face₂)) := by
  apply isUnit_of_dvd_unit
      (map_dvd (algebraMap (MvPolynomial (Fin 4) R)
        (Localization.Away
          (faceComplementPolynomial R (face₁ ∩ face₂))))
        (faceComplementPolynomial_mul_dvd_inter_sq R face₁ face₂))
  simpa only [map_pow] using
    (IsLocalization.Away.algebraMap_isUnit
      (faceComplementPolynomial R (face₁ ∩ face₂))).pow 2

/-- The square-free intersection complement becomes a unit after localizing
at the product complement. -/
theorem faceComplementPolynomial_inter_isUnit_mul
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    IsUnit (algebraMap (MvPolynomial (Fin 4) R)
      (Localization.Away
        (faceComplementPolynomial R face₁ *
          faceComplementPolynomial R face₂))
      (faceComplementPolynomial R (face₁ ∩ face₂))) :=
  IsLocalization.Away.isUnit_of_dvd
    (S := Localization.Away
      (faceComplementPolynomial R face₁ *
        faceComplementPolynomial R face₂))
    (x := faceComplementPolynomial R face₁ *
      faceComplementPolynomial R face₂)
    (faceComplementPolynomial_inter_dvd_mul R face₁ face₂)

/-- The iterated localization at `f`, then at `g`, is the single
localization at `f * g`. -/
def localizationAwayIteratedProductEquiv
    (A : Type u) [CommRing A] (f g : A) :
    Localization.Away (algebraMap A (Localization.Away f) g) ≃+*
      Localization.Away (f * g) :=
  (IsLocalization.algEquiv (Submonoid.powers (f * g))
    (Localization.Away (algebraMap A (Localization.Away f) g))
    (Localization.Away (f * g))).toRingEquiv

/-- The localization at the product of two face-complement monomials is the
localization at the square-free complement of their intersection. -/
def faceComplementProductLocalizationEquiv
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    Localization.Away
        (faceComplementPolynomial R face₁ *
          faceComplementPolynomial R face₂) ≃+*
      Localization.Away
        (faceComplementPolynomial R (face₁ ∩ face₂)) := by
  exact localizationAwayRingEquivOfMutualIsUnit
    (MvPolynomial (Fin 4) R)
    (faceComplementPolynomial R face₁ *
      faceComplementPolynomial R face₂)
    (faceComplementPolynomial R (face₁ ∩ face₂))
    (faceComplementPolynomial_mul_isUnit_inter R face₁ face₂)
    (faceComplementPolynomial_inter_isUnit_mul R face₁ face₂)

/-- Ring of the literal affine pullback of the two face opens, in polynomial
coordinates, identified with the square-free localization of the triple
face. -/
def faceOverlapTensorTripleLocalizationEquiv
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4)) :
    TensorProduct (MvPolynomial (Fin 4) R)
        (Localization.Away (faceComplementPolynomial R face₁))
        (Localization.Away (faceComplementPolynomial R face₂)) ≃+*
      Localization.Away
        (faceComplementPolynomial R (face₁ ∩ face₂)) :=
  (localizationAwayTensorIteratedEquiv
      (MvPolynomial (Fin 4) R)
      (faceComplementPolynomial R face₁)
      (faceComplementPolynomial R face₂)).toRingEquiv |>.trans <|
    (localizationAwayIteratedProductEquiv
      (MvPolynomial (Fin 4) R)
      (faceComplementPolynomial R face₁)
      (faceComplementPolynomial R face₂)).trans <|
        faceComplementProductLocalizationEquiv R face₁ face₂

set_option backward.isDefEq.respectTransparency false in
/-- The product of two chart face elements is carried to the product of the
corresponding complementary monomials. -/
theorem e11AffineChartFaceElement_mul_powers_map
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face₁ face₂ : Finset (Fin 4)) :
    (Submonoid.powers
        (e11AffineChartFaceElement R i face₁ *
          e11AffineChartFaceElement R i face₂)).map
        (unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)).toRingEquiv.toMonoidHom =
      Submonoid.powers
        (faceComplementPolynomial R face₁ *
          faceComplementPolynomial R face₂) := by
  rw [Submonoid.map_powers]
  congr 1
  rw [map_mul]
  change (unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i) _)
      (e11AffineChartFaceElement R i face₁) *
    (unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i) _)
      (e11AffineChartFaceElement R i face₂) = _
  simpa only [faceComplementPolynomial] using
    congrArg₂ (fun x y : MvPolynomial (Fin 4) R ↦ x * y)
      (e11AffineChartFaceElement_equiv R i face₁)
      (e11AffineChartFaceElement_equiv R i face₂)

/-- The chart-ring localization at a product of face elements, expressed in
polynomial coordinates. -/
def e11AffineChartFaceProductLocalizationPolynomialEquiv
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face₁ face₂ : Finset (Fin 4)) :
    Localization.Away
        (e11AffineChartFaceElement R i face₁ *
          e11AffineChartFaceElement R i face₂) ≃+*
      Localization.Away
        (faceComplementPolynomial R face₁ *
          faceComplementPolynomial R face₂) :=
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers
      (e11AffineChartFaceElement R i face₁ *
        e11AffineChartFaceElement R i face₂))
    (T := Submonoid.powers
      (faceComplementPolynomial R face₁ *
        faceComplementPolynomial R face₂))
    (Localization.Away
      (e11AffineChartFaceElement R i face₁ *
        e11AffineChartFaceElement R i face₂))
    (Localization.Away
      (faceComplementPolynomial R face₁ *
        faceComplementPolynomial R face₂))
    (unimodularAffineToricCoordinateRingEquiv R
      (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)).toRingEquiv
    (e11AffineChartFaceElement_mul_powers_map R i face₁ face₂)

/-- The chartwise dual semigroup of the coordinate triple face is literally
the intrinsic triple-overlap semigroup. -/
theorem e11AffineChartTripleOverlapFaceDualSemigroup_eq
    (i j k : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i
        (e11AffineChartTripleOverlapFace i j k) =
      e11AffineChartTripleOverlapDualSemigroup i j k := by
  unfold e11AffineChartFaceDualSemigroup
    e11AffineChartTripleOverlapDualSemigroup
  rw [e11AffineChartTripleOverlapFace_image]

/-- Explicit identity-on-global-characters equivalence from the chartwise
triple face to its intrinsic description. -/
def e11AffineChartTripleOverlapFaceDualSemigroupEquiv
    (i j k : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i
        (e11AffineChartTripleOverlapFace i j k) ≃+
      e11AffineChartTripleOverlapDualSemigroup i j k where
  toFun m := ⟨m.1, by
    rw [← e11AffineChartTripleOverlapFaceDualSemigroup_eq i j k]
    exact m.2⟩
  invFun m := ⟨m.1, by
    rw [e11AffineChartTripleOverlapFaceDualSemigroup_eq i j k]
    exact m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Polynomial-localization stage of the literal triple-pullback
identification. -/
def e11AffineChartFaceTensorTriplePolynomialRingEquiv
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    TensorProduct
        (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i))
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i j))
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i k)) ≃+*
      Localization.Away
        (faceComplementPolynomial R
          (e11AffineChartTripleOverlapFace i j k)) :=
  (localizationAwayTensorIteratedEquiv
      (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i))
      (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
      (e11AffineChartFaceElement R i
        (e11AffineChartOverlapFace i k))).toRingEquiv |>.trans <|
    (localizationAwayIteratedProductEquiv
      (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i))
      (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
      (e11AffineChartFaceElement R i
        (e11AffineChartOverlapFace i k))).trans <|
    (e11AffineChartFaceProductLocalizationPolynomialEquiv R i
      (e11AffineChartOverlapFace i j)
      (e11AffineChartOverlapFace i k)).trans <|
    (faceComplementProductLocalizationEquiv R
      (e11AffineChartOverlapFace i j)
      (e11AffineChartOverlapFace i k))

/-- Pointwise form of the four-stage polynomial triple-pullback
identification.  Keeping this expansion in one definitional lemma prevents
dependent localization instances from being rediscovered in later proofs. -/
theorem e11AffineChartFaceTensorTriplePolynomialRingEquiv_apply
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex)
    (x : TensorProduct
      (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i))
      (E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j))
      (E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k))) :
    (e11AffineChartFaceTensorTriplePolynomialRingEquiv R i j k).toRingHom x =
      faceComplementProductLocalizationEquiv R
        (e11AffineChartOverlapFace i j) (e11AffineChartOverlapFace i k)
        (e11AffineChartFaceProductLocalizationPolynomialEquiv R i
          (e11AffineChartOverlapFace i j) (e11AffineChartOverlapFace i k)
          (localizationAwayIteratedProductEquiv
            (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
              (e11AffineChartMatrix_det_isUnit i))
            (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
            (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i k))
            (localizationAwayTensorIteratedEquiv
              (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
                (e11AffineChartMatrix_det_isUnit i))
              (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
              (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i k)) x))) :=
  rfl

/-- The tensor-to-iterated-localization comparison is an algebra equivalence
over the first localization. -/
theorem localizationAwayTensorIteratedEquiv_includeLeft
    (A : Type u) [CommRing A] (f g : A) (x : Localization.Away f) :
    localizationAwayTensorIteratedEquiv A f g
        (Algebra.TensorProduct.includeLeftRingHom
          (R := A) (A := Localization.Away f)
          (B := Localization.Away g) x) =
      algebraMap (Localization.Away f)
        (Localization.Away (algebraMap A (Localization.Away f) g)) x :=
  (localizationAwayTensorIteratedEquiv A f g).commutes x

/-- The iterated-to-product localization comparison fixes the base ring. -/
theorem localizationAwayIteratedProductEquiv_algebraMap
    (A : Type u) [CommRing A] (f g x : A) :
    localizationAwayIteratedProductEquiv A f g
        (algebraMap (Localization.Away f)
          (Localization.Away (algebraMap A (Localization.Away f) g))
          (algebraMap A (Localization.Away f) x)) =
      algebraMap A (Localization.Away (f * g)) x := by
  calc
    _ = localizationAwayIteratedProductEquiv A f g
          (algebraMap A
            (Localization.Away (algebraMap A (Localization.Away f) g)) x) :=
      congrArg (localizationAwayIteratedProductEquiv A f g)
        (IsScalarTower.algebraMap_apply A (Localization.Away f)
          (Localization.Away (algebraMap A (Localization.Away f) g)) x).symm
    _ = _ := (IsLocalization.algEquiv (Submonoid.powers (f * g))
      (Localization.Away (algebraMap A (Localization.Away f) g))
      (Localization.Away (f * g))).commutes x

/-- The product-localization coordinate change agrees with the chart
coordinate equivalence on the base ring. -/
theorem e11AffineChartFaceProductLocalizationPolynomialEquiv_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face₁ face₂ : Finset (Fin 4))
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    e11AffineChartFaceProductLocalizationPolynomialEquiv R i face₁ face₂
        (algebraMap _ _ x) =
      algebraMap _ _
        ((unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)) x) := by
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (S := Localization.Away
      (e11AffineChartFaceElement R i face₁ *
        e11AffineChartFaceElement R i face₂))
    (Q := Localization.Away
      (faceComplementPolynomial R face₁ *
        faceComplementPolynomial R face₂))
    (e11AffineChartFaceElement_mul_powers_map R i face₁ face₂) x

/-- Ring-hom form of the existing chart-localization coordinate formula. -/
theorem e11AffineChartFaceLocalizationPolynomialEquiv_toRingHom_algebraMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (face : Finset (Fin 4))
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    (e11AffineChartFaceLocalizationPolynomialEquiv R i face).toRingHom
        (algebraMap _ (E11AffineChartFaceLocalizationRing R i face) x) =
      algebraMap _ (Localization.Away (faceComplementPolynomial R face))
        ((unimodularAffineToricCoordinateRingEquiv R
          (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i)) x) :=
  e11AffineChartFaceLocalizationPolynomialEquiv_algebraMap R i face x

/-- The product-to-square-free comparison fixes the polynomial base ring. -/
theorem faceComplementProductLocalizationEquiv_algebraMap
    (R : Type u) [CommRing R] (face₁ face₂ : Finset (Fin 4))
    (x : MvPolynomial (Fin 4) R) :
    faceComplementProductLocalizationEquiv R face₁ face₂
        (algebraMap _ _ x) =
      algebraMap _
        (Localization.Away
          (faceComplementPolynomial R (face₁ ∩ face₂))) x := by
  unfold faceComplementProductLocalizationEquiv
  exact localizationAwayRingEquivOfMutualIsUnit_algebraMap
    (MvPolynomial (Fin 4) R)
    (faceComplementPolynomial R face₁ *
      faceComplementPolynomial R face₂)
    (faceComplementPolynomial R (face₁ ∩ face₂))
    (faceComplementPolynomial_mul_isUnit_inter R face₁ face₂)
    (faceComplementPolynomial_inter_isUnit_mul R face₁ face₂) x

/-- Polynomial-coordinate map induced by the first tensor projection. -/
def e11AffineChartFaceTensorTriplePolynomialFirstProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j) →+*
      Localization.Away
        (faceComplementPolynomial R
          (e11AffineChartTripleOverlapFace i j k)) :=
  (e11AffineChartFaceTensorTriplePolynomialRingEquiv R i j k).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom
      (R := UnimodularAffineToricCoordinateRing R
        (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
      (A := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j))
      (B := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k)))

/-- Polynomial-coordinate map induced by the second tensor projection. -/
def e11AffineChartFaceTensorTriplePolynomialSecondProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k) →+*
      Localization.Away
        (faceComplementPolynomial R
          (e11AffineChartTripleOverlapFace i j k)) :=
  (e11AffineChartFaceTensorTriplePolynomialRingEquiv R i j k).toRingHom.comp
    (Algebra.TensorProduct.includeRight
      (R := UnimodularAffineToricCoordinateRing R
        (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
      (A := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j))
      (B := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k))).toRingHom

set_option maxHeartbeats 30000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the polynomial triple-pullback equivalence to its first
tensor factor is the canonical localization restriction from the pair face
to the triple face. -/
theorem e11AffineChartFaceTensorTriplePolynomialRingEquiv_includeLeft
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartFaceTensorTriplePolynomialFirstProjectionRingHom R i j k =
      (faceLocalizationRestriction R
        (show e11AffineChartTripleOverlapFace i j k ⊆
            e11AffineChartOverlapFace i j from Finset.inter_subset_left)).comp
        (e11AffineChartFaceLocalizationPolynomialEquiv R i
          (e11AffineChartOverlapFace i j)).toRingHom := by
  unfold e11AffineChartFaceTensorTriplePolynomialFirstProjectionRingHom
  apply IsLocalization.ringHom_ext
    (Submonoid.powers
      (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,
    e11AffineChartFaceTensorTriplePolynomialRingEquiv_apply]
  rw [localizationAwayTensorIteratedEquiv_includeLeft,
    localizationAwayIteratedProductEquiv_algebraMap,
    e11AffineChartFaceProductLocalizationPolynomialEquiv_algebraMap,
    faceComplementProductLocalizationEquiv_algebraMap,
    e11AffineChartFaceLocalizationPolynomialEquiv_toRingHom_algebraMap]
  unfold faceLocalizationRestriction
  simp only [IsLocalization.Away.lift_eq,
    e11AffineChartTripleOverlapFace]

set_option maxHeartbeats 30000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analogous restriction formula for the second tensor factor. -/
theorem e11AffineChartFaceTensorTriplePolynomialRingEquiv_includeRight
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartFaceTensorTriplePolynomialSecondProjectionRingHom R i j k =
      (faceLocalizationRestriction R
        (show e11AffineChartTripleOverlapFace i j k ⊆
            e11AffineChartOverlapFace i k from Finset.inter_subset_right)).comp
        (e11AffineChartFaceLocalizationPolynomialEquiv R i
          (e11AffineChartOverlapFace i k)).toRingHom := by
  unfold e11AffineChartFaceTensorTriplePolynomialSecondProjectionRingHom
  apply IsLocalization.ringHom_ext
    (Submonoid.powers
      (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i k)))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,
    e11AffineChartFaceTensorTriplePolynomialRingEquiv_apply]
  rw [show Algebra.TensorProduct.includeRight.toRingHom
        (algebraMap _
          (E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i k)) x) =
      Algebra.TensorProduct.includeLeftRingHom
        (algebraMap _
          (E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i j)) x) from
      (RingHom.congr_fun
        (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
          (R := UnimodularAffineToricCoordinateRing R
            (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
          (A := E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i j))
          (B := E11AffineChartFaceLocalizationRing R i
            (e11AffineChartOverlapFace i k))) x).symm]
  rw [localizationAwayTensorIteratedEquiv_includeLeft,
    localizationAwayIteratedProductEquiv_algebraMap,
    e11AffineChartFaceProductLocalizationPolynomialEquiv_algebraMap,
    faceComplementProductLocalizationEquiv_algebraMap,
    e11AffineChartFaceLocalizationPolynomialEquiv_toRingHom_algebraMap]
  unfold faceLocalizationRestriction
  simp only [IsLocalization.Away.lift_eq,
    e11AffineChartTripleOverlapFace]

/-- The coordinate ring of the literal pullback of two E11 face opens in one
chart is canonically the intrinsic triple-overlap semigroup algebra. -/
def e11AffineChartFaceTensorTripleIntrinsicRingEquiv
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    TensorProduct
        (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i))
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i j))
        (E11AffineChartFaceLocalizationRing R i
          (e11AffineChartOverlapFace i k)) ≃+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup i j k) :=
  (e11AffineChartFaceTensorTriplePolynomialRingEquiv R i j k).trans <|
    (faceLocalizationPartialOrthantRingEquiv R
      (e11AffineChartTripleOverlapFace i j k)).trans <|
    (AddMonoidAlgebra.mapDomainRingEquiv R
      (e11AffineChartFaceDualSemigroupEquiv i
        (e11AffineChartTripleOverlapFace i j k)).symm).trans <|
      AddMonoidAlgebra.mapDomainRingEquiv R
        (e11AffineChartTripleOverlapFaceDualSemigroupEquiv i j k)

/-- The literal scheme pullback of the two overlap opens inside chart `i`
is the spectrum of the intrinsic triple-overlap semigroup algebra. -/
def e11AffineChartFacePullbackTripleIntrinsicSchemeIso
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    pullback
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j))
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i k)) ≅
      Spec (CommRingCat.of
        (AddMonoidAlgebra R
          (e11AffineChartTripleOverlapDualSemigroup i j k))) :=
  localizationAwayPullbackIso
      (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i))
      (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
      (e11AffineChartFaceElement R i
        (e11AffineChartOverlapFace i k)) ≪≫
    specIsoOfRingEquiv
      (e11AffineChartFaceTensorTripleIntrinsicRingEquiv R i j k)

/-- Inclusion of the first pair-overlap semigroup into the triple-overlap
semigroup, keeping the underlying global character fixed. -/
def e11AffineChartFirstOverlapToTripleDualSemigroupHom
    (i j k : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) →+
      e11AffineChartTripleOverlapDualSemigroup i j k where
  toFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    rw [e11AffineChartOverlapFace_image]
    have hr' := Finset.mem_inter.mp hr
    exact hr'.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of the reversed pair-overlap semigroup into the cyclically
ordered triple-overlap semigroup. -/
def e11AffineChartSecondOverlapToTripleDualSemigroupHom
    (i j k : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup j (e11AffineChartOverlapFace j i) →+
      e11AffineChartTripleOverlapDualSemigroup j k i where
  toFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    have hjk : r ∈
        globalRefinedCellVertices (e11AffineChartGlobalCell j) ∩
          globalRefinedCellVertices (e11AffineChartGlobalCell k) :=
      (Finset.mem_inter.mp hr).1
    have hi : r ∈ globalRefinedCellVertices (e11AffineChartGlobalCell i) :=
      (Finset.mem_inter.mp hr).2
    rw [e11AffineChartOverlapFace_image]
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hjk).1, hi⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate restriction from the first pair face to the triple face is
the intrinsic inclusion of global characters. -/
theorem e11AffineChartFirstOverlapToTripleDualSemigroupHom_coordinates
    (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapFaceDualSemigroupEquiv i j k).toAddMonoidHom.comp
        ((e11AffineChartFaceDualSemigroupEquiv i
          (e11AffineChartTripleOverlapFace i j k)).symm.toAddMonoidHom.comp
          (faceIntegralOrthantInclusion
            (show e11AffineChartTripleOverlapFace i j k ⊆
              e11AffineChartOverlapFace i j from Finset.inter_subset_left))) =
      (e11AffineChartFirstOverlapToTripleDualSemigroupHom i j k).comp
        (e11AffineChartFaceDualSemigroupEquiv i
          (e11AffineChartOverlapFace i j)).symm.toAddMonoidHom := by
  ext m
  rfl

/-- Coordinate restriction from the second pair face to the triple face is
the corresponding intrinsic inclusion of global characters. -/
theorem e11AffineChartSecondOverlapToTripleDualSemigroupHom_coordinates
    (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapFaceDualSemigroupEquiv j k i).toAddMonoidHom.comp
        ((e11AffineChartFaceDualSemigroupEquiv j
          (e11AffineChartTripleOverlapFace j k i)).symm.toAddMonoidHom.comp
          (faceIntegralOrthantInclusion
            (show e11AffineChartTripleOverlapFace j k i ⊆
              e11AffineChartOverlapFace j i from Finset.inter_subset_right))) =
      (e11AffineChartSecondOverlapToTripleDualSemigroupHom i j k).comp
        (e11AffineChartFaceDualSemigroupEquiv j
          (e11AffineChartOverlapFace j i)).symm.toAddMonoidHom := by
  ext m
  rfl

/-- Intrinsic first projection on overlap coordinate rings. -/
def e11AffineChartIntrinsicTripleFirstProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    AddMonoidAlgebra R
        (e11AffineChartFaceDualSemigroup i
          (e11AffineChartOverlapFace i j)) →+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup i j k) :=
  AddMonoidAlgebra.mapDomainRingHom R
    (e11AffineChartFirstOverlapToTripleDualSemigroupHom i j k)

/-- Intrinsic second projection on overlap coordinate rings. -/
def e11AffineChartIntrinsicTripleSecondProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    AddMonoidAlgebra R
        (e11AffineChartFaceDualSemigroup j
          (e11AffineChartOverlapFace j i)) →+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup j k i) :=
  AddMonoidAlgebra.mapDomainRingHom R
    (e11AffineChartSecondOverlapToTripleDualSemigroupHom i j k)

/-- Pair and cyclic transitions commute with the intrinsic projections
because all four maps keep the same global character. -/
theorem e11AffineChartIntrinsicTripleProjection_transition
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapCyclicRingEquiv R i j k).symm.toRingHom.comp
        (e11AffineChartIntrinsicTripleSecondProjectionRingHom R i j k) =
      (e11AffineChartIntrinsicTripleFirstProjectionRingHom R i j k).comp
        (e11AffineChartOverlapIntrinsicRingEquiv R i j).symm.toRingHom := by
  unfold e11AffineChartIntrinsicTripleSecondProjectionRingHom
    e11AffineChartIntrinsicTripleFirstProjectionRingHom
    e11AffineChartTripleOverlapCyclicRingEquiv
    e11AffineChartOverlapIntrinsicRingEquiv
  simp only [AddMonoidAlgebra.symm_mapDomainRingEquiv,
    AddMonoidAlgebra.toRingHom_mapDomainRingEquiv]
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp,
    ← AddMonoidAlgebra.mapDomainRingHom_comp]
  congr 1

/-- Ring map corresponding contravariantly to the first projection from the
intrinsic triple overlap. -/
def e11AffineChartTripleFirstProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j) →+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup i j k) :=
  (e11AffineChartFaceTensorTripleIntrinsicRingEquiv R i j k).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom
      (R := UnimodularAffineToricCoordinateRing R
        (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
      (A := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j))
      (B := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k)))

/-- Ring map corresponding contravariantly to the second projection from the
intrinsic triple overlap. -/
def e11AffineChartTripleSecondProjectionRingHom
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k) →+*
      AddMonoidAlgebra R
        (e11AffineChartTripleOverlapDualSemigroup i j k) :=
  (e11AffineChartFaceTensorTripleIntrinsicRingEquiv R i j k).toRingHom.comp
    (Algebra.TensorProduct.includeRight
      (R := UnimodularAffineToricCoordinateRing R
        (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i))
      (A := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i j))
      (B := E11AffineChartFaceLocalizationRing R i
        (e11AffineChartOverlapFace i k))).toRingHom

set_option maxHeartbeats 30000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first projection extracted from the literal tensor-product
comparison is the intrinsic inclusion after the existing face-coordinate
equivalence. -/
theorem e11AffineChartTripleFirstProjectionRingHom_eq_intrinsic
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartTripleFirstProjectionRingHom R i j k =
      (e11AffineChartIntrinsicTripleFirstProjectionRingHom R i j k).comp
        (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
          (e11AffineChartOverlapFace i j)).toRingHom := by
  change
    (AddMonoidAlgebra.mapDomainRingHom R
      (e11AffineChartTripleOverlapFaceDualSemigroupEquiv i j k)).comp
        ((AddMonoidAlgebra.mapDomainRingEquiv R
          (e11AffineChartFaceDualSemigroupEquiv i
            (e11AffineChartTripleOverlapFace i j k)).symm).toRingHom.comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartTripleOverlapFace i j k)).toRingHom.comp
            (e11AffineChartFaceTensorTriplePolynomialFirstProjectionRingHom
              R i j k))) =
      (AddMonoidAlgebra.mapDomainRingHom R
        (e11AffineChartFirstOverlapToTripleDualSemigroupHom i j k)).comp
        ((AddMonoidAlgebra.mapDomainRingEquiv R
          (e11AffineChartFaceDualSemigroupEquiv i
            (e11AffineChartOverlapFace i j)).symm).toRingHom.comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartOverlapFace i j)).toRingHom.comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R i
              (e11AffineChartOverlapFace i j)).toRingHom))
  rw [e11AffineChartFaceTensorTriplePolynomialRingEquiv_includeLeft]
  have hnat := congrArg
    (fun q => q.comp
      (e11AffineChartFaceLocalizationPolynomialEquiv R i
        (e11AffineChartOverlapFace i j)).toRingHom)
    (faceLocalizationPartialOrthantRingEquiv_natural R
      (show e11AffineChartTripleOverlapFace i j k ⊆
        e11AffineChartOverlapFace i j from Finset.inter_subset_left))
  have hnat' :
      (AddMonoidAlgebra.mapDomainRingHom R
        (faceIntegralOrthantInclusion
          (show e11AffineChartTripleOverlapFace i j k ⊆
            e11AffineChartOverlapFace i j from Finset.inter_subset_left))).comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartOverlapFace i j)).toRingHom.comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R i
              (e11AffineChartOverlapFace i j)).toRingHom) =
        (faceLocalizationPartialOrthantRingEquiv R
          (e11AffineChartTripleOverlapFace i j k)).toRingHom.comp
          ((faceLocalizationRestriction R
            (show e11AffineChartTripleOverlapFace i j k ⊆
              e11AffineChartOverlapFace i j from Finset.inter_subset_left)).comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R i
              (e11AffineChartOverlapFace i j)).toRingHom) := by
    simpa only [RingHom.comp_assoc] using hnat
  rw [← hnat']
  simp only [AddMonoidAlgebra.toRingHom_mapDomainRingEquiv]
  have hcoords := congrArg (AddMonoidAlgebra.mapDomainRingHom R)
    (e11AffineChartFirstOverlapToTripleDualSemigroupHom_coordinates i j k)
  simpa only [AddMonoidAlgebra.mapDomainRingHom_comp,
    RingHom.comp_assoc] using! congrArg
      (fun q => q.comp
        ((faceLocalizationPartialOrthantRingEquiv R
          (e11AffineChartOverlapFace i j)).toRingHom.comp
          (e11AffineChartFaceLocalizationPolynomialEquiv R i
            (e11AffineChartOverlapFace i j)).toRingHom)) hcoords

set_option maxHeartbeats 30000 in
set_option backward.isDefEq.respectTransparency false in
/-- The second projection extracted from the literal tensor-product
comparison is the intrinsic second inclusion after face coordinates. -/
theorem e11AffineChartTripleSecondProjectionRingHom_eq_intrinsic
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartTripleSecondProjectionRingHom R j k i =
      (e11AffineChartIntrinsicTripleSecondProjectionRingHom R i j k).comp
        (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
          (e11AffineChartOverlapFace j i)).toRingHom := by
  change
    (AddMonoidAlgebra.mapDomainRingHom R
      (e11AffineChartTripleOverlapFaceDualSemigroupEquiv j k i)).comp
        ((AddMonoidAlgebra.mapDomainRingEquiv R
          (e11AffineChartFaceDualSemigroupEquiv j
            (e11AffineChartTripleOverlapFace j k i)).symm).toRingHom.comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartTripleOverlapFace j k i)).toRingHom.comp
            (e11AffineChartFaceTensorTriplePolynomialSecondProjectionRingHom
              R j k i))) =
      (AddMonoidAlgebra.mapDomainRingHom R
        (e11AffineChartSecondOverlapToTripleDualSemigroupHom i j k)).comp
        ((AddMonoidAlgebra.mapDomainRingEquiv R
          (e11AffineChartFaceDualSemigroupEquiv j
            (e11AffineChartOverlapFace j i)).symm).toRingHom.comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartOverlapFace j i)).toRingHom.comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R j
              (e11AffineChartOverlapFace j i)).toRingHom))
  rw [e11AffineChartFaceTensorTriplePolynomialRingEquiv_includeRight]
  have hnat := congrArg
    (fun q => q.comp
      (e11AffineChartFaceLocalizationPolynomialEquiv R j
        (e11AffineChartOverlapFace j i)).toRingHom)
    (faceLocalizationPartialOrthantRingEquiv_natural R
      (show e11AffineChartTripleOverlapFace j k i ⊆
        e11AffineChartOverlapFace j i from Finset.inter_subset_right))
  have hnat' :
      (AddMonoidAlgebra.mapDomainRingHom R
        (faceIntegralOrthantInclusion
          (show e11AffineChartTripleOverlapFace j k i ⊆
            e11AffineChartOverlapFace j i from Finset.inter_subset_right))).comp
          ((faceLocalizationPartialOrthantRingEquiv R
            (e11AffineChartOverlapFace j i)).toRingHom.comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R j
              (e11AffineChartOverlapFace j i)).toRingHom) =
        (faceLocalizationPartialOrthantRingEquiv R
          (e11AffineChartTripleOverlapFace j k i)).toRingHom.comp
          ((faceLocalizationRestriction R
            (show e11AffineChartTripleOverlapFace j k i ⊆
              e11AffineChartOverlapFace j i from Finset.inter_subset_right)).comp
            (e11AffineChartFaceLocalizationPolynomialEquiv R j
              (e11AffineChartOverlapFace j i)).toRingHom) := by
    simpa only [RingHom.comp_assoc] using hnat
  rw [← hnat']
  simp only [AddMonoidAlgebra.toRingHom_mapDomainRingEquiv]
  have hcoords := congrArg (AddMonoidAlgebra.mapDomainRingHom R)
    (e11AffineChartSecondOverlapToTripleDualSemigroupHom_coordinates i j k)
  simpa only [AddMonoidAlgebra.mapDomainRingHom_comp,
    RingHom.comp_assoc] using! congrArg
      (fun q => q.comp
        ((faceLocalizationPartialOrthantRingEquiv R
          (e11AffineChartOverlapFace j i)).toRingHom.comp
          (e11AffineChartFaceLocalizationPolynomialEquiv R j
            (e11AffineChartOverlapFace j i)).toRingHom)) hcoords

set_option maxHeartbeats 30000 in
/-- Passing from the reversed chart localization to intrinsic coordinates
commutes with the inverse pair transition. -/
theorem e11AffineChartOverlapRingEquiv_symm_intrinsic
    (R : Type u) [CommRing R] (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapIntrinsicRingEquiv R i j).symm.toRingHom.comp
        (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
          (e11AffineChartOverlapFace j i)).toRingHom =
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
        (e11AffineChartOverlapFace i j)).toRingHom.comp
        (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom := by
  apply RingHom.ext
  intro x
  simp [e11AffineChartOverlapRingEquiv]

set_option maxHeartbeats 60000 in
/-- Ring-level compatibility underlying the triple-overlap projection
identity. -/
theorem e11AffineChartTripleProjection_transition_ring
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapCyclicRingEquiv R i j k).symm.toRingHom.comp
        (e11AffineChartTripleSecondProjectionRingHom R j k i) =
      (e11AffineChartTripleFirstProjectionRingHom R i j k).comp
        (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom := by
  apply DFunLike.coe_injective
  funext x
  rw [e11AffineChartTripleSecondProjectionRingHom_eq_intrinsic,
    e11AffineChartTripleFirstProjectionRingHom_eq_intrinsic]
  change
    (e11AffineChartTripleOverlapCyclicRingEquiv R i j k).symm
        (e11AffineChartIntrinsicTripleSecondProjectionRingHom R i j k
          ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
            (e11AffineChartOverlapFace j i)) x)) =
      e11AffineChartIntrinsicTripleFirstProjectionRingHom R i j k
        ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R i
          (e11AffineChartOverlapFace i j))
            ((e11AffineChartOverlapRingEquiv R i j).symm x))
  calc
    _ = e11AffineChartIntrinsicTripleFirstProjectionRingHom R i j k
        ((e11AffineChartOverlapIntrinsicRingEquiv R i j).symm
          ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
            (e11AffineChartOverlapFace j i)) x)) :=
      congrArg
        (fun q => q
          ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R j
            (e11AffineChartOverlapFace j i)) x))
        (e11AffineChartIntrinsicTripleProjection_transition R i j k)
    _ = _ := congrArg
      (e11AffineChartIntrinsicTripleFirstProjectionRingHom R i j k)
      (congrArg (fun q => q x)
        (e11AffineChartOverlapRingEquiv_symm_intrinsic R i j))

/-- On the intrinsic triple overlap, cyclic transition followed by the
second projection agrees with the first projection followed by the pairwise
chart transition.  This is the scheme-theoretic content of
`GlueData.t_fac`. -/
theorem e11AffineChartTripleProjection_transition
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapCyclicSchemeIso R i j k).hom ≫
        Spec.map (CommRingCat.ofHom
          (e11AffineChartTripleSecondProjectionRingHom R j k i)) =
      Spec.map (CommRingCat.ofHom
          (e11AffineChartTripleFirstProjectionRingHom R i j k)) ≫
        (e11AffineChartOverlapSchemeIso R i j).hom := by
  unfold e11AffineChartTripleOverlapCyclicSchemeIso
    e11AffineChartOverlapSchemeIso specIsoOfRingEquiv
  change AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        (e11AffineChartTripleOverlapCyclicRingEquiv R i j k).symm.toRingHom) ≫
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (e11AffineChartTripleSecondProjectionRingHom R j k i)) =
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (e11AffineChartTripleFirstProjectionRingHom R i j k)) ≫
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom)
  rw [← AlgebraicGeometry.Spec.map_comp,
    ← AlgebraicGeometry.Spec.map_comp,
    AlgebraicGeometry.Spec.map_inj]
  simpa using congrArg CommRingCat.ofHom
    (e11AffineChartTripleProjection_transition_ring R i j k)

/-- Triple-pullback transition obtained by conjugating the intrinsic cyclic
transition with the literal pullback comparisons. -/
def e11AffineChartTriplePullbackTransition
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    pullback
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j))
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i k)) ⟶
      pullback
        (e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j k))
        (e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j i)) :=
  (e11AffineChartFacePullbackTripleIntrinsicSchemeIso R i j k).hom ≫
    (e11AffineChartTripleOverlapCyclicSchemeIso R i j k).hom ≫
      (e11AffineChartFacePullbackTripleIntrinsicSchemeIso R j k i).inv

set_option maxHeartbeats 30000 in
/-- The triple transition has the projection prescribed by
`CategoryTheory.GlueData.t_fac`. -/
theorem e11AffineChartTriplePullbackTransition_fac
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartTriplePullbackTransition R i j k ≫
        pullback.snd
          (e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j k))
          (e11AffineChartFaceOpenι R j (e11AffineChartOverlapFace j i)) =
      pullback.fst
          (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j))
          (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i k)) ≫
        (e11AffineChartOverlapSchemeIso R i j).hom := by
  unfold e11AffineChartTriplePullbackTransition
    e11AffineChartFacePullbackTripleIntrinsicSchemeIso
    e11AffineChartFaceOpenι
  rw [← localizationAwayPullbackIso_trans_specIso_hom_snd
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix j)
      (e11AffineChartMatrix_det_isUnit j))
    (e11AffineChartFaceElement R j (e11AffineChartOverlapFace j k))
    (e11AffineChartFaceElement R j (e11AffineChartOverlapFace j i))
    (AddMonoidAlgebra R
      (e11AffineChartTripleOverlapDualSemigroup j k i))
    (e11AffineChartFaceTensorTripleIntrinsicRingEquiv R j k i)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (e11AffineChartFacePullbackTripleIntrinsicSchemeIso R i j k).hom ≫
      ((e11AffineChartTripleOverlapCyclicSchemeIso R i j k).hom ≫
        Spec.map (CommRingCat.ofHom
          (e11AffineChartTripleSecondProjectionRingHom R j k i))) =
    pullback.fst
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j))
        (e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i k)) ≫
      (e11AffineChartOverlapSchemeIso R i j).hom
  rw [e11AffineChartTripleProjection_transition]
  unfold e11AffineChartFacePullbackTripleIntrinsicSchemeIso
    e11AffineChartFaceOpenι e11AffineChartTripleFirstProjectionRingHom
  rw [← Category.assoc,
    localizationAwayPullbackIso_trans_specIso_hom_fst
    (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))
    (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i j))
    (e11AffineChartFaceElement R i (e11AffineChartOverlapFace i k))
    (AddMonoidAlgebra R
      (e11AffineChartTripleOverlapDualSemigroup i j k))
    (e11AffineChartFaceTensorTripleIntrinsicRingEquiv R i j k)]

/-- The conjugated transitions satisfy the triple cocycle formally. -/
theorem e11AffineChartTriplePullbackTransition_cocycle
    (R : Type u) [CommRing R] (i j k : E11AffineChartIndex) :
    e11AffineChartTriplePullbackTransition R i j k ≫
        e11AffineChartTriplePullbackTransition R j k i ≫
          e11AffineChartTriplePullbackTransition R k i j =
      𝟙 _ := by
  simp only [e11AffineChartTriplePullbackTransition, Category.assoc,
    Iso.inv_hom_id_assoc]
  slice_lhs 2 4 =>
    rw [e11AffineChartTripleOverlapCyclicSchemeIso_cocycle]
  simp

end

end E11Paper1

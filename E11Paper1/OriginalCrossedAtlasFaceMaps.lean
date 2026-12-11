module

public import E11Paper1.OriginalCrossedActualCommonFaceRestrictions

@[expose] public section

/-! Both branches of the full common face use the existing atlas transition,
with the same global character and a single common-face coefficient ring. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 5000
namespace OriginalCrossedAtlasFaceMaps
open OriginalCrossedFaceIntersections OriginalCrossedRawCommonFaceCharts
  OriginalExceptionalFaceLattice OriginalExceptionalActualFace
abbrev PairRing (k f g : Fin 4) := AddMonoidAlgebra ℂ (ExceptionalPair k f g)
abbrev PairSpec (k f g : Fin 4) := Spec (CommRingCat.of (PairRing k f g))

local instance chartCommRing (i : E11AffineChartIndex) :
    CommRing (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℂ _))
local instance faceCommRing (i : E11AffineChartIndex) (F : Finset (Fin 4)) :
    CommRing (E11AffineChartFaceLocalizationRing ℂ i F) :=
  inferInstanceAs (CommRing (Localization.Away (e11AffineChartFaceElement ℂ i F)))

local instance selfAction (A : Type) [Semiring A] : DistribMulAction A A :=
  (Semiring.toModule : Module A A).toDistribMulAction

def globalInclusion (i : E11AffineChartIndex) {small big : Finset (Fin 4)} (h : small ⊆ big) :
    e11AffineChartFaceDualSemigroup i big →+ e11AffineChartFaceDualSemigroup i small where
  toFun m := ⟨m.val, by
    change ∀ r ∈ small.image (e11AffineChartGlobalCell i), 0 ≤ refinedRayCharacterPairing m.val r
    intro r hr
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hr
    exact m.property _ (Finset.mem_image.mpr ⟨l,h hl,rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def leftGlobal (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k f g ⊆ F) :
    e11AffineChartFaceDualSemigroup (atlasIndex k f) F →+ ExceptionalPair k f g :=
  (globalPairEquiv k f g).symm.toAddMonoidHom.comp (globalInclusion (atlasIndex k f) h)

def leftHom (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k f g ⊆ F) :
    E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) F →+* PairRing k f g :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (leftGlobal k f g F h)).comp
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) F).toRingHom

def swapRing (k f g : Fin 4) : PairRing k g f →+* PairRing k f g :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (swapExceptional k g f).toAddMonoidHom

def rightGlobal (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k g f ⊆ F) :
    e11AffineChartFaceDualSemigroup (atlasIndex k g) F →+ ExceptionalPair k f g :=
  (swapExceptional k g f).toAddMonoidHom.comp (leftGlobal k g f F h)

def rightHom (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k g f ⊆ F) :
    E11AffineChartFaceLocalizationRing ℂ (atlasIndex k g) F →+* PairRing k f g :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ (rightGlobal k f g F h)).comp
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k g) F).toRingHom

theorem rightHom_eq (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k g f ⊆ F) :
    rightHom k f g F h = (swapRing k f g).comp (leftHom k g f F h) := by
  unfold rightHom rightGlobal swapRing leftHom
  rw [AddMonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_assoc]

theorem left_boundary (k f g : Fin 4) : leftHom k f g boundaryFace Finset.inter_subset_left =
    (exceptionalRingRestriction ℂ k f g).comp (OriginalExceptionalActualFace.actualRingIso k f).toRingHom := by
  have hm : (exceptionalRestriction k f g).comp
      (OriginalExceptionalActualFace.globalFaceEquiv k f).symm.toAddMonoidHom =
      leftGlobal k f g boundaryFace Finset.inter_subset_left := by
    apply AddMonoidHom.ext
    intro m
    exact Subtype.ext rfl
  have hi : (OriginalExceptionalActualFace.actualRingIso k f).toRingHom =
      (AddMonoidAlgebra.mapDomainRingHom ℂ (OriginalExceptionalActualFace.globalFaceEquiv k f).symm.toAddMonoidHom).comp
        (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace).toRingHom := rfl
  rw [hi]
  change leftHom k f g boundaryFace Finset.inter_subset_left =
    (AddMonoidAlgebra.mapDomainRingHom ℂ (exceptionalRestriction k f g)).comp _
  rw [← RingHom.comp_assoc, ← AddMonoidAlgebra.mapDomainRingHom_comp, hm]
  rfl

/-- Every face map is canonical on all polynomial coordinates of the chart. -/
theorem left_character (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k f g ⊆ F)
    (d : Fin 4 →₀ ℕ) (c : ℂ) :
    leftHom k f g F h (algebraMap _ (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) F)
      ((OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm (MvPolynomial.monomial d c))) =
    OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g
      (algebraMap _ (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g))
       ((OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm (MvPolynomial.monomial d c))) := by
  change AddMonoidAlgebra.mapDomain (leftGlobal k f g F h)
    (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) F
      (algebraMap _ _ ((OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm (MvPolynomial.monomial d c)))) =
    AddMonoidAlgebra.mapDomain (globalPairEquiv k f g).symm
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) (position k f g)
        (algebraMap _ _ ((OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm (MvPolynomial.monomial d c))))
  dsimp only [OriginalCrossedActualCommonFaceRestrictions.polynomialIso]
  rw [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  congr 1

theorem left_base (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k f g ⊆ F) :
    (leftHom k f g F h).comp
      (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
        (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) F)) =
    (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).toRingHom.comp
      (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
        (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g))) := by
  have hh : ((leftHom k f g F h).comp
      (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
        (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) F))).comp
        (OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm.toRingHom =
    ((OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).toRingHom.comp
      (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
        (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g)))).comp
        (OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm.toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; exact left_character k f g F h 0 c
    · intro d; exact left_character k f g F h d 1
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := (OriginalCrossedActualCommonFaceRestrictions.polynomialIso k f).symm.surjective x
  exact RingHom.congr_fun hh p

@[reassoc] theorem left_chart (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k f g ⊆ F) :
    Spec.map (CommRingCat.ofHom (leftHom k f g F h)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) F =
      (OriginalCrossedRawCommonFaceCharts.actualSchemeIso ℂ k f g).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex k f) (position k f g) := by
  change Spec.map (CommRingCat.ofHom (leftHom k f g F h)) ≫ Spec.map (CommRingCat.ofHom (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
      (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) F))) =
    Spec.map (CommRingCat.ofHom (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (OriginalCrossedActualCommonFaceRestrictions.ChartRing k f)
        (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g))))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, left_base]

def overlapLeft (k f g : Fin 4) := leftHom k f g (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g)) Finset.inter_subset_right
def overlapRight (k f g : Fin 4) := rightHom k f g (e11AffineChartOverlapFace (atlasIndex k g) (atlasIndex k f)) Finset.inter_subset_right

theorem overlap_ring (k f g : Fin 4) (x : E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f)
    (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g))) :
    overlapRight k f g (e11AffineChartOverlapRingEquiv ℂ (atlasIndex k f) (atlasIndex k g) x) = overlapLeft k f g x := by
  change AddMonoidAlgebra.mapDomain (rightGlobal k f g _ Finset.inter_subset_right)
    ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k g) _)
      ((e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k g) _).symm
        (AddMonoidAlgebra.mapDomain (e11AffineChartOverlapDualSemigroupEquiv (atlasIndex k f) (atlasIndex k g))
          (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) _ x)))) = _
  rw [RingEquiv.apply_symm_apply]
  have hh : (AddMonoidAlgebra.mapDomainRingHom ℂ (rightGlobal k f g _ Finset.inter_subset_right)).comp
      (AddMonoidAlgebra.mapDomainRingHom ℂ
        (e11AffineChartOverlapDualSemigroupEquiv (atlasIndex k f) (atlasIndex k g)).toAddMonoidHom) =
      AddMonoidAlgebra.mapDomainRingHom ℂ (leftGlobal k f g _ Finset.inter_subset_right) := by
    have hm : (rightGlobal k f g _ Finset.inter_subset_right).comp
        (e11AffineChartOverlapDualSemigroupEquiv (atlasIndex k f) (atlasIndex k g)).toAddMonoidHom =
        leftGlobal k f g _ Finset.inter_subset_right := by
      apply AddMonoidHom.ext
      intro m
      exact Subtype.ext rfl
    rw [← AddMonoidAlgebra.mapDomainRingHom_comp, hm]
  exact RingHom.congr_fun hh _

theorem spec_map_transition {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (e : A ≃+* B) (a : A →+* C) (b : B →+* C) (h : ∀ x, b (e x) = a x) :
    Spec.map (CommRingCat.ofHom a) ≫ (specIsoOfRingEquiv e).hom =
      Spec.map (CommRingCat.ofHom b) := by
  have he : a.comp e.symm.toRingHom = b := by
    apply RingHom.ext
    intro y
    change a (e.symm y) = b y
    rw [← h, RingEquiv.apply_symm_apply]
  change Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

theorem overlap_scheme (k f g : Fin 4) : Spec.map (CommRingCat.ofHom (overlapLeft k f g)) ≫
    (e11AffineChartOverlapSchemeIso ℂ (atlasIndex k f) (atlasIndex k g)).hom =
      Spec.map (CommRingCat.ofHom (overlapRight k f g)) :=
  spec_map_transition (e11AffineChartOverlapRingEquiv ℂ (atlasIndex k f) (atlasIndex k g))
    (overlapLeft k f g) (overlapRight k f g) (overlap_ring k f g)

end OriginalCrossedAtlasFaceMaps
end
end E11Paper1

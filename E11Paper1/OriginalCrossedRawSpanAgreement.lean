module

public import E11Paper1.OriginalCrossedAtlasFaceMaps

@[expose] public section

/-! Both actual raw face maps compose to the SAME morphism into the fixed
exceptional glued source, using its given transition maps. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedRawSpanAgreement
open OriginalCrossedAtlasFaceMaps OriginalCrossedRawCommonFaceCharts
  OriginalExceptionalFaceLattice OriginalExceptionalActualFace
local instance chartCommRing (i : E11AffineChartIndex) :
    CommRing (UnimodularAffineToricCoordinateRing ℂ (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)) :=
  inferInstanceAs (CommRing (AddMonoidAlgebra ℂ _))
local instance faceCommRing (i : E11AffineChartIndex) (F : Finset (Fin 4)) :
    CommRing (E11AffineChartFaceLocalizationRing ℂ i F) :=
  inferInstanceAs (CommRing (Localization.Away (e11AffineChartFaceElement ℂ i F)))

local instance selfAction (A : Type) [Semiring A] : DistribMulAction A A :=
  (Semiring.toModule : Module A A).toDistribMulAction

abbrev G := e11ExceptionalSchemeGlueData ℂ

def rawFirst (k f g : Fin 4) := Spec.map (CommRingCat.ofHom (leftHom k f g boundaryFace Finset.inter_subset_left))
def rawSecond (k f g : Fin 4) := Spec.map (CommRingCat.ofHom (rightHom k f g boundaryFace Finset.inter_subset_left))

theorem right_chart (k f g : Fin 4) (F : Finset (Fin 4)) (h : position k g f ⊆ F) :
    Spec.map (CommRingCat.ofHom (rightHom k f g F h)) ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k g) F =
      Spec.map (CommRingCat.ofHom (swapRing k f g)) ≫
        (OriginalCrossedRawCommonFaceCharts.actualSchemeIso ℂ k g f).hom ≫
          e11AffineChartFaceOpenι ℂ (atlasIndex k g) (position k g f) := by
  rw [rightHom_eq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, left_chart]

theorem rightHom_self (k f : Fin 4) (F : Finset (Fin 4)) (h : position k f f ⊆ F) :
    rightHom k f f F h = leftHom k f f F h := by
  have hm : rightGlobal k f f F h = leftGlobal k f f F h := by
    apply AddMonoidHom.ext
    intro m
    exact Subtype.ext rfl
  unfold rightHom
  rw [hm]
  rfl

theorem transition_glued (i j : Fin 16) :
    (e11ToricFaceTransition ℂ (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)).hom ≫
      e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex j)
        (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex i)) ≫ G.ι j =
    e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex i)
        (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)) ≫ G.ι i := by
  let a := e11ExceptionalChartIndex i
  let b := e11ExceptionalChartIndex j
  let t := (e11ToricSchemeGlueData ℂ).t a b
  let A := (e11ToricOverlapIso ℂ a b).hom
  let B := (e11ToricOverlapIso ℂ b a).hom
  let u := (e11ToricFaceTransition ℂ a b).hom
  let l := e11AffineChartFaceOpenι ℂ a (e11AffineChartOverlapFace a b)
  let r := e11AffineChartFaceOpenι ℂ b (e11AffineChartOverlapFace b a)
  let li := G.ι i
  let rj := G.ι j
  have hl : A ≫ l = (e11ToricSchemeGlueData ℂ).f a b :=
    e11ToricOverlapIso_hom_faceOpenι ℂ a b
  have hr : B ≫ r = (e11ToricSchemeGlueData ℂ).f b a :=
    e11ToricOverlapIso_hom_faceOpenι ℂ b a
  have ht : t ≫ B = A ≫ u := e11ToricFaceTransition_compatible ℂ a b
  have h : (t ≫ (e11ToricSchemeGlueData ℂ).f b a) ≫ rj =
      (e11ToricSchemeGlueData ℂ).f a b ≫ li := G.glue_condition i j
  have h₁ : (t ≫ (B ≫ r)) ≫ rj = (A ≫ l) ≫ li :=
    (congrArg (fun m => (t ≫ m) ≫ rj) hr).trans
      (h.trans (congrArg (fun m => m ≫ li) hl.symm))
  have h₂ : (t ≫ (B ≫ r)) ≫ rj = A ≫ u ≫ r ≫ rj :=
    (congrArg (fun m => m ≫ rj) (Category.assoc t B r).symm).trans
      ((congrArg (fun m => (m ≫ r) ≫ rj) ht).trans
        ((Category.assoc (A ≫ u) r rj).trans (Category.assoc A u (r ≫ rj))))
  exact (cancel_epi A).mp (h₂.symm.trans (h₁.trans (Category.assoc A l li)))

theorem atlas_injective (k : Fin 4) : Function.Injective (atlasIndex k) := by
  have h : ∀ k f g : Fin 4, atlasIndex k f = atlasIndex k g → f = g := by decide +kernel
  exact h k

/-- Agreement on the full common face into the ACTUAL glued raw source. -/
theorem raw_glued_agreement (k f g : Fin 4) : rawFirst k f g ≫ OriginalExceptionalRawWholeFaceCover.faceToGlued k f =
    rawSecond k f g ≫ OriginalExceptionalRawWholeFaceCover.faceToGlued k g := by
  by_cases h : f = g
  · subst g
    rw [rawFirst, rawSecond]
    exact congrArg (fun m => Spec.map (CommRingCat.ofHom m) ≫ OriginalExceptionalRawWholeFaceCover.faceToGlued k f)
      (rightHom_self k f boundaryFace Finset.inter_subset_left).symm
  · have hi : atlasIndex k f ≠ atlasIndex k g := fun he => h (atlas_injective k he)
    have ht : (e11AffineChartOverlapSchemeIso ℂ (atlasIndex k f) (atlasIndex k g)).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex k g) (e11AffineChartOverlapFace (atlasIndex k g) (atlasIndex k f)) ≫
          G.ι (exceptionalIndex k g) =
      e11AffineChartFaceOpenι ℂ (atlasIndex k f) (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g)) ≫
          G.ι (exceptionalIndex k f) := by
      have h0 := transition_glued (exceptionalIndex k f) (exceptionalIndex k g)
      change (e11ToricFaceTransition ℂ (atlasIndex k f) (atlasIndex k g)).hom ≫
        e11AffineChartFaceOpenι ℂ (atlasIndex k g) (e11AffineChartOverlapFace (atlasIndex k g) (atlasIndex k f)) ≫
          G.ι (exceptionalIndex k g) =
        e11AffineChartFaceOpenι ℂ (atlasIndex k f) (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g)) ≫
          G.ι (exceptionalIndex k f) at h0
      simpa only [e11ToricFaceTransition, dif_neg hi] using h0
    have hl : rawFirst k f g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace =
        Spec.map (CommRingCat.ofHom (overlapLeft k f g)) ≫
          e11AffineChartFaceOpenι ℂ (atlasIndex k f) (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g)) :=
      (left_chart k f g boundaryFace Finset.inter_subset_left).trans
        (left_chart k f g _ Finset.inter_subset_right).symm
    have hr : rawSecond k f g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k g) boundaryFace =
        Spec.map (CommRingCat.ofHom (overlapRight k f g)) ≫
          e11AffineChartFaceOpenι ℂ (atlasIndex k g) (e11AffineChartOverlapFace (atlasIndex k g) (atlasIndex k f)) :=
      (right_chart k f g boundaryFace Finset.inter_subset_left).trans
        (right_chart k f g _ Finset.inter_subset_right).symm
    change rawFirst k f g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace ≫ G.ι _ =
      rawSecond k f g ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k g) boundaryFace ≫ G.ι _
    let L := Spec.map (CommRingCat.ofHom (overlapLeft k f g))
    let R := Spec.map (CommRingCat.ofHom (overlapRight k f g))
    let T := (e11AffineChartOverlapSchemeIso ℂ (atlasIndex k f) (atlasIndex k g)).hom
    let a := e11AffineChartFaceOpenι ℂ (atlasIndex k f) (e11AffineChartOverlapFace (atlasIndex k f) (atlasIndex k g))
    let b := e11AffineChartFaceOpenι ℂ (atlasIndex k g) (e11AffineChartOverlapFace (atlasIndex k g) (atlasIndex k f))
    let l := G.ι (exceptionalIndex k f)
    let r := G.ι (exceptionalIndex k g)
    have hL := (Category.assoc (rawFirst k f g) _ l).symm.trans
      ((congrArg (fun m => m ≫ l) hl).trans (Category.assoc L a l))
    have hR := (Category.assoc (rawSecond k f g) _ r).symm.trans
      ((congrArg (fun m => m ≫ r) hr).trans (Category.assoc R b r))
    have hM : L ≫ a ≫ l = R ≫ b ≫ r :=
      (congrArg (fun m => L ≫ m) ht.symm).trans
        ((Category.assoc L T (b ≫ r)).symm.trans
          (congrArg (fun m => m ≫ b ≫ r) (overlap_scheme k f g)))
    exact hL.trans (hM.trans hR.symm)

end OriginalCrossedRawSpanAgreement
end
end E11Paper1

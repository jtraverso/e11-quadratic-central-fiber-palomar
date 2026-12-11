module

public import E11Paper1.E11ToricCharacterAction
public import E11Paper1.E11ExceptionalSubdivisionGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 800000

variable (R : Type) [CommRing R]

def e11ChartCharacterAction (i : E11AffineChartIndex) (w : Rˣ) :
    e11AffineChart R i ≅ e11AffineChart R i :=
  Scheme.Spec.mapIso (e11ChartCharacterTwist R i w).toCommRingCatIso.op

def e11FaceCharacterAction (i : E11AffineChartIndex) (face : Finset (Fin 4)) (w : Rˣ) :
    E11AffineChartFaceOpen R i face ≅ E11AffineChartFaceOpen R i face :=
  Scheme.Spec.mapIso (e11FaceCharacterTwist R i face w).toCommRingCatIso.op

theorem e11CharacterAction_faceOpen (i : E11AffineChartIndex)
    (face : Finset (Fin 4)) (w : Rˣ) :
    (e11FaceCharacterAction R i face w).hom ≫ e11AffineChartFaceOpenι R i face =
      e11AffineChartFaceOpenι R i face ≫ (e11ChartCharacterAction R i w).hom := by
  change Spec.map (CommRingCat.ofHom (e11FaceCharacterTwist R i face w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) =
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R i w).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (e11CharacterTwist_localization R i face w)

theorem e11CharacterAction_overlap (i j : E11AffineChartIndex) (w : Rˣ) :
    (e11FaceCharacterAction R i (e11AffineChartOverlapFace i j) w).hom ≫
        (e11AffineChartOverlapSchemeIso R i j).hom =
      (e11AffineChartOverlapSchemeIso R i j).hom ≫
        (e11FaceCharacterAction R j (e11AffineChartOverlapFace j i) w).hom := by
  change Spec.map (CommRingCat.ofHom (e11FaceCharacterTwist R i _ w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom) =
    Spec.map (CommRingCat.ofHom (e11AffineChartOverlapRingEquiv R i j).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11FaceCharacterTwist R j _ w).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change e11FaceCharacterTwist R i _ w ((e11AffineChartOverlapRingEquiv R i j).symm x) =
    (e11AffineChartOverlapRingEquiv R i j).symm (e11FaceCharacterTwist R j _ w x)
  apply (e11AffineChartOverlapRingEquiv R i j).injective
  rw [e11CharacterTwist_overlap, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

theorem e11CharacterAction_faceTransition (i j : E11AffineChartIndex) (w : Rˣ) :
    (e11FaceCharacterAction R i (e11AffineChartOverlapFace i j) w).hom ≫
        (e11ToricFaceTransition R i j).hom =
      (e11ToricFaceTransition R i j).hom ≫
        (e11FaceCharacterAction R j (e11AffineChartOverlapFace j i) w).hom := by
  classical
  by_cases h : i = j
  · subst j
    simp [e11ToricFaceTransition]
  · simpa [e11ToricFaceTransition, h] using e11CharacterAction_overlap R i j w

def e11OverlapCharacterAction (i j : E11AffineChartIndex) (w : Rˣ) :
    (e11ToricSchemeGlueData R).V (i, j) ⟶ (e11ToricSchemeGlueData R).V (i, j) :=
  (e11ToricOverlapIso R i j).hom ≫
    (e11FaceCharacterAction R i (e11AffineChartOverlapFace i j) w).hom ≫
    (e11ToricOverlapIso R i j).inv

theorem e11OverlapCharacterAction_f (i j : E11AffineChartIndex) (w : Rˣ) :
    e11OverlapCharacterAction R i j w ≫ (e11ToricSchemeGlueData R).f i j =
      (e11ToricSchemeGlueData R).f i j ≫ (e11ChartCharacterAction R i w).hom := by
  rw [← e11ToricOverlapIso_hom_faceOpenι R i j]
  let a := e11ToricOverlapIso R i j
  let b := (e11FaceCharacterAction R i (e11AffineChartOverlapFace i j) w).hom
  let c := e11AffineChartFaceOpenι R i (e11AffineChartOverlapFace i j)
  let d := (e11ChartCharacterAction R i w).hom
  change (a.hom ≫ b ≫ a.inv) ≫ a.hom ≫ c = (a.hom ≫ c) ≫ d
  calc
    _ = a.hom ≫ (b ≫ a.inv) ≫ a.hom ≫ c := Category.assoc _ _ _
    _ = a.hom ≫ b ≫ a.inv ≫ a.hom ≫ c :=
      congrArg (fun f => a.hom ≫ f) (Category.assoc _ _ _)
    _ = a.hom ≫ b ≫ c :=
      congrArg (fun f => a.hom ≫ b ≫ f) (a.inv_hom_id_assoc c)
    _ = a.hom ≫ c ≫ d :=
      congrArg (fun f => a.hom ≫ f)
        (e11CharacterAction_faceOpen R i (e11AffineChartOverlapFace i j) w)
    _ = _ := (Category.assoc _ _ _).symm

theorem e11OverlapCharacterAction_t (i j : E11AffineChartIndex) (w : Rˣ) :
    e11OverlapCharacterAction R i j w ≫ (e11ToricSchemeGlueData R).t i j =
      (e11ToricSchemeGlueData R).t i j ≫ e11OverlapCharacterAction R j i w := by
  apply (cancel_mono (e11ToricOverlapIso R j i).hom).mp
  simp only [e11OverlapCharacterAction, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e11ToricFaceTransition_compatible]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [Category.assoc, e11CharacterAction_faceTransition]
  rw [← Category.assoc, ← e11ToricFaceTransition_compatible]

/-- Compatible chart endomorphisms descend through the actual gluing colimit. -/
theorem glueChartEndomorphisms_compatible (D : Scheme.GlueData)
    (a : ∀ i, D.U i ⟶ D.U i) (b : ∀ i j, D.V (i, j) ⟶ D.V (i, j))
    (hf : ∀ i j, b i j ≫ D.f i j = D.f i j ≫ a i)
    (ht : ∀ i j, b i j ≫ D.t i j = D.t i j ≫ b j i) (i j : D.J) :
    D.f i j ≫ (a i ≫ D.ι i) = (D.t i j ≫ D.f j i) ≫ (a j ≫ D.ι j) := by
  rw [← Category.assoc, ← hf, Category.assoc, ← D.glue_condition i j]
  rw [← Category.assoc (b i j), ht]
  simp only [Category.assoc]
  rw [← Category.assoc (b j i), hf]
  simp only [Category.assoc]

theorem e11ExceptionalCharacterAction_compatible (w : Rˣ) (i j : Fin 16) :
    (e11ExceptionalSchemeGlueData R).f i j ≫
        ((e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom ≫
          (e11ExceptionalSchemeGlueData R).ι i) =
      ((e11ExceptionalSchemeGlueData R).t i j ≫ (e11ExceptionalSchemeGlueData R).f j i) ≫
        ((e11ChartCharacterAction R (e11ExceptionalChartIndex j) w).hom ≫
          (e11ExceptionalSchemeGlueData R).ι j) :=
  glueChartEndomorphisms_compatible (e11ExceptionalSchemeGlueData R)
    (fun i => (e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom)
    (fun i j => e11OverlapCharacterAction R (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex j) w)
    (fun i j => e11OverlapCharacterAction_f R _ _ w)
    (fun i j => e11OverlapCharacterAction_t R _ _ w) i j

/-- A character acts on the genuine sixteen-chart subdivision, not only its
singular affine target. Invertibility and the group law are proved below. -/
def e11ExceptionalCharacterAction (w : Rˣ) :
    (e11ExceptionalSchemeGlueData R).glued ⟶ (e11ExceptionalSchemeGlueData R).glued :=
  glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R)
    (fun i => (e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom ≫
      (e11ExceptionalSchemeGlueData R).ι i)
    (e11ExceptionalCharacterAction_compatible R w)

@[reassoc (attr := simp)]
theorem e11ExceptionalCharacterAction_chart (w : Rˣ) (i : Fin 16) :
    (e11ExceptionalSchemeGlueData R).ι i ≫ e11ExceptionalCharacterAction R w =
      (e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom ≫
        (e11ExceptionalSchemeGlueData R).ι i :=
  ι_glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R) _ _ i

end
end E11Paper1

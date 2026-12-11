module

public import E11Paper1.E11ToricCharacterGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 800000

variable (R : Type) [CommRing R]

theorem e11ChartCharacterTwist_normalForm (i : E11AffineChartIndex) (w : Rˣ)
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    (unimodularAffineToricCoordinateRingEquiv R _ _) (e11ChartCharacterTwist R i w x) =
      gradedMonoidTwist (e11ChartExponentCharacterDegree i) w
        ((unimodularAffineToricCoordinateRingEquiv R _ _) x) := by
  change (unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i))
      ((unimodularAffineToricCoordinateRingEquiv R _ _).symm
        (gradedMonoidTwist (e11ChartExponentCharacterDegree i) w
          ((unimodularAffineToricCoordinateRingEquiv R _ _) x))) = _
  exact AlgEquiv.apply_symm_apply _ _

theorem e11ChartCharacterTwist_mul_apply (i : E11AffineChartIndex) (v w : Rˣ)
    (x : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) :
    e11ChartCharacterTwist R i v (e11ChartCharacterTwist R i w x) =
      e11ChartCharacterTwist R i (v * w) x := by
  apply (unimodularAffineToricCoordinateRingEquiv R _ _).injective
  simp only [e11ChartCharacterTwist_normalForm]
  have h := congrArg (fun e : MvPolynomial (Fin 4) R ≃ₐ[R] MvPolynomial (Fin 4) R =>
    e ((unimodularAffineToricCoordinateRingEquiv R _ _) x))
      (gradedMonoidTwist_trans (e11ChartExponentCharacterDegree i) w v)
  simpa only [AlgEquiv.trans_apply, mul_comm w v] using h

theorem e11ChartCharacterAction_mul (i : E11AffineChartIndex) (v w : Rˣ) :
    (e11ChartCharacterAction R i v).hom ≫ (e11ChartCharacterAction R i w).hom =
      (e11ChartCharacterAction R i (v * w)).hom := by
  change Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R i v).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R i w).toRingHom) =
    Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R i (v * w)).toRingHom)
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact e11ChartCharacterTwist_mul_apply R i v w

theorem e11ChartCharacterAction_one (i : E11AffineChartIndex) :
    (e11ChartCharacterAction R i 1).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R i 1).toRingHom) = 𝟙 _
  rw [← Spec.map_id, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)).symm
      (gradedMonoidTwist (e11ChartExponentCharacterDegree i) 1
        ((unimodularAffineToricCoordinateRingEquiv R _ _) x)) = x
  rw [gradedMonoidTwist_one]
  exact AlgEquiv.symm_apply_apply _ _

theorem e11ExceptionalCharacterAction_mul (v w : Rˣ) :
    e11ExceptionalCharacterAction R v ≫ e11ExceptionalCharacterAction R w =
      e11ExceptionalCharacterAction R (v * w) := by
  apply CategoryTheory.Limits.Multicoequalizer.hom_ext
  intro i
  change Fin 16 at i
  change (e11ExceptionalSchemeGlueData R).ι i ≫
      (e11ExceptionalCharacterAction R v ≫ e11ExceptionalCharacterAction R w) =
    (e11ExceptionalSchemeGlueData R).ι i ≫ e11ExceptionalCharacterAction R (v * w)
  let X := (e11ExceptionalSchemeGlueData R).U i
  let Y := (e11ExceptionalSchemeGlueData R).glued
  let ι : X ⟶ Y := (e11ExceptionalSchemeGlueData R).ι i
  let a : X ⟶ X := (e11ChartCharacterAction R (e11ExceptionalChartIndex i) v).hom
  let b : X ⟶ X := (e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom
  let c : X ⟶ X := (e11ChartCharacterAction R (e11ExceptionalChartIndex i) (v * w)).hom
  let A : Y ⟶ Y := e11ExceptionalCharacterAction R v
  let B : Y ⟶ Y := e11ExceptionalCharacterAction R w
  let C : Y ⟶ Y := e11ExceptionalCharacterAction R (v * w)
  have ha : ι ≫ A = a ≫ ι := e11ExceptionalCharacterAction_chart R v i
  have hb : ι ≫ B = b ≫ ι := e11ExceptionalCharacterAction_chart R w i
  have hc : ι ≫ C = c ≫ ι := e11ExceptionalCharacterAction_chart R (v * w) i
  have hab : a ≫ b = c := e11ChartCharacterAction_mul R (e11ExceptionalChartIndex i) v w
  change ι ≫ (A ≫ B) = ι ≫ C
  calc
    ι ≫ (A ≫ B) = (ι ≫ A) ≫ B := (Category.assoc ι A B).symm
    _ = (a ≫ ι) ≫ B := congrArg (fun f : X ⟶ Y => f ≫ B) ha
    _ = a ≫ (ι ≫ B) := Category.assoc a ι B
    _ = a ≫ (b ≫ ι) := congrArg (fun f : X ⟶ Y => a ≫ f) hb
    _ = (a ≫ b) ≫ ι := (Category.assoc a b ι).symm
    _ = c ≫ ι := congrArg (fun f : X ⟶ X => f ≫ ι) hab
    _ = ι ≫ C := hc.symm

theorem e11ExceptionalCharacterAction_one :
    e11ExceptionalCharacterAction R 1 = 𝟙 _ := by
  apply CategoryTheory.Limits.Multicoequalizer.hom_ext
  intro i
  change Fin 16 at i
  change (e11ExceptionalSchemeGlueData R).ι i ≫ e11ExceptionalCharacterAction R 1 =
    (e11ExceptionalSchemeGlueData R).ι i ≫ 𝟙 _
  erw [e11ExceptionalCharacterAction_chart R 1 i, e11ChartCharacterAction_one]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The action on the subdivided source is an actual scheme automorphism. -/
def e11ExceptionalCharacterIso (w : Rˣ) :
    (e11ExceptionalSchemeGlueData R).glued ≅ (e11ExceptionalSchemeGlueData R).glued where
  hom := e11ExceptionalCharacterAction R w
  inv := e11ExceptionalCharacterAction R w⁻¹
  hom_inv_id := by rw [e11ExceptionalCharacterAction_mul, mul_inv_cancel,
    e11ExceptionalCharacterAction_one]
  inv_hom_id := by rw [e11ExceptionalCharacterAction_mul, inv_mul_cancel,
    e11ExceptionalCharacterAction_one]

def e11OriginalCharacterDegree : E11OriginalLocalDualSemigroup →+ ℤ where
  toFun m := m.val 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem e11ExceptionalCharacterExponent_degree (i : Fin 16) (m : E11OriginalLocalDualSemigroup) :
    e11ChartExponentCharacterDegree (e11ExceptionalChartIndex i)
      (e11ExceptionalCharacterExponentHom i m) = e11OriginalCharacterDegree m := by
  change e11FaceCharacterDegree _ ∅
    ((e11AffineChartFaceDualSemigroupEquiv _ ∅).symm
      (finsuppNatToFaceIntegralOrthant ∅ (e11ExceptionalCharacterExponentHom i m))) = _
  rw [e11ExceptionalCharacterExponentHom_face]
  rfl

theorem e11ExceptionalSubdivisionCoordinateHom_character_single
    (i : Fin 16) (w : Rˣ) (m : E11OriginalLocalDualSemigroup) (r : R) :
    e11ChartCharacterTwist R (e11ExceptionalChartIndex i) w
      (e11ExceptionalSubdivisionCoordinateHom R i (AddMonoidAlgebra.single m r)) =
    e11ExceptionalSubdivisionCoordinateHom R i
      (gradedMonoidTwist e11OriginalCharacterDegree w (AddMonoidAlgebra.single m r)) := by
  rw [e11ExceptionalSubdivisionCoordinateHom_single, e11ChartCharacterTwist_monomial,
    gradedMonoidTwist_single, e11ExceptionalSubdivisionCoordinateHom_single,
    e11ExceptionalCharacterExponent_degree]

/-- Equivariance of the subdivision on every element of the singular cone ring. -/
theorem e11ExceptionalSubdivisionCoordinateHom_character (i : Fin 16) (w : Rˣ) :
    (e11ChartCharacterTwist R (e11ExceptionalChartIndex i) w).toRingHom.comp
      (e11ExceptionalSubdivisionCoordinateHom R i) =
    (e11ExceptionalSubdivisionCoordinateHom R i).comp
      (gradedMonoidTwist e11OriginalCharacterDegree w).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    exact e11ExceptionalSubdivisionCoordinateHom_character_single R i w 0 r
  · intro m
    exact e11ExceptionalSubdivisionCoordinateHom_character_single R i w m 1

def e11OriginalCharacterIso (w : Rˣ) :
    Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) ≅
      Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) :=
  Scheme.Spec.mapIso (gradedMonoidTwist e11OriginalCharacterDegree w).toRingEquiv.toCommRingCatIso.op

theorem e11ExceptionalSubdivisionChartMap_character (i : Fin 16) (w : Rˣ) :
    (e11ChartCharacterAction R (e11ExceptionalChartIndex i) w).hom ≫
        e11ExceptionalSubdivisionChartMap R i =
      e11ExceptionalSubdivisionChartMap R i ≫ (e11OriginalCharacterIso R w).hom := by
  change Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist R _ w).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom R i)) =
    Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom R i)) ≫
      Spec.map (CommRingCat.ofHom (gradedMonoidTwist e11OriginalCharacterDegree w).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (e11ExceptionalSubdivisionCoordinateHom_character R i w)

/-- The torus-character action lifts to the actual subdivision morphism. -/
theorem e11ExceptionalSubdivisionMap_character (w : Rˣ) :
    (e11ExceptionalCharacterIso R w).hom ≫ e11ExceptionalSubdivisionMap R =
      e11ExceptionalSubdivisionMap R ≫ (e11OriginalCharacterIso R w).hom := by
  apply CategoryTheory.Limits.Multicoequalizer.hom_ext
  intro i
  change Fin 16 at i
  change (e11ExceptionalSchemeGlueData R).ι i ≫
      (e11ExceptionalCharacterAction R w ≫ e11ExceptionalSubdivisionMap R) =
    (e11ExceptionalSchemeGlueData R).ι i ≫
      (e11ExceptionalSubdivisionMap R ≫ (e11OriginalCharacterIso R w).hom)
  erw [e11ExceptionalCharacterAction_chart_assoc R w i, Category.assoc,
    e11ExceptionalSubdivisionMap_chart R i, e11ExceptionalSubdivisionMap_chart_assoc R i]
  exact e11ExceptionalSubdivisionChartMap_character R i w

/-- The ratio cocycle is satisfied on the modified source itself. This does
not yet assert effective descent or identify the manuscript's coefficient base. -/
theorem e11ExceptionalCharacterIso_ratio_cocycle (w₁ w₂ w₃ : Rˣ) :
    (e11ExceptionalCharacterIso R (w₁⁻¹ * w₂)).hom ≫
        (e11ExceptionalCharacterIso R (w₂⁻¹ * w₃)).hom =
      (e11ExceptionalCharacterIso R (w₁⁻¹ * w₃)).hom := by
  change e11ExceptionalCharacterAction R _ ≫ e11ExceptionalCharacterAction R _ = _
  rw [e11ExceptionalCharacterAction_mul]
  congr 1
  simp [mul_assoc]

end
end E11Paper1

module

public import E11Paper1.E11SpecializedDeckInvolution

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)
variable (K : Type) [CommRing K] (φ : E11EvenBaseAlgebra K →+* B)

/-- The universal equation map restricted to one of the sixteen actual charts. -/
def e11ExceptionalChartEquationMap (i : Fin 16) :=
  (e11ExceptionalSchemeGlueData K).ι i ≫ e11ExceptionalEquationSubdivisionMap K

/-- A chart of the specialized model, not an assumed affine realization. -/
def e11UnitTwistedExceptionalChart (i : Fin 16) : Scheme :=
  pullback (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u)

instance e11UnitTwistedExceptionalChart_isAffine (i : Fin 16) :
    IsAffine (e11UnitTwistedExceptionalChart u K φ i) := by
  unfold e11UnitTwistedExceptionalChart e11ExceptionalChartEquationMap
  letI : IsAffine ((e11ExceptionalSchemeGlueData K).U i) :=
    inferInstanceAs (IsAffine (e11AffineChart K (e11ExceptionalChartIndex i)))
  infer_instance

def e11UnitTwistedExceptionalChartInclusion (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ e11UnitTwistedExceptionalModel K φ u :=
  pullback.map _ _ _ _ ((e11ExceptionalSchemeGlueData K).ι i) (𝟙 _) (𝟙 _)
    (by simp [e11ExceptionalChartEquationMap])
    ((Category.comp_id _).trans (Category.id_comp _).symm)

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalChartInclusion_fst (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (e11ExceptionalSchemeGlueData K).ι i := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalChartInclusion_snd (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫ pullback.snd _ _ =
      pullback.snd _ _ := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)


/-- The chart inclusion is the actual base change of the original atlas inclusion. -/
theorem e11UnitTwistedExceptionalChartInclusion_isPullback (i : Fin 16) :
    IsPullback (e11UnitTwistedExceptionalChartInclusion u K φ i)
      (pullback.fst (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u))
      (pullback.fst (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u))
      ((e11ExceptionalSchemeGlueData K).ι i) := by
  have whole : IsPullback
      (e11UnitTwistedExceptionalChartInclusion u K φ i ≫ pullback.snd _ _)
      (pullback.fst (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u))
      (e11UnitUntwistedCoverMap K φ u)
      ((e11ExceptionalSchemeGlueData K).ι i ≫ e11ExceptionalEquationSubdivisionMap K) := by
    erw [e11UnitTwistedExceptionalChartInclusion_snd u K φ i]
    exact (IsPullback.of_hasPullback (e11ExceptionalChartEquationMap K i)
      (e11UnitUntwistedCoverMap K φ u)).flip
  exact whole.of_right (e11UnitTwistedExceptionalChartInclusion_fst u K φ i)
    (IsPullback.of_hasPullback (e11ExceptionalEquationSubdivisionMap K)
      (e11UnitUntwistedCoverMap K φ u)).flip

instance e11UnitTwistedExceptionalChartInclusion_isOpenImmersion (i : Fin 16) :
    IsOpenImmersion (e11UnitTwistedExceptionalChartInclusion u K φ i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (e11UnitTwistedExceptionalChartInclusion_isPullback u K φ i).flip
    ((e11ExceptionalSchemeGlueData K).ι_isOpenImmersion i)

theorem e11ExceptionalChartEquationMap_character (i : Fin 16) :
    (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom ≫
        e11ExceptionalChartEquationMap K i =
      e11ExceptionalChartEquationMap K i ≫
        (e11EquationCharacterSchemeIso K (-1) (by simp)).hom := by
  unfold e11ExceptionalChartEquationMap
  erw [← Category.assoc, ← e11ExceptionalCharacterAction_chart K (-1) i]
  change ((e11ExceptionalSchemeGlueData K).ι i ≫
    (e11ExceptionalCharacterIso K (-1)).hom) ≫ _ = _
  rw [Category.assoc, e11ExceptionalEquationSubdivisionMap_character K (-1) (by simp)]
  simp only [Category.assoc]

/-- The global deck action restricts to every specialized affine chart. -/
def e11UnitTwistedExceptionalChartDeck (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ e11UnitTwistedExceptionalChart u K φ i :=
  pullback.map _ _ _ _
    (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom
    (quadraticUnitNormalizedDeckIso u (φ (e11BaseQuarticMonomial K))).hom
    (e11EquationCharacterSchemeIso K (-1) (by simp)).hom
    (e11ExceptionalChartEquationMap_character K i).symm
    (e11UnitUntwistedCoverMap_deck u K φ).symm

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalChartDeck_fst (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫
        (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalChartDeck_snd (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (quadraticUnitNormalizedDeckIso u (φ (e11BaseQuarticMonomial K))).hom :=
  pullback.lift_snd _ _ _

theorem e11UnitTwistedExceptionalChartDeck_sq (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫
      e11UnitTwistedExceptionalChartDeck u K φ i = 𝟙 _ := by
  apply pullback.hom_ext
  · have h : (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom ≫
        (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom = 𝟙 _ := by
      rw [e11ChartCharacterAction_mul]
      simpa only [neg_mul_neg, one_mul] using e11ChartCharacterAction_one K (e11ExceptionalChartIndex i)
    erw [Category.assoc, e11UnitTwistedExceptionalChartDeck_fst u K φ i,
      ← Category.assoc, e11UnitTwistedExceptionalChartDeck_fst u K φ i, Category.assoc,
      h, Category.comp_id]
  · erw [Category.assoc, e11UnitTwistedExceptionalChartDeck_snd u K φ i,
      ← Category.assoc, e11UnitTwistedExceptionalChartDeck_snd u K φ i, Category.assoc,
      quadraticUnitNormalizedDeckIso_sq, Category.comp_id]

def e11UnitTwistedExceptionalChartDeckIso (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ≅ e11UnitTwistedExceptionalChart u K φ i where
  hom := e11UnitTwistedExceptionalChartDeck u K φ i
  inv := e11UnitTwistedExceptionalChartDeck u K φ i
  hom_inv_id := e11UnitTwistedExceptionalChartDeck_sq u K φ i
  inv_hom_id := e11UnitTwistedExceptionalChartDeck_sq u K φ i

theorem e11UnitTwistedExceptionalChartDeck_inclusion (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫
        e11UnitTwistedExceptionalChartInclusion u K φ i =
      e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalDeck u K φ := by
  apply pullback.hom_ext
  · erw [Category.assoc, e11UnitTwistedExceptionalChartInclusion_fst u K φ i,
      ← Category.assoc, e11UnitTwistedExceptionalChartDeck_fst u K φ i, Category.assoc,
      ← e11ExceptionalCharacterAction_chart K (-1) i]
    erw [Category.assoc (e11UnitTwistedExceptionalChartInclusion u K φ i),
      e11UnitTwistedExceptionalDeck_fst u K φ]
    let a := e11ExceptionalCharacterAction K (-1)
    let j := e11UnitTwistedExceptionalChartInclusion u K φ i
    let p := pullback.fst (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u)
    exact (congrArg (fun f => f ≫ a)
      (e11UnitTwistedExceptionalChartInclusion_fst u K φ i)).symm.trans (Category.assoc j p a)
  · erw [Category.assoc, e11UnitTwistedExceptionalChartInclusion_snd u K φ i,
      e11UnitTwistedExceptionalChartDeck_snd u K φ i]
    erw [Category.assoc, e11UnitTwistedExceptionalDeck_snd u K φ, ← Category.assoc,
      e11UnitTwistedExceptionalChartInclusion_snd u K φ i]
    rfl

def e11UnitTwistedExceptionalChartCoverProjection (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of
    (X ^ 2 - C (algebraMap B (QuadraticUnitCover u) (φ (e11BaseQuarticMonomial K))))))

theorem e11UnitTwistedExceptionalChartDeck_over_cover (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫
        e11UnitTwistedExceptionalChartCoverProjection u K φ i =
      e11UnitTwistedExceptionalChartCoverProjection u K φ i ≫ (quadraticUnitDeckIso u).hom := by
  unfold e11UnitTwistedExceptionalChartCoverProjection
  erw [← Category.assoc, e11UnitTwistedExceptionalChartDeck_snd u K φ i, Category.assoc,
    quadraticUnitNormalizedDeckIso_over_cover, Category.assoc]

theorem e11UnitTwistedExceptionalChartInclusion_over_cover (i : Fin 16) :
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalCoverProjection u K φ =
      e11UnitTwistedExceptionalChartCoverProjection u K φ i := by
  unfold e11UnitTwistedExceptionalCoverProjection e11UnitTwistedExceptionalChartCoverProjection
  erw [← Category.assoc, e11UnitTwistedExceptionalChartInclusion_snd u K φ i]

theorem e11UnitTwistedExceptionalChartDeck_over_twisted (i : Fin 16) :
    e11UnitTwistedExceptionalChartDeck u K φ i ≫
      e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalMap K φ u =
      e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalMap K φ u := by
  rw [← Category.assoc, e11UnitTwistedExceptionalChartDeck_inclusion,
    Category.assoc, e11UnitTwistedExceptionalDeck_over_twisted]

end
end E11Paper1

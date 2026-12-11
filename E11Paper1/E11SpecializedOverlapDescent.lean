module

public import E11Paper1.E11SpecializedAffineDescent
public import E11Paper1.QuadraticAffineDescentBaseChange

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

def e11ExceptionalOverlapCharacterDeck (i j : Fin 16) :
    (e11ExceptionalSchemeGlueData K).V (i, j) ⟶
      (e11ExceptionalSchemeGlueData K).V (i, j) :=
  e11OverlapCharacterAction K (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j) (-1)

@[reassoc (attr := simp)]
theorem e11ExceptionalOverlapCharacterDeck_f (i j : Fin 16) :
    e11ExceptionalOverlapCharacterDeck K i j ≫ (e11ExceptionalSchemeGlueData K).f i j =
      (e11ExceptionalSchemeGlueData K).f i j ≫
        (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom :=
  e11OverlapCharacterAction_f K _ _ (-1)

theorem e11ExceptionalOverlapCharacterDeck_sq (i j : Fin 16) :
    e11ExceptionalOverlapCharacterDeck K i j ≫
      e11ExceptionalOverlapCharacterDeck K i j = 𝟙 _ := by
  letI : IsOpenImmersion ((e11ExceptionalSchemeGlueData K).f i j) :=
    (e11ExceptionalSchemeGlueData K).f_open i j
  apply (cancel_mono ((e11ExceptionalSchemeGlueData K).f i j)).mp
  simp only [Category.assoc, e11ExceptionalOverlapCharacterDeck_f,
    e11ExceptionalOverlapCharacterDeck_f_assoc, Category.id_comp]
  erw [← Category.assoc, e11ExceptionalOverlapCharacterDeck_f K i j, Category.assoc]
  have h : (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom ≫
      (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom = 𝟙 _ := by
    rw [e11ChartCharacterAction_mul]
    simpa only [neg_mul_neg, one_mul] using e11ChartCharacterAction_one K (e11ExceptionalChartIndex i)
  exact (congrArg (fun g => (e11ExceptionalSchemeGlueData K).f i j ≫ g) h).trans
    (Category.comp_id _)

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The actual atlas overlap, pulled back to the specialized i-th chart. -/
def e11UnitTwistedExceptionalOverlap (i j : Fin 16) : Scheme :=
  pullback ((e11ExceptionalSchemeGlueData K).f i j)
    (pullback.fst (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u))

instance e11UnitTwistedExceptionalOverlap_isAffine (i j : Fin 16) :
    IsAffine (e11UnitTwistedExceptionalOverlap K u φ i j) := by
  let e := e11ToricOverlapIso K (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
  letI : IsAffine ((e11ExceptionalSchemeGlueData K).V (i, j)) :=
    @IsAffine.of_isIso _ _ e.hom e.isIso_hom inferInstance
  letI : IsAffine ((e11ExceptionalSchemeGlueData K).U i) :=
    inferInstanceAs (IsAffine (e11AffineChart K (e11ExceptionalChartIndex i)))
  unfold e11UnitTwistedExceptionalOverlap
  infer_instance

def e11UnitTwistedExceptionalOverlapInclusion (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitTwistedExceptionalChart u K φ i :=
  pullback.snd _ _

instance e11UnitTwistedExceptionalOverlapInclusion_isOpenImmersion (i j : Fin 16) :
    IsOpenImmersion (e11UnitTwistedExceptionalOverlapInclusion K u φ i j) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (IsPullback.of_hasPullback ((e11ExceptionalSchemeGlueData K).f i j)
      (pullback.fst (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u)))
    ((e11ExceptionalSchemeGlueData K).f_open i j)

def e11UnitTwistedExceptionalOverlapDeck (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitTwistedExceptionalOverlap K u φ i j :=
  pullback.map _ _ _ _ (e11ExceptionalOverlapCharacterDeck K i j)
    (e11UnitTwistedExceptionalChartDeck u K φ i)
    (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom
    (e11ExceptionalOverlapCharacterDeck_f K i j).symm
    (e11UnitTwistedExceptionalChartDeck_fst u K φ i).symm

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapDeck_fst (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ e11ExceptionalOverlapCharacterDeck K i j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapDeck_inclusion (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫
        e11UnitTwistedExceptionalOverlapInclusion K u φ i j =
      e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitTwistedExceptionalChartDeck u K φ i :=
  pullback.lift_snd _ _ _

theorem e11UnitTwistedExceptionalOverlapDeck_sq (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫
      e11UnitTwistedExceptionalOverlapDeck K u φ i j = 𝟙 _ := by
  apply pullback.hom_ext
  · erw [Category.assoc, e11UnitTwistedExceptionalOverlapDeck_fst K u φ i j,
      ← Category.assoc, e11UnitTwistedExceptionalOverlapDeck_fst K u φ i j, Category.assoc,
      e11ExceptionalOverlapCharacterDeck_sq K i j, Category.comp_id]
  · change _ ≫ e11UnitTwistedExceptionalOverlapInclusion K u φ i j = _
    simp only [Category.assoc, e11UnitTwistedExceptionalOverlapDeck_inclusion,
      e11UnitTwistedExceptionalOverlapDeck_inclusion_assoc, Category.id_comp]
    rw [e11UnitTwistedExceptionalChartDeck_sq, Category.comp_id]
    rfl

def e11UnitTwistedExceptionalOverlapDeckIso (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ≅ e11UnitTwistedExceptionalOverlap K u φ i j where
  hom := e11UnitTwistedExceptionalOverlapDeck K u φ i j
  inv := e11UnitTwistedExceptionalOverlapDeck K u φ i j
  hom_inv_id := e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j
  inv_hom_id := e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j

def e11UnitTwistedExceptionalOverlapCoverProjection (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
    e11UnitTwistedExceptionalChartCoverProjection u K φ i

theorem e11UnitTwistedExceptionalOverlapDeck_over_cover (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫
        e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j =
      e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j ≫
        (quadraticUnitDeckIso u).hom := by
  unfold e11UnitTwistedExceptionalOverlapCoverProjection
  rw [e11UnitTwistedExceptionalOverlapDeck_inclusion_assoc,
    e11UnitTwistedExceptionalChartDeck_over_cover, Category.assoc]

def e11UnitDescendedExceptionalOverlap (i j : Fin 16) : Scheme :=
  Spec (CommRingCat.of (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j))))

def e11UnitExceptionalOverlapDescentMap (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitDescendedExceptionalOverlap K u φ i j :=
  quadraticAffineSchemeDescentMap (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)

def e11UnitDescendedExceptionalOverlapBaseMap (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlap K u φ i j ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)))

theorem e11UnitExceptionalOverlapDescent_isPullback (i j : Fin 16) [Invertible (2 : B)] :
    IsPullback (e11UnitExceptionalOverlapDescentMap K u φ i j)
      (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
      (e11UnitDescendedExceptionalOverlapBaseMap K u φ i j)
      (quadraticUnitCoverMap u) :=
  quadraticAffineSchemeEffectiveDescent_isPullback u
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)

/-- The overlap map on fixed sections. -/
def e11UnitDescendedExceptionalOverlapInclusion (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlap K u φ i j ⟶ e11UnitDescendedExceptionalChart u K φ i :=
  quadraticEquivariantSchemeDescendedMap
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j)

theorem e11UnitDescendedExceptionalOverlapInclusion_factor (i j : Fin 16) :
    e11UnitExceptionalOverlapDescentMap K u φ i j ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ i j =
      e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitExceptionalChartDescentMap u K φ i :=
  quadraticEquivariantSchemeDescendedMap_factor
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j)

theorem e11UnitDescendedExceptionalOverlapInclusion_over_base (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitDescendedExceptionalChartBaseMap u K φ i =
      e11UnitDescendedExceptionalOverlapBaseMap K u φ i j :=
  quadraticAffineSchemeDescendedMap_over_base u
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i) rfl
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)

/-- The actual overlap inclusion is the base change of the descended inclusion. -/
theorem e11UnitDescendedExceptionalOverlapInclusion_isPullback
    (i j : Fin 16) [Invertible (2 : B)] :
    IsPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitExceptionalOverlapDescentMap K u φ i j)
      (e11UnitExceptionalChartDescentMap u K φ i)
      (e11UnitDescendedExceptionalOverlapInclusion K u φ i j) :=
  quadraticEquivariantSchemeDescendedMap_isPullback u
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i) rfl
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)

instance e11UnitDescendedExceptionalOverlapInclusion_isOpenImmersion
    (i j : Fin 16) [Invertible (2 : B)] :
    IsOpenImmersion (e11UnitDescendedExceptionalOverlapInclusion K u φ i j) :=
  quadraticEquivariantSchemeDescendedMap_isOpenImmersion u
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i) rfl
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)

end
end E11Paper1

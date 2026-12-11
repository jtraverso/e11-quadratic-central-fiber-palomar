module

public import E11Paper1.E11SpecializedOverlapDescent
public import E11Paper1.QuadraticEquivariantSchemeFunctor

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

theorem e11ExceptionalOverlapEquation_compatible (i j : Fin 16) :
    (e11ExceptionalSchemeGlueData K).f i j ≫ e11ExceptionalChartEquationMap K i =
      ((e11ExceptionalSchemeGlueData K).t i j ≫ (e11ExceptionalSchemeGlueData K).f j i) ≫
        e11ExceptionalChartEquationMap K j := by
  simpa only [e11ExceptionalChartEquationMap, Category.assoc] using
    congrArg (fun f => f ≫ e11ExceptionalEquationSubdivisionMap K)
      ((e11ExceptionalSchemeGlueData K).glue_condition i j).symm

def e11UnitTwistedExceptionalOverlapOtherChart (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitTwistedExceptionalChart u K φ j :=
  pullback.lift
    (pullback.fst _ _ ≫ (e11ExceptionalSchemeGlueData K).t i j ≫
      (e11ExceptionalSchemeGlueData K).f j i)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
      pullback.snd (e11ExceptionalChartEquationMap K i) (e11UnitUntwistedCoverMap K φ u)) (by
        dsimp only [e11UnitTwistedExceptionalOverlapInclusion]
        erw [Category.assoc, ← e11ExceptionalOverlapEquation_compatible K i j,
          ← Category.assoc, pullback.condition, Category.assoc, pullback.condition]
        exact (Category.assoc _ _ _).symm
        )

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapOtherChart_fst (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (e11ExceptionalSchemeGlueData K).t i j ≫
        (e11ExceptionalSchemeGlueData K).f j i :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapOtherChart_snd (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫ pullback.snd _ _ =
      e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The original atlas transition lifted to the actual specialized overlap. -/
def e11UnitTwistedExceptionalOverlapSwap (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitTwistedExceptionalOverlap K u φ j i :=
  pullback.lift (pullback.fst _ _ ≫ (e11ExceptionalSchemeGlueData K).t i j)
    (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j)
    (by
      exact (Category.assoc _ _ _).trans
        (e11UnitTwistedExceptionalOverlapOtherChart_fst K u φ i j).symm)

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapSwap_fst (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (e11ExceptionalSchemeGlueData K).t i j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapSwap_inclusion (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitTwistedExceptionalOverlapInclusion K u φ j i =
      e11UnitTwistedExceptionalOverlapOtherChart K u φ i j :=
  pullback.lift_snd _ _ _

def e11UnitTwistedExceptionalOverlapGlobalInclusion (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ⟶ e11UnitTwistedExceptionalModel K φ u :=
  e11UnitTwistedExceptionalOverlapInclusion K u φ i j ≫
    e11UnitTwistedExceptionalChartInclusion u K φ i

instance e11UnitTwistedExceptionalOverlapGlobalInclusion_isOpenImmersion (i j : Fin 16) :
    IsOpenImmersion (e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j) := by
  unfold e11UnitTwistedExceptionalOverlapGlobalInclusion
  infer_instance

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapSwap_global (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ j i =
      e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j := by
  unfold e11UnitTwistedExceptionalOverlapGlobalInclusion
  apply pullback.hom_ext
  · erw [← Category.assoc, e11UnitTwistedExceptionalOverlapSwap_inclusion K u φ i j,
      Category.assoc, e11UnitTwistedExceptionalChartInclusion_fst u K φ j,
      ← Category.assoc, e11UnitTwistedExceptionalOverlapOtherChart_fst K u φ i j,
      Category.assoc, ← Category.assoc ((e11ExceptionalSchemeGlueData K).t i j),
      (e11ExceptionalSchemeGlueData K).glue_condition i j]
    erw [Category.assoc (e11UnitTwistedExceptionalOverlapInclusion K u φ i j),
      e11UnitTwistedExceptionalChartInclusion_fst u K φ i]
    unfold e11UnitTwistedExceptionalOverlapInclusion
    erw [← Category.assoc, pullback.condition, Category.assoc]
  · erw [← Category.assoc, e11UnitTwistedExceptionalOverlapSwap_inclusion K u φ i j,
      Category.assoc, e11UnitTwistedExceptionalChartInclusion_snd u K φ j,
      e11UnitTwistedExceptionalOverlapOtherChart_snd K u φ i j]
    erw [Category.assoc (e11UnitTwistedExceptionalOverlapInclusion K u φ i j),
      e11UnitTwistedExceptionalChartInclusion_snd u K φ i]

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapDeck_global (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫
        e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j =
      e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j ≫
        e11UnitTwistedExceptionalDeck u K φ := by
  unfold e11UnitTwistedExceptionalOverlapGlobalInclusion
  rw [e11UnitTwistedExceptionalOverlapDeck_inclusion_assoc,
    e11UnitTwistedExceptionalChartDeck_inclusion, Category.assoc]

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapSwap_swap (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
      e11UnitTwistedExceptionalOverlapSwap K u φ j i = 𝟙 _ := by
  apply (cancel_mono (e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j)).mp
  simp only [Category.assoc, e11UnitTwistedExceptionalOverlapSwap_global,
    Category.id_comp]

theorem e11UnitTwistedExceptionalOverlapSwap_deck (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapDeck K u φ i j ≫
        e11UnitTwistedExceptionalOverlapSwap K u φ i j =
      e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitTwistedExceptionalOverlapDeck K u φ j i := by
  apply (cancel_mono (e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ j i)).mp
  simp only [Category.assoc, e11UnitTwistedExceptionalOverlapSwap_global,
    e11UnitTwistedExceptionalOverlapDeck_global,
    e11UnitTwistedExceptionalOverlapSwap_global_assoc]

def e11UnitTwistedExceptionalOverlapSwapIso (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlap K u φ i j ≅ e11UnitTwistedExceptionalOverlap K u φ j i where
  hom := e11UnitTwistedExceptionalOverlapSwap K u φ i j
  inv := e11UnitTwistedExceptionalOverlapSwap K u φ j i
  hom_inv_id := e11UnitTwistedExceptionalOverlapSwap_swap K u φ i j
  inv_hom_id := e11UnitTwistedExceptionalOverlapSwap_swap K u φ j i

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapGlobalInclusion_over_cover (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j ≫
        e11UnitTwistedExceptionalCoverProjection u K φ =
      e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j := by
  simp [e11UnitTwistedExceptionalOverlapGlobalInclusion,
    e11UnitTwistedExceptionalOverlapCoverProjection,
    e11UnitTwistedExceptionalChartInclusion_over_cover, Category.assoc]

theorem e11UnitTwistedExceptionalOverlapSwap_over_cover (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitTwistedExceptionalOverlapCoverProjection K u φ j i =
      e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j := by
  rw [← e11UnitTwistedExceptionalOverlapGlobalInclusion_over_cover K u φ j i,
    e11UnitTwistedExceptionalOverlapSwap_global_assoc,
    e11UnitTwistedExceptionalOverlapGlobalInclusion_over_cover]

/-- The descended transition and its inverse are constructed from the actual
equivariant specialized transition, not from an assumed gluing interface. -/
def e11UnitDescendedExceptionalOverlapSwapIso (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlap K u φ i j ≅ e11UnitDescendedExceptionalOverlap K u φ j i :=
  quadraticEquivariantSchemeDescendedIso
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ j i)
    (e11UnitTwistedExceptionalOverlapSwapIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapSwap_deck K u φ i j)

theorem e11UnitDescendedExceptionalOverlapSwap_factor (i j : Fin 16) :
    e11UnitExceptionalOverlapDescentMap K u φ i j ≫
        (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom =
      e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitExceptionalOverlapDescentMap K u φ j i :=
  quadraticEquivariantSchemeDescendedMap_factor
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ j i)
    (e11UnitTwistedExceptionalOverlapSwap K u φ i j)
    (e11UnitTwistedExceptionalOverlapSwap_deck K u φ i j)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalOverlapSwap_swap (i j : Fin 16) :
    (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
      (e11UnitDescendedExceptionalOverlapSwapIso K u φ j i).hom = 𝟙 _ := by
  change quadraticEquivariantSchemeDescendedMap _ _
      (e11UnitTwistedExceptionalOverlapSwap K u φ i j) _ ≫
    quadraticEquivariantSchemeDescendedMap _ _
      (e11UnitTwistedExceptionalOverlapSwap K u φ j i) _ = _
  erw [quadraticEquivariantSchemeDescendedMap_comp _ _ _ _ _ _ _ (by simp)]
  simpa using! quadraticEquivariantSchemeDescendedMap_id
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)

theorem e11UnitDescendedExceptionalOverlapSwap_over_base (i j : Fin 16) :
    (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
        e11UnitDescendedExceptionalOverlapBaseMap K u φ j i =
      e11UnitDescendedExceptionalOverlapBaseMap K u φ i j :=
  quadraticAffineSchemeDescendedMap_over_base u
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ j i)
    (e11UnitTwistedExceptionalOverlapSwap K u φ i j)
    (e11UnitTwistedExceptionalOverlapSwap_deck K u φ i j)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ j i)
    (e11UnitTwistedExceptionalOverlapSwap_over_cover K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ j i)

end
end E11Paper1

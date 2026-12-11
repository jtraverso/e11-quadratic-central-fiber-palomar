module

public import E11Paper1.E11SpecializedOverlapTransitions
public import E11Paper1.QuadraticAffineSchemeDescentEpi

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The specialized overlap is the actual intersection of the two charts
inside the constructed model, with the stated two projections. -/
theorem e11UnitTwistedExceptionalOverlap_isPullback (i j : Fin 16) :
    IsPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j)
      (e11UnitTwistedExceptionalChartInclusion u K φ i)
      (e11UnitTwistedExceptionalChartInclusion u K φ j) := by
  have original : IsPullback ((e11ExceptionalSchemeGlueData K).f i j)
      ((e11ExceptionalSchemeGlueData K).t i j ≫ (e11ExceptionalSchemeGlueData K).f j i)
      ((e11ExceptionalSchemeGlueData K).ι i) ((e11ExceptionalSchemeGlueData K).ι j) :=
    IsPullback.of_isLimit ((e11ExceptionalSchemeGlueData K).vPullbackConeIsLimit i j)
  have whole := (IsPullback.of_hasPullback ((e11ExceptionalSchemeGlueData K).f i j)
    (pullback.fst (e11ExceptionalChartEquationMap K i)
      (e11UnitUntwistedCoverMap K φ u))).flip.paste_vert original
  have whole' : IsPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫ pullback.fst _ _)
      (e11UnitTwistedExceptionalChartInclusion u K φ i ≫
        e11UnitTwistedExceptionalProjection K φ u)
      ((e11ExceptionalSchemeGlueData K).ι j) := by
    simpa only [e11UnitTwistedExceptionalOverlapOtherChart_fst,
      e11UnitTwistedExceptionalProjection, e11UnitTwistedExceptionalChartInclusion_fst,
      Category.assoc] using! whole
  apply whole'.of_bot _ (e11UnitTwistedExceptionalChartInclusion_isPullback u K φ j)
  have h := (e11UnitTwistedExceptionalOverlapSwap_global K u φ i j).symm
  simpa only [e11UnitTwistedExceptionalOverlapGlobalInclusion, Category.assoc,
    e11UnitTwistedExceptionalOverlapSwap_inclusion_assoc] using h

instance e11UnitTwistedExceptionalOverlapDiagonal_isIso (i : Fin 16) :
    IsIso (e11UnitTwistedExceptionalOverlapInclusion K u φ i i) := by
  exact (IsPullback.of_hasPullback ((e11ExceptionalSchemeGlueData K).f i i)
    (pullback.fst (e11ExceptionalChartEquationMap K i)
      (e11UnitUntwistedCoverMap K φ u))).isIso_snd_of_isIso
        ((e11ExceptionalSchemeGlueData K).f_id i)

instance e11UnitDescendedExceptionalOverlapDiagonal_isIso (i : Fin 16) :
    IsIso (e11UnitDescendedExceptionalOverlapInclusion K u φ i i) :=
  inferInstanceAs (IsIso (quadraticEquivariantSchemeDescendedIso
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (asIso (e11UnitTwistedExceptionalOverlapInclusion K u φ i i))
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i i)).hom)

theorem e11UnitTwistedExceptionalOverlapSwap_diagonal (i : Fin 16) :
    e11UnitTwistedExceptionalOverlapSwap K u φ i i = 𝟙 _ := by
  apply (cancel_mono (e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i i)).mp
  simp only [e11UnitTwistedExceptionalOverlapSwap_global, Category.id_comp]

theorem e11UnitDescendedExceptionalOverlapSwap_diagonal (i : Fin 16) :
    (e11UnitDescendedExceptionalOverlapSwapIso K u φ i i).hom = 𝟙 _ := by
  change quadraticEquivariantSchemeDescendedMap _ _
    (e11UnitTwistedExceptionalOverlapSwap K u φ i i) _ = _
  simpa only [e11UnitTwistedExceptionalOverlapSwap_diagonal] using!
    quadraticEquivariantSchemeDescendedMap_id
      (e11UnitTwistedExceptionalOverlapDeckIso K u φ i i)

def e11UnitDescendedExceptionalOverlapOtherChart (i j : Fin 16) :
    e11UnitDescendedExceptionalOverlap K u φ i j ⟶ e11UnitDescendedExceptionalChart u K φ j :=
  (e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
    e11UnitDescendedExceptionalOverlapInclusion K u φ j i

instance e11UnitDescendedExceptionalOverlapOtherChart_isOpenImmersion
    (i j : Fin 16) [Invertible (2 : B)] :
    IsOpenImmersion (e11UnitDescendedExceptionalOverlapOtherChart K u φ i j) := by
  unfold e11UnitDescendedExceptionalOverlapOtherChart
  infer_instance

attribute [reassoc] e11UnitDescendedExceptionalOverlapSwap_factor
  e11UnitDescendedExceptionalOverlapInclusion_factor
  e11UnitDescendedExceptionalChartFamilyMap_factor

@[reassoc]
theorem e11UnitDescendedExceptionalOverlapOtherChart_factor (i j : Fin 16) :
    e11UnitExceptionalOverlapDescentMap K u φ i j ≫
        e11UnitDescendedExceptionalOverlapOtherChart K u φ i j =
      e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫
        e11UnitExceptionalChartDescentMap u K φ j := by
  simp only [e11UnitDescendedExceptionalOverlapOtherChart,
    e11UnitDescendedExceptionalOverlapSwap_factor_assoc,
    e11UnitDescendedExceptionalOverlapInclusion_factor,
    e11UnitTwistedExceptionalOverlapSwap_inclusion_assoc]

instance e11UnitExceptionalOverlapDescentMap_epi (i j : Fin 16) [Invertible (2 : B)] :
    Epi (e11UnitExceptionalOverlapDescentMap K u φ i j) :=
  quadraticAffineSchemeDescentMap_epi u
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)

/-- The local descended maps to the twisted equation agree on every overlap. -/
theorem e11UnitDescendedExceptionalChartFamilyMap_compatible
    (i j : Fin 16) [Invertible (2 : B)] :
    e11UnitDescendedExceptionalOverlapOtherChart K u φ i j ≫
        e11UnitDescendedExceptionalChartFamilyMap u K φ j =
      e11UnitDescendedExceptionalOverlapInclusion K u φ i j ≫
        e11UnitDescendedExceptionalChartFamilyMap u K φ i := by
  apply (cancel_epi (e11UnitExceptionalOverlapDescentMap K u φ i j)).mp
  simp only [e11UnitDescendedExceptionalOverlapOtherChart_factor_assoc,
    e11UnitDescendedExceptionalOverlapInclusion_factor_assoc,
    e11UnitDescendedExceptionalChartFamilyMap_factor]
  have h := congrArg (fun f => f ≫ e11UnitTwistedExceptionalMap K φ u)
    (e11UnitTwistedExceptionalOverlapSwap_global K u φ i j)
  simpa only [e11UnitTwistedExceptionalOverlapGlobalInclusion, Category.assoc,
    e11UnitTwistedExceptionalOverlapSwap_inclusion_assoc] using h

end
end E11Paper1

module

public import E11Paper1.E11ExceptionalGlobalRayComponentIdeals
public import E11Paper1.AffineIdealSheafBaseChange
public import E11Paper1.E11CoveredCoordinateStratumSmoothness

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

theorem e11ChartCharacterTwist_rayComponentIdeal (i : E11AffineChartIndex) (w : Kˣ) (r : RefinedRay) :
    Ideal.map (e11ChartCharacterTwist K i w).toRingHom (e11AffineChartRayComponentIdeal K i r) =
      e11AffineChartRayComponentIdeal K i r := by
  by_cases hr : r ∈ globalRefinedCellVertices (e11AffineChartGlobalCell i)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    rw [e11AffineChartRayComponentIdeal_present, e11ChartCharacterTwist_componentIdeal]
  · rw [e11AffineChartRayComponentIdeal_absent K i r hr, Ideal.map_top]

theorem e11ChartCharacterAction_rayComponentIdealSheaf (i : E11AffineChartIndex) (w : Kˣ)
    (r : RefinedRay) :
    (e11AffineChartRayComponentIdealSheaf K i r).comap (e11ChartCharacterAction K i w).hom =
      e11AffineChartRayComponentIdealSheaf K i r := by
  change (specIdealSheafOfIdeal (e11AffineChartRayComponentIdeal K i r)).comap
    (Spec.map (CommRingCat.ofHom (e11ChartCharacterTwist K i w).toRingHom)) = _
  rw [specIdealSheafOfIdeal_comap_specMap_any, e11ChartCharacterTwist_rayComponentIdeal]
  rfl

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- Global ray component ideals on the ACTUAL specialized root-covered model,
obtained from the already effectively glued exceptional toric components. -/
def e11UnitCoveredGlobalRayComponentIdealSheaf (r : RefinedRay) :
    (e11UnitTwistedExceptionalModel K φ u).IdealSheafData :=
  (e11ExceptionalGlobalRayComponentIdealSheaf K r).comap (e11UnitTwistedExceptionalProjection K φ u)

def e11UnitCoveredChartRayComponentIdeal (i : Fin 16) (r : RefinedRay) :
    Ideal Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) :=
  Ideal.map (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11AffineChartRayComponentIdeal K (e11ExceptionalChartIndex i) r)

def e11UnitCoveredChartRayComponentIdealSheaf (i : Fin 16) (r : RefinedRay) :
    (e11UnitTwistedExceptionalChart u K φ i).IdealSheafData :=
  (specIdealSheafOfIdeal (e11UnitCoveredChartRayComponentIdeal K u φ i r)).comap
    (e11UnitTwistedExceptionalChart u K φ i).isoSpec.hom

theorem e11UnitCoveredChartRayComponentIdeal_present (i : Fin 16) (k : Fin 4) :
    e11UnitCoveredChartRayComponentIdeal K u φ i
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k) =
    e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k := by
  rw [e11UnitCoveredChartRayComponentIdeal, e11AffineChartRayComponentIdeal_present]
  simp [e11AffineChartCoordinateComponentIdeal, Ideal.map_span, Set.image_singleton,
    e11UnitCoveredExceptionalCoordinateComponentIdeal, e11UnitCoveredExceptionalChartCoordinate]

theorem e11UnitCoveredChartRayComponentIdeal_absent (i : Fin 16) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    e11UnitCoveredChartRayComponentIdeal K u φ i r = ⊤ := by
  rw [e11UnitCoveredChartRayComponentIdeal, e11AffineChartRayComponentIdeal_absent K _ r hr,
    Ideal.map_top]

theorem e11UnitCoveredGlobalRayComponentIdealSheaf_chart_toric (r : RefinedRay) (i : Fin 16) :
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    (e11AffineChartRayComponentIdealSheaf K (e11ExceptionalChartIndex i) r).comap
      (e11UnitCoveredExceptionalChartToricMap K u φ i) := by
  unfold e11UnitCoveredGlobalRayComponentIdealSheaf
  rw [← Scheme.IdealSheafData.comap_comp]
  change (e11ExceptionalGlobalRayComponentIdealSheaf K r).comap
    (e11UnitTwistedExceptionalChartInclusion u K φ i ≫ CategoryTheory.Limits.pullback.fst _ _) = _
  rw [e11UnitTwistedExceptionalChartInclusion_fst]
  refine (Scheme.IdealSheafData.comap_comp (e11ExceptionalGlobalRayComponentIdealSheaf K r)
    (e11UnitCoveredExceptionalChartToricMap K u φ i) ((e11ExceptionalSchemeGlueData K).ι i)).trans ?_
  exact congrArg (fun I => I.comap (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11ExceptionalGlobalRayComponentIdealSheaf_chart K r i)

theorem e11UnitCoveredGlobalRayComponentIdealSheaf_chart (r : RefinedRay) (i : Fin 16) :
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    e11UnitCoveredChartRayComponentIdealSheaf K u φ i r := by
  rw [e11UnitCoveredGlobalRayComponentIdealSheaf_chart_toric,
    ← affineSchemePullbackSectionHom_spec (e11UnitCoveredExceptionalChartToricMap K u φ i),
    Scheme.IdealSheafData.comap_comp]
  unfold e11AffineChartRayComponentIdealSheaf
  rw [specIdealSheafOfIdeal_comap_specMap_any]
  rfl

/-- Every global label is separately invariant under the actual deck action.
This does not allow the action to permute distinct ray components. -/
theorem e11UnitCoveredGlobalRayComponentIdealSheaf_deck (r : RefinedRay) :
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap (e11UnitTwistedExceptionalDeck u K φ) =
      e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r := by
  apply idealSheaf_eq_of_comap_openCover (e11UnitTwistedExceptionalOpenCover K u φ)
    (fun i => e11UnitTwistedExceptionalChart_isAffine u K φ i)
  intro i
  change Fin 16 at i
  change ((e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitTwistedExceptionalDeck u K φ)).comap (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap (e11UnitTwistedExceptionalChartInclusion u K φ i)
  rw [← Scheme.IdealSheafData.comap_comp,
    ← e11UnitTwistedExceptionalChartDeck_inclusion u K φ i,
    Scheme.IdealSheafData.comap_comp, e11UnitCoveredGlobalRayComponentIdealSheaf_chart_toric K u φ r i,
    ← Scheme.IdealSheafData.comap_comp]
  have hp : e11UnitTwistedExceptionalChartDeck u K φ i ≫
      e11UnitCoveredExceptionalChartToricMap K u φ i =
    e11UnitCoveredExceptionalChartToricMap K u φ i ≫
      (e11ChartCharacterAction K (e11ExceptionalChartIndex i) (-1)).hom :=
    e11UnitTwistedExceptionalChartDeck_fst u K φ i
  rw [hp, Scheme.IdealSheafData.comap_comp, e11ChartCharacterAction_rayComponentIdealSheaf]

end
end E11Paper1

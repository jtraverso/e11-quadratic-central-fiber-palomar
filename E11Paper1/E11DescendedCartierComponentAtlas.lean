module

public import E11Paper1.E11DescendedCoordinateGenerators
public import E11Paper1.E11DescendedCentralFiberRayProduct

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- A generator on the literal fixed-section chart, using its global ray
label. The empty product makes an absent ray's generator equal to one. -/
def e11UnitDescendedChartRayComponentGenerator (i : Fin 16) (r : RefinedRay) :
    quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)) :=
  ∏ k ∈ Finset.univ.filter
    (fun k => e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k = r),
      e11UnitDescendedExceptionalCoordinateGenerator K u φ i k

theorem e11UnitDescendedChartRayComponentGenerator_present (i : Fin 16) (k : Fin 4) :
    e11UnitDescendedChartRayComponentGenerator K u φ i
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k) =
    e11UnitDescendedExceptionalCoordinateGenerator K u φ i k := by
  have hf : Finset.univ.filter (fun l =>
      e11AffineChartGlobalCell (e11ExceptionalChartIndex i) l =
        e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k) = {k} := by
    ext l
    simp [(e11AffineChartGlobalCell_injective (e11ExceptionalChartIndex i)).eq_iff]
  simp [e11UnitDescendedChartRayComponentGenerator, hf]

theorem e11UnitDescendedChartRayComponentGenerator_absent (i : Fin 16) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    e11UnitDescendedChartRayComponentGenerator K u φ i r = 1 := by
  have hf : Finset.univ.filter (fun k =>
      e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k = r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact hr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
  simp [e11UnitDescendedChartRayComponentGenerator, hf]

def e11UnitDescendedChartCentralFiberGenerator (i : Fin 16) :
    quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)) :=
  ∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedChartRayComponentGenerator K u φ i r

variable [Invertible (2 : B)]

theorem e11UnitDescendedChartRayComponentIdeal_span (i : Fin 16) (r : RefinedRay) :
    e11UnitDescendedChartRayComponentIdeal K u φ i r =
    Ideal.span {e11UnitDescendedChartRayComponentGenerator K u φ i r} := by
  by_cases hr : r ∈ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    rw [e11UnitDescendedChartRayComponentIdeal_present,
      e11UnitDescendedChartRayComponentGenerator_present,
      e11UnitDescendedExceptionalCoordinateComponentIdeal_span]
  · rw [e11UnitDescendedChartRayComponentIdeal_absent K u φ i r hr,
      e11UnitDescendedChartRayComponentGenerator_absent K u φ i r hr,
      Ideal.span_singleton_one]

theorem e11UnitDescendedExceptionalCentralFiber_kernel_chart_span (i : Fin 16) :
    (e11UnitDescendedExceptionalCentralFiberι K u φ).ker.comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
    specIdealSheafOfIdeal (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}) := by
  rw [e11UnitDescendedExceptionalCentralFiber_kernel_eq_rayProduct]
  let f := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i
  refine (@idealSheaf_comap_finset_prod_of_isOpenImmersion _ _ RefinedRay f
    ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι_isOpenImmersion i)
    e11ExceptionalRayLabels (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ)).trans ?_
  have h (r : RefinedRay) : (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap f =
      specIdealSheafOfIdeal (Ideal.span {e11UnitDescendedChartRayComponentGenerator K u φ i r}) :=
    (e11UnitDescendedGlobalRayComponentIdealSheaf_chart K u φ r i).trans
      (congrArg specIdealSheafOfIdeal (e11UnitDescendedChartRayComponentIdeal_span K u φ i r))
  refine (Finset.prod_congr rfl (fun r _ => h r)).trans ?_
  let a := e11UnitDescendedChartRayComponentGenerator K u φ i
  exact (specIdealSheafOfIdeal_finset_prod e11ExceptionalRayLabels
    (fun r => Ideal.span {a r})).symm.trans <|
    congrArg specIdealSheafOfIdeal (ideal_span_singleton_finset_prod e11ExceptionalRayLabels a).symm

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartRayComponentGenerator_regular (i : Fin 16) (r : RefinedRay) :
    IsRegular (e11UnitDescendedChartRayComponentGenerator K u φ i r) := by
  exact IsRegular.prod (fun k _ => e11UnitDescendedExceptionalCoordinateGenerator_regular K u φ i k)

/-- The explicit affine-local effective-Cartier condition on every existing
descended chart. No abstract divisor property is supplied as a premise. -/
theorem e11UnitDescendedGlobalRayComponent_locallyRegularPrincipal (r : RefinedRay) :
    ∀ i : Fin 16,
      IsRegular (e11UnitDescendedChartRayComponentGenerator K u φ i r) ∧
      (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap
        ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
      specIdealSheafOfIdeal (Ideal.span {e11UnitDescendedChartRayComponentGenerator K u φ i r}) := by
  intro i
  refine ⟨e11UnitDescendedChartRayComponentGenerator_regular K u φ i r, ?_⟩
  rw [e11UnitDescendedGlobalRayComponentIdealSheaf_chart,
    e11UnitDescendedChartRayComponentIdealSheaf, e11UnitDescendedChartRayComponentIdeal_span]

theorem e11UnitDescendedChartCentralFiberGenerator_regular (i : Fin 16) :
    IsRegular (e11UnitDescendedChartCentralFiberGenerator K u φ i) := by
  exact IsRegular.prod (fun r _ => e11UnitDescendedChartRayComponentGenerator_regular K u φ i r)

/-- The actual central fibre itself has a regular principal ideal on each
chart of its existing Zariski cover; the fibre was not replaced by its reduction. -/
theorem e11UnitDescendedExceptionalCentralFiber_locallyRegularPrincipal :
    ∀ i : Fin 16,
      IsRegular (e11UnitDescendedChartCentralFiberGenerator K u φ i) ∧
      (e11UnitDescendedExceptionalCentralFiberι K u φ).ker.comap
        ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
      specIdealSheafOfIdeal (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}) := by
  intro i
  exact ⟨e11UnitDescendedChartCentralFiberGenerator_regular K u φ i,
    e11UnitDescendedExceptionalCentralFiber_kernel_chart_span K u φ i⟩

end
end E11Paper1

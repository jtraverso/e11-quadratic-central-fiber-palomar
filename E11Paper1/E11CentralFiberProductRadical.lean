module

public import E11Paper1.RegularQuotientIdealProducts
public import E11Paper1.E11CoordinateQuotientRegularity
public import E11Paper1.E11GlobalRayStratumReducedness
public import E11Paper1.E11DescendedCartierComponentAtlas

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitCoveredExceptionalCoordinateProduct_eq_intersection (i : Fin 16) :
    Ideal.span {∏ k : Fin 4, e11UnitCoveredExceptionalChartCoordinate K u φ i k} =
      Finset.univ.inf (fun k => e11UnitCoveredExceptionalCoordinateComponentIdeal K u φ i k) := by
  exact span_finset_prod_eq_inf_of_regular_quotients _ _
    (e11UnitCoveredExceptionalCoordinate_regular_mod_other K u φ i)

set_option maxRecDepth 10000 in
omit [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))] in
theorem e11UnitCoveredChartRayComponentIdeal_product (i : Fin 16) :
    (∏ r ∈ e11ExceptionalRayLabels, e11UnitCoveredChartRayComponentIdeal K u φ i r) =
      Ideal.span {∏ k : Fin 4, e11UnitCoveredExceptionalChartCoordinate K u φ i k} := by
  let ρ := affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i)
  calc
    _ = Ideal.map ρ (∏ r ∈ e11ExceptionalRayLabels,
        e11AffineChartRayComponentIdeal K (e11ExceptionalChartIndex i) r) :=
      (map_prod (Ideal.mapHom ρ)
        (e11AffineChartRayComponentIdeal K (e11ExceptionalChartIndex i))
        e11ExceptionalRayLabels).symm
    _ = Ideal.map ρ (unimodularAffineToricBoundaryIdeal K
        (e11AffineChartMatrix (e11ExceptionalChartIndex i))
        (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i))) := by
      rw [e11ExceptionalChartRayComponentIdeal_product]
    _ = _ := by
      change Ideal.map ρ (Ideal.span {unimodularAffineToricBoundaryElement K _ _}) = _
      rw [Ideal.map_span, Set.image_singleton, e11AffineChartBoundaryElement_eq_coordinateProduct,
        map_prod]
      rfl

omit [Etale (Spec.map (CommRingCat.ofHom φ))] in
/-- Extension of the literal descended central generator recovers the
four-coordinate product ideal, including the absent-ray unit factors. -/
theorem e11UnitDescendedChartCentralFiberGenerator_span_map (i : Fin 16) :
    Ideal.map (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}) =
        Ideal.span {∏ k : Fin 4, e11UnitCoveredExceptionalChartCoordinate K u φ i k} := by
  have hs : Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i} =
      ∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedChartRayComponentIdeal K u φ i r := by
    unfold e11UnitDescendedChartCentralFiberGenerator
    rw [ideal_span_singleton_finset_prod]
    exact Finset.prod_congr rfl (fun r _ => (e11UnitDescendedChartRayComponentIdeal_span K u φ i r).symm)
  rw [hs]
  change (Ideal.mapHom (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype)
      (∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedChartRayComponentIdeal K u φ i r) = _
  rw [map_prod]
  simp only [Ideal.mapHom_apply, e11UnitDescendedChartRayComponentIdeal_effective]
  exact e11UnitCoveredChartRayComponentIdeal_product K u φ i

variable [IsDomain K]

theorem e11UnitCoveredExceptionalCoordinateProduct_radical (i : Fin 16) :
    (Ideal.span {∏ k : Fin 4, e11UnitCoveredExceptionalChartCoordinate K u φ i k}).IsRadical := by
  apply span_finset_prod_radical_of_regular_quotients _ _
    (e11UnitCoveredExceptionalCoordinate_regular_mod_other K u φ i)
  intro k
  simpa [e11UnitCoveredExceptionalCoordinateStratumIdeal,
    e11UnitCoveredExceptionalCoordinateComponentIdeal] using
    e11UnitCoveredExceptionalCoordinateStratumIdeal_radical K u φ i {k}

/-- The full product ideal is radical downstairs by actual faithful
contraction. Radicality of each individual factor alone is not used to
infer radicality of their product. -/
theorem e11UnitDescendedChartCentralFiberGenerator_span_radical (i : Fin 16) :
    (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}).IsRadical := by
  have h := Ideal.IsRadical.comap (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (e11UnitCoveredExceptionalCoordinateProduct_radical K u φ i)
  rw [← e11UnitDescendedChartCentralFiberGenerator_span_map K u φ i,
    quadraticAffineSchemeFixedIdeal_comap_map u
      (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
      (e11UnitTwistedExceptionalChartDeckIso u K φ i)
      (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
      (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)] at h
  exact h

theorem e11UnitDescendedChartCentralFiberGenerator_quotient_reduced (i : Fin 16) :
    _root_.IsReduced ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (e11UnitDescendedChartCentralFiberGenerator_span_radical K u φ i)

end
end E11Paper1

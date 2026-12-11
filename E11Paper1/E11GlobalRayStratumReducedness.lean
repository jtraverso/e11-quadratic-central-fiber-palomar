module

public import E11Paper1.E11CoordinateStratumReducedness
public import E11Paper1.E11GlobalRayStratumSmoothness

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

theorem idealSheaf_subscheme_reduced_of_closed_kernel {Z X : Scheme}
    (i : Z ⟶ X) [IsClosedImmersion i] (I : X.IdealSheafData)
    (hi : i.ker = I) (h : AlgebraicGeometry.IsReduced Z) :
    AlgebraicGeometry.IsReduced I.subscheme := by
  subst I
  letI := h
  exact isReduced_of_isOpenImmersion (inv i.toImage)

theorem idealSheaf_subscheme_reduced_of_openCover {X : Scheme}
    (I : X.IdealSheafData) (𝒰 : X.OpenCover)
    (h : ∀ i, AlgebraicGeometry.IsReduced (I.comap (𝒰.f i)).subscheme) :
    AlgebraicGeometry.IsReduced I.subscheme := by
  letI : ∀ i, AlgebraicGeometry.IsReduced ((𝒰.pullback₂ I.subschemeι).X i) := fun i => by
    change AlgebraicGeometry.IsReduced (pullback (𝒰.f i) I.subschemeι)
    letI := h i
    exact isReduced_of_isOpenImmersion (I.comapIso (𝒰.f i)).inv
  exact AlgebraicGeometry.IsReduced.of_openCover I.subscheme (𝒰.pullback₂ I.subschemeι)

variable (K : Type) [CommRing K] [IsDomain K] {B : Type} [CommRing B]
  [Invertible (2 : B)] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartRayStratumIdeal_radical
    (i : Fin 16) (S : Finset RefinedRay) :
    (e11UnitDescendedChartRayStratumIdeal K u φ i S).IsRadical := by
  classical
  by_cases hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
  · rw [e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS]
    exact e11UnitDescendedExceptionalCoordinateStratumIdeal_radical K u φ i _
  · push_neg at hS
    obtain ⟨r, hrS, hr⟩ := hS
    rw [e11UnitDescendedChartRayStratumIdeal_absent K u φ i S r hrS hr]
    intro x hx
    trivial

theorem e11UnitDescendedChartRayStratum_reduced (i : Fin 16) (S : Finset RefinedRay) :
    AlgebraicGeometry.IsReduced
      (specIdealSheafOfIdeal (e11UnitDescendedChartRayStratumIdeal K u φ i S)).subscheme := by
  letI : _root_.IsReduced ((quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
        e11UnitDescendedChartRayStratumIdeal K u φ i S) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      (e11UnitDescendedChartRayStratumIdeal_radical K u φ i S)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (e11UnitDescendedChartRayStratumIdeal K u φ i S)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  apply idealSheaf_subscheme_reduced_of_closed_kernel
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (e11UnitDescendedChartRayStratumIdeal K u φ i S))))
  · exact specQuotientKer_eq_specIdealSheafOfIdeal _
  · infer_instance

/-- Every global ray-labelled scheme-theoretic intersection on the actual
descended model is reduced. Empty local intersections remain in the cover. -/
theorem e11UnitDescendedGlobalRayStratum_reduced (S : Finset RefinedRay) :
    AlgebraicGeometry.IsReduced
      (e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).subscheme := by
  apply idealSheaf_subscheme_reduced_of_openCover _
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover
  intro i
  change AlgebraicGeometry.IsReduced
    ((e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)).subscheme
  change Fin 16 at i
  rw [e11UnitDescendedGlobalRayStratumIdealSheaf_chart K u φ S i]
  exact e11UnitDescendedChartRayStratum_reduced K u φ i S

theorem e11UnitDescendedGlobalRayComponent_reduced (r : RefinedRay) :
    AlgebraicGeometry.IsReduced
      (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).subscheme := by
  classical
  have h := e11UnitDescendedGlobalRayStratum_reduced K u φ ({r} : Finset RefinedRay)
  change AlgebraicGeometry.IsReduced ((({r} : Finset RefinedRay).sup
    (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ)).subscheme) at h
  rw [Finset.sup_singleton] at h
  exact h

end
end E11Paper1

module

public import E11Paper1.E11CentralFiberProductRadical

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] [IsDomain K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedExceptionalCentralFiber_kernel_subscheme_reduced :
    AlgebraicGeometry.IsReduced (e11UnitDescendedExceptionalCentralFiberι K u φ).ker.subscheme := by
  apply idealSheaf_subscheme_reduced_of_openCover _
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover
  intro i
  change Fin 16 at i
  change AlgebraicGeometry.IsReduced
    (((e11UnitDescendedExceptionalCentralFiberι K u φ).ker).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)).subscheme
  rw [e11UnitDescendedExceptionalCentralFiber_kernel_chart_span K u φ i]
  letI := e11UnitDescendedChartCentralFiberGenerator_quotient_reduced K u φ i
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact idealSheaf_subscheme_reduced_of_closed_kernel
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})))) _
    (specQuotientKer_eq_specIdealSheafOfIdeal _) inferInstance

/-- T1-R: the literal scheme-theoretic zero fibre of the ORIGINAL parameter
is reduced on the actual sixteen-chart descended exceptional model. No
reduction operation, reduced-union premise or alternative fibre is used. -/
theorem e11UnitDescendedExceptionalCentralFiber_reduced :
    AlgebraicGeometry.IsReduced (e11UnitDescendedExceptionalCentralFiber K u φ) := by
  letI := e11UnitDescendedExceptionalCentralFiber_isClosedImmersion K u φ
  letI := e11UnitDescendedExceptionalCentralFiber_kernel_subscheme_reduced K u φ
  exact isReduced_of_isOpenImmersion (e11UnitDescendedExceptionalCentralFiberι K u φ).toImage

/-- The scheme associated to the full product of global ray component
ideals is reduced; this is the actual fibre's product decomposition. -/
theorem e11UnitDescendedExceptionalRayProduct_subscheme_reduced :
    AlgebraicGeometry.IsReduced
      (∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).subscheme := by
  rw [← e11UnitDescendedExceptionalCentralFiber_kernel_eq_rayProduct]
  exact e11UnitDescendedExceptionalCentralFiber_kernel_subscheme_reduced K u φ

end
end E11Paper1

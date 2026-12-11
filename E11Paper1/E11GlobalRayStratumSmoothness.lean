module

public import E11Paper1.E11GlobalRayStratumIdeals
public import E11Paper1.E11DescendedCoordinateStratumSmoothness
public import E11Paper1.E11DescendedExceptionalSmoothness
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe v

theorem specIdealSheafOfIdeal_top (A : Type) [CommRing A] :
    specIdealSheafOfIdeal (⊤ : Ideal A) = ⊤ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness is transported from a literal closed immersion to the closed
subscheme of its kernel. This does not assume that the immersion is smooth. -/
theorem idealSheaf_subscheme_smooth_of_closed_kernel {Z X Y : Scheme.{v}}
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Y) (I : X.IdealSheafData)
    (hi : i.ker = I) (h : Smooth (i ≫ p)) : Smooth (I.subschemeι ≫ p) := by
  subst I
  letI : HasRingHomProperty @Smooth.{v} RingHom.Smooth := inferInstance
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth.{v} i.toImage]
  simpa only [← Category.assoc, Scheme.Hom.toImage_imageι] using h

set_option backward.isDefEq.respectTransparency false in
/-- An ambient open cover induces the actual open cover of a closed
subscheme. Smoothness of its restrictions implies global smoothness. -/
theorem idealSheaf_subscheme_smooth_of_openCover {X Y : Scheme.{v}}
    (I : X.IdealSheafData) (p : X ⟶ Y) (𝒰 : X.OpenCover)
    (h : ∀ i, Smooth ((I.comap (𝒰.f i)).subschemeι ≫ 𝒰.f i ≫ p)) :
    Smooth (I.subschemeι ≫ p) := by
  refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{v})
    (𝒰.pullback₂ I.subschemeι) ?_
  intro i
  change Smooth (pullback.snd (𝒰.f i) I.subschemeι ≫ I.subschemeι ≫ p)
  rw [← pullback.condition_assoc]
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth.{v} (I.comapIso (𝒰.f i)).hom]
  simpa only [Scheme.IdealSheafData.comapIso_hom_fst_assoc] using h i

variable (K : Type) [CommRing K] [IsNoetherianRing K] [Invertible (2 : K)]
  {B : Type} [CommRing B] [Invertible (2 : B)] (u : Bˣ)
  (φ : E11EvenBaseAlgebra K →+* B) [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartRayStratum_smooth (i : Fin 16) (S : Finset RefinedRay) :
    Smooth ((specIdealSheafOfIdeal (e11UnitDescendedChartRayStratumIdeal K u φ i S)).subschemeι ≫
      e11UnitDescendedExceptionalChartBaseMap u K φ i ≫ e11UnitCoefficientGroundMap K φ) := by
  classical
  by_cases hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
  · rw [e11UnitDescendedChartRayStratumIdeal_present K u φ i S hS]
    apply idealSheaf_subscheme_smooth_of_closed_kernel
      (e11UnitDescendedExceptionalCoordinateStratumι K u φ i
        (e11ChartRayStratumCoordinateLabels i S))
    · exact specQuotientKer_eq_specIdealSheafOfIdeal _
    · exact e11UnitDescendedExceptionalCoordinateStratum_smooth K u φ i _
  · push_neg at hS
    obtain ⟨r, hrS, hr⟩ := hS
    rw [e11UnitDescendedChartRayStratumIdeal_absent K u φ i S r hrS hr,
      specIdealSheafOfIdeal_top]
    infer_instance

/-- Every global scheme-theoretic ray intersection on the existing
sixteen-chart descended model is smooth over its literal ground map.
An empty local intersection is handled as the empty scheme, not omitted. -/
theorem e11UnitDescendedGlobalRayStratum_smooth (S : Finset RefinedRay) :
    Smooth ((e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).subschemeι ≫
      e11UnitDescendedExceptionalStructureMap K u φ) := by
  apply idealSheaf_subscheme_smooth_of_openCover _ _
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover
  intro i
  change Fin 16 at i
  change Smooth (((e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)).subschemeι ≫
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i ≫
      e11UnitDescendedExceptionalStructureMap K u φ)
  erw [e11UnitDescendedGlobalRayStratumIdealSheaf_chart K u φ S i,
    e11UnitDescendedExceptionalStructureMap_chart K u φ i]
  exact e11UnitDescendedChartRayStratum_smooth K u φ i S

theorem e11UnitDescendedGlobalRayComponent_smooth (r : RefinedRay) :
    Smooth ((e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).subschemeι ≫
      e11UnitDescendedExceptionalStructureMap K u φ) := by
  classical
  have h := e11UnitDescendedGlobalRayStratum_smooth K u φ ({r} : Finset RefinedRay)
  change Smooth ((({r} : Finset RefinedRay).sup
    (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ)).subschemeι ≫
      e11UnitDescendedExceptionalStructureMap K u φ) at h
  rw [Finset.sup_singleton] at h
  exact h

end
end E11Paper1

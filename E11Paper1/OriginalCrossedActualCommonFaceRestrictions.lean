module

public import E11Paper1.OriginalCrossedActualIntersectionDescent

@[expose] public section

/-! The R156 restriction is the canonical coordinate localization map of
the actual exceptional chart, on all polynomials and boundary points. -/
namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedActualCommonFaceRestrictions
open OriginalCrossedFaceIntersections OriginalExceptionalFaceLattice OriginalExceptionalActualFace
  OriginalCrossedRawCommonFaceCharts

abbrev ChartRing (k f : Fin 4) := UnimodularAffineToricCoordinateRing ℂ
  (e11AffineChartMatrix (atlasIndex k f)) (e11AffineChartMatrix_det_isUnit (atlasIndex k f))

def polynomialIso (k f : Fin 4) := unimodularAffineToricCoordinateRingEquiv ℂ
  (e11AffineChartMatrix (atlasIndex k f)) (e11AffineChartMatrix_det_isUnit (atlasIndex k f))

theorem character_restriction (k f g : Fin 4) (d : Fin 4 →₀ ℕ) (c : ℂ) :
    exceptionalRingRestriction ℂ k f g (OriginalExceptionalActualFace.actualRingIso k f
      (algebraMap _ (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace)
        ((polynomialIso k f).symm (MvPolynomial.monomial d c)))) =
      OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g
        (algebraMap _ (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g))
          ((polynomialIso k f).symm (MvPolynomial.monomial d c))) := by
  change AddMonoidAlgebra.mapDomain (exceptionalRestriction k f g)
    (AddMonoidAlgebra.mapDomain (OriginalExceptionalActualFace.globalFaceEquiv k f).symm
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) boundaryFace
        (algebraMap _ _ ((polynomialIso k f).symm (MvPolynomial.monomial d c))))) =
    AddMonoidAlgebra.mapDomain (globalPairEquiv k f g).symm
      (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv ℂ (atlasIndex k f) (position k f g)
        (algebraMap _ _ ((polynomialIso k f).symm (MvPolynomial.monomial d c))))
  dsimp only [polynomialIso]
  rw [e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv_monomial,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single]
  congr 1

def actualRestriction (k f g : Fin 4) :
    E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace →+*
      E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g) :=
  (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).symm.toRingHom.comp
    ((exceptionalRingRestriction ℂ k f g).comp (OriginalExceptionalActualFace.actualRingIso k f).toRingHom)

/-- The ring map is canonical over the original chart, not merely conjugate
by two arbitrary identifications of abstract algebras. -/
theorem actualRestriction_base (k f g : Fin 4) : (actualRestriction k f g).comp
    (algebraMap (ChartRing k f) (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace)) =
    algebraMap (ChartRing k f) (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g)) := by
  have h : ((exceptionalRingRestriction ℂ k f g).comp
      ((OriginalExceptionalActualFace.actualRingIso k f).toRingHom.comp
        (algebraMap (ChartRing k f) (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) boundaryFace)))).comp
        (polynomialIso k f).symm.toRingHom =
      ((OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).toRingHom.comp
        (algebraMap (ChartRing k f) (E11AffineChartFaceLocalizationRing ℂ (atlasIndex k f) (position k f g)))).comp
        (polynomialIso k f).symm.toRingHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; exact character_restriction k f g 0 c
    · intro d; exact character_restriction k f g d 1
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := (polynomialIso k f).symm.surjective x
  apply (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).injective
  change (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g)
    ((OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).symm
      (exceptionalRingRestriction ℂ k f g (OriginalExceptionalActualFace.actualRingIso k f
        (algebraMap _ _ ((polynomialIso k f).symm p))))) = _
  rw [RingEquiv.apply_symm_apply]
  exact RingHom.congr_fun h p

@[reassoc] theorem actualRestriction_chart (k f g : Fin 4) : Spec.map (CommRingCat.ofHom (actualRestriction k f g)) ≫
    e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace =
      e11AffineChartFaceOpenι ℂ (atlasIndex k f) (position k f g) := by
  rw [e11AffineChartFaceOpenι, localizationAwaySpecι, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    actualRestriction_base]
  rfl

@[reassoc] theorem scheme_restriction (k f g : Fin 4) :
    (OriginalCrossedRawCommonFaceCharts.actualSchemeIso ℂ k f g).hom ≫
      Spec.map (CommRingCat.ofHom (actualRestriction k f g)) =
    Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) ≫
      (OriginalExceptionalActualFace.actualSchemeIso k f).hom := by
  change Spec.map (CommRingCat.ofHom (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).toRingHom) ≫ _ =
    _ ≫ Spec.map (CommRingCat.ofHom (OriginalExceptionalActualFace.actualRingIso k f).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro x
  change (OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g)
    ((OriginalCrossedRawCommonFaceCharts.actualRingIso ℂ k f g).symm _) = _
  exact RingEquiv.apply_symm_apply _ _

/-- Actual identification of the raw common-face restriction over the SAME
original chart, including all boundary points of that face. -/
@[reassoc] theorem commonFace_chart (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom (exceptionalRingRestriction ℂ k f g)) ≫
      (OriginalExceptionalActualFace.actualSchemeIso k f).hom ≫ e11AffineChartFaceOpenι ℂ (atlasIndex k f) boundaryFace =
    (OriginalCrossedRawCommonFaceCharts.actualSchemeIso ℂ k f g).hom ≫
      e11AffineChartFaceOpenι ℂ (atlasIndex k f) (position k f g) := by
  rw [← Category.assoc, ← scheme_restriction, Category.assoc, actualRestriction_chart]

end OriginalCrossedActualCommonFaceRestrictions
end
end E11Paper1

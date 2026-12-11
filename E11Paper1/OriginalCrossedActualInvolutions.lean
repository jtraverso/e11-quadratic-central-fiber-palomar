module

public import E11Paper1.OriginalCrossedParameterCompatibility
public import E11Paper1.QuadraticUnitCechNerve

@[expose] public section

/-! Actual deck actions on the fixed two sources over their common root cover.
Full CROSS-MODEL equivariance is reduced to its remaining original-chart
projection, rather than asserted from transported or replacement actions. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalCrossedActualInvolutions
open OriginalExceptionalCommonRoot OriginalSmoothFaceNormalization
open OriginalExceptionalSmoothCoveredComparison OriginalExceptionalActualCommonBase
abbrev commonDeck (k : Fin 4) := quadraticUnitDeckIso (leftUnit k)
abbrev SmoothCovered (k f : Fin 4) := pullback
  (Spec.map (CommRingCat.ofHom (OriginalSmoothActualFacePresentation.actualBase k f)))
  (Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom))

theorem polynomialHom_fixed (k : Fin 4) : (quadraticUnitDeckEquiv (leftUnit k)).toRingHom.comp
    (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom =
      (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom := by
  rw [← OriginalCommonFaceCoefficientSquares.right_base_square]
  apply RingHom.ext
  intro p
  change quadraticUnitDeckEquiv (leftUnit k) (algebraMap (Coefficients k) (D k) _) = _
  rw [AlgEquiv.commutes]
  rfl

@[reassoc] theorem deck_polynomial (k : Fin 4) : (commonDeck k).hom ≫
    Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom) =
      Spec.map (CommRingCat.ofHom (OriginalSmoothActualCoefficientBase.polynomialHom k).toRingHom) := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv (leftUnit k)).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, polynomialHom_fixed]

def smoothDeck (k f : Fin 4) : SmoothCovered k f ⟶ SmoothCovered k f :=
  pullback.map _ _ _ _ (𝟙 _) (commonDeck k).hom (𝟙 _)
    (by simp) (by simpa using (deck_polynomial k).symm)

@[reassoc] theorem smoothDeck_original (k f : Fin 4) : smoothDeck k f ≫ pullback.fst _ _ = pullback.fst _ _ := by
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
@[reassoc] theorem smoothDeck_coefficient (k f : Fin 4) : smoothDeck k f ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (commonDeck k).hom := by
  exact pullback.lift_snd _ _ _

theorem smoothDeck_sq (k f : Fin 4) : smoothDeck k f ≫ smoothDeck k f = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, smoothDeck_original, Category.id_comp]
  · simp only [Category.assoc, smoothDeck_coefficient, smoothDeck_coefficient_assoc,
      quadraticUnitDeckIso_sq, Category.comp_id, Category.id_comp]

def smoothDeckIso (k f : Fin 4) : SmoothCovered k f ≅ SmoothCovered k f where
  hom := smoothDeck k f
  inv := smoothDeck k f
  hom_inv_id := smoothDeck_sq k f
  inv_hom_id := smoothDeck_sq k f

@[reassoc] theorem smoothDeck_parameter (k f : Fin 4) : smoothDeck k f ≫
    OriginalCrossedParameterCompatibility.smoothParameter k f =
      OriginalCrossedParameterCompatibility.smoothParameter k f := by
  rw [OriginalCrossedParameterCompatibility.smoothParameter, ← Category.assoc, smoothDeck_original]

@[reassoc] theorem commonDeck_old_cover (k : Fin 4) : (commonDeck k).hom ≫
    OriginalExceptionalCommonRootOpen.coverMap k = OriginalExceptionalCommonRootOpen.coverMap k ≫
      (quadraticUnitDeckIso OriginalExceptionalFinal.unit).hom := by
  change Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv (leftUnit k)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRootOpen.coverHom k)) =
      Spec.map (CommRingCat.ofHom (OriginalExceptionalCommonRootOpen.coverHom k)) ≫
        Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv OriginalExceptionalFinal.unit).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    OriginalExceptionalCommonRootOpen.coverHom_deck]

@[reassoc] theorem exceptionalDeck_common_cover (k f : Fin 4) :
    (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ commonCoverProjection k f =
      commonCoverProjection k f ≫ (commonDeck k).hom := by
  apply (cancel_mono (OriginalExceptionalCommonRootOpen.coverMap k)).mp
  simp only [Category.assoc, commonCoverProjection_fac, commonDeck_old_cover,
    OriginalExceptionalActualDescent.normalizedDeck_cover]
  rw [← Category.assoc, commonCoverProjection_fac]

/-- The common-coefficient part of actual cross-model equivariance is proved
for BOTH actual actions, without assuming full cross-model equivariance. -/
theorem cross_coefficient_equivariance (k f : Fin 4) :
    (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (actualCoveredComparison k f).hom ≫ pullback.snd _ _ =
      (actualCoveredComparison k f).hom ≫ smoothDeck k f ≫ pullback.snd _ _ := by
  rw [actualCoveredComparison_coefficient, exceptionalDeck_common_cover, smoothDeck_coefficient,
    ← Category.assoc, actualCoveredComparison_coefficient]

/-- Exact remaining condition for full equivariance of the EXISTING map. -/
theorem cross_equivariance_iff_original (k f : Fin 4) :
    (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (actualCoveredComparison k f).hom =
        (actualCoveredComparison k f).hom ≫ smoothDeck k f ↔
      (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (actualCoveredComparison k f).hom ≫ pullback.fst _ _ =
        (actualCoveredComparison k f).hom ≫ pullback.fst _ _ := by
  constructor
  · intro h
    have hh := congrArg (fun t => t ≫ pullback.fst _ _) h
    simpa only [Category.assoc, smoothDeck_original] using hh
  · intro h
    apply pullback.hom_ext
    · simpa only [Category.assoc, smoothDeck_original] using h
    · simpa only [Category.assoc] using cross_coefficient_equivariance k f

end OriginalCrossedActualInvolutions
end
end E11Paper1

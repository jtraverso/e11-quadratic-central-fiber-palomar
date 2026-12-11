module

public import E11Paper1.OriginalCrossedGeneratorEquivariance
public import E11Paper1.QuadraticEquivariantSchemeFunctor
public import E11Paper1.OriginalExceptionalDescendedWholeFaceCover

@[expose] public section

/-! Effective descent of the actual equivariant cross comparisons. The
exceptional descended endpoint is the existing final-source face. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace QuadraticInvariantMorphism
variable {X Y : Scheme} (d : X ≅ X) (f : X ⟶ Y) (hf : d.hom ≫ f = f)

def hom : Γ(Y, ⊤) →+* quadraticFixedSubring (quadraticSchemeSectionAction d) :=
  f.appTop.hom.codRestrict _ (fun a => by
    change quadraticSchemeSectionAction d (f.appTop.hom a) = f.appTop.hom a
    have h := congrArg (fun g : X ⟶ Y => g.appTop) hf
    simp only [Scheme.Hom.comp_appTop] at h
    exact congrArg (fun g : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => g.hom a) h)

def lift [IsAffine Y] : Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction d))) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (hom d f hf)) ≫ Y.isoSpec.inv

@[reassoc] theorem factor [IsAffine X] [IsAffine Y] :
    quadraticAffineSchemeDescentMap d ≫ lift d f hf = f := by
  unfold quadraticAffineSchemeDescentMap lift
  simp only [Category.assoc]
  rw [← Category.assoc (Spec.map _) (Spec.map _) (Y.isoSpec.inv),
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (quadraticFixedSubring (quadraticSchemeSectionAction d)).subtype.comp (hom d f hf) = f.appTop.hom := rfl
  rw [h]
  change X.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv = f
  rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
end QuadraticInvariantMorphism

namespace OriginalCrossedEffectiveDescent
open OriginalExceptionalActualDescent OriginalExceptionalActualCommonBase
  OriginalExceptionalSmoothCoveredComparison OriginalCrossedActualInvolutions
  OriginalCrossedGeneratorEquivariance
abbrev SmoothFixed (k f : Fin 4) :=
  Spec (CommRingCat.of (quadraticFixedSubring (quadraticSchemeSectionAction (smoothDeckIso k f))))

/-- Genuine inverse maps descend; no isomorphism hypothesis is added below. -/
def fixedComparison (k f : Fin 4) : DescendedFace k f ≅ SmoothFixed k f :=
  quadraticEquivariantSchemeDescendedIso (normalizedDeck k f) (smoothDeckIso k f)
    (actualCoveredComparison k f) (actual_equivariance k f)

@[reassoc] theorem factor (k f : Fin 4) : quadraticAffineSchemeDescentMap (normalizedDeck k f) ≫
    (fixedComparison k f).hom = (actualCoveredComparison k f).hom ≫ quadraticAffineSchemeDescentMap (smoothDeckIso k f) :=
  quadraticEquivariantSchemeDescendedMap_factor _ _ _ _

instance commonTwoInvertible (k : Fin 4) : Invertible (2 : OriginalExceptionalCommonRoot.Coefficients k) :=
  (show IsUnit (2 : OriginalExceptionalCommonRoot.Coefficients k) from by
    have h : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (algebraMap ℂ (OriginalExceptionalCommonRoot.Coefficients k))).invertible

instance smoothCoveredAffine (k f : Fin 4) : IsAffine (SmoothCovered k f) := by
  unfold SmoothCovered
  infer_instance

/-- The comparison upstairs is the actual base change of the descended map. -/
theorem actual_isPullback (k f : Fin 4) : IsPullback (actualCoveredComparison k f).hom
    (quadraticAffineSchemeDescentMap (normalizedDeck k f))
    (quadraticAffineSchemeDescentMap (smoothDeckIso k f)) (fixedComparison k f).hom :=
  quadraticEquivariantSchemeDescendedMap_isPullback (OriginalExceptionalCommonRoot.leftUnit k)
    (normalizedDeck k f) (smoothDeckIso k f) (actualCoveredComparison k f).hom (actual_equivariance k f)
    (commonCoverProjection k f) (pullback.snd _ _)
    (actualCoveredComparison_coefficient k f) (exceptionalDeck_common_cover k f) (smoothDeck_coefficient k f)
    (normalizedDeck_sq k f) (smoothDeck_sq k f)

def smoothFixedParameter (k f : Fin 4) : SmoothFixed k f ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  QuadraticInvariantMorphism.lift (smoothDeckIso k f) (OriginalCrossedParameterCompatibility.smoothParameter k f)
    (smoothDeck_parameter k f)

@[reassoc] theorem smoothFixedParameter_factor (k f : Fin 4) :
    quadraticAffineSchemeDescentMap (smoothDeckIso k f) ≫ smoothFixedParameter k f =
      OriginalCrossedParameterCompatibility.smoothParameter k f := QuadraticInvariantMorphism.factor _ _ _

/-- ORIGINAL s is preserved after descent to the actual exceptional face. -/
@[reassoc] theorem fixedComparison_parameter (k f : Fin 4) : (fixedComparison k f).hom ≫ smoothFixedParameter k f =
    OriginalExceptionalActualParameter.descendedParameter k f := by
  letI : Surjective (quadraticAffineSchemeDescentMap (normalizedDeck k f)) :=
    OriginalExceptionalDescendedWholeFaceCover.faceDescent_surjective k f
  letI : Flat (quadraticAffineSchemeDescentMap (normalizedDeck k f)) :=
    MorphismProperty.of_isPullback (OriginalExceptionalActualParameter.effective_descent k f).flip
      (quadraticUnitCoverMap_fpqc OriginalExceptionalFinal.unit).1.2
  letI := Flat.epi_of_flat_of_surjective (quadraticAffineSchemeDescentMap (normalizedDeck k f))
  apply (cancel_epi (quadraticAffineSchemeDescentMap (normalizedDeck k f))).mp
  rw [← Category.assoc, factor, Category.assoc, smoothFixedParameter_factor,
    OriginalCrossedParameterCompatibility.actual_parameter, OriginalExceptionalActualParameter.original_s_factor]

end OriginalCrossedEffectiveDescent
end
end E11Paper1

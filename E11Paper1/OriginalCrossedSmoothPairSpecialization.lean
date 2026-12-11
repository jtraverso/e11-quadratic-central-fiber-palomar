module

public import E11Paper1.OriginalCrossedSmoothAmbientBranches

@[expose] public section

/-! The literal pin quotient of the whole sparse common face represents
its EXISTING coefficient-covered pair, with the original restriction map. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000
namespace OriginalCrossedSmoothPairSpecialization
open OriginalExceptionalFaceLattice OriginalCrossedFaceIntersections OriginalSmoothFaceNormalization
  OriginalCrossedCoveredIntersectionComparison OriginalCommonFaceCoefficientSquares
abbrev generators (f g : Fin 4) (j : Fin 4) := sparseRestriction f g (faceCharacter f j.castSucc)
abbrev Ring (k f g : Fin 4) := OriginalCrossedIntersectionUnitNormalization.Ambient k f g ⧸
  OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g
abbrev PairSpec (k f g : Fin 4) := Spec (CommRingCat.of (Ring k f g))
def sourceBase (f g : Fin 4) : MvPolynomial (Fin 4) ℂ →+* AddMonoidAlgebra ℂ (SparsePair f g) := MonoidPolynomialCoefficientBaseChange.sourceBase (generators f g)
def fromRaw (k f g : Fin 4) := MonoidPolynomialCoefficientBaseChange.fromSource
  (generators f g) (OriginalSmoothActualCoefficientBase.polynomialHom k)
def coefficient (k f g : Fin 4) := MonoidPolynomialCoefficientBaseChange.scalar
  (generators f g) (OriginalSmoothActualCoefficientBase.polynomialHom k)

theorem base_square (k f g : Fin 4) : (pairSmoothCoefficient k f g).comp (polynomialToCommon k) =
    sourceBase f g := by
  rw [pairSmoothCoefficient, RingHom.comp_assoc, right_square]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, sourceBase, OriginalSmoothNormalizedCoefficientPullback.rawCoefficient,
      MonoidPolynomialCoefficientBaseChange.sourceBase, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
    change AddMonoidAlgebra.mapDomain (sparseRestriction f g) (AddMonoidAlgebra.single 0 a) = AddMonoidAlgebra.single 0 a
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  · intro j
    simp only [RingHom.comp_apply, sourceBase, OriginalSmoothNormalizedCoefficientPullback.rawCoefficient,
      MonoidPolynomialCoefficientBaseChange.sourceBase, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    exact AddMonoidAlgebra.mapDomain_single

theorem pair_isPullback (k f g : Fin 4) : IsPullback (Spec.map (CommRingCat.ofHom (fromRaw k f g)))
    (Spec.map (CommRingCat.ofHom (coefficient k f g)))
    (Spec.map (CommRingCat.ofHom (pairSmoothCoefficient k f g)))
    (Spec.map (CommRingCat.ofHom (scalar k))) := by
  apply pullback_factors (MonoidPolynomialCoefficientBaseChange.isPullback (generators f g)
    (OriginalSmoothActualCoefficientBase.polynomialHom k))
    (Spec.map (CommRingCat.ofHom (polynomialToCommon k)))
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, base_square]
    rfl
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, right_base_square]

def pairIso (k f g : Fin 4) : PairSpec k f g ≅ SmoothCoveredPair k f g := (pair_isPullback k f g).isoPullback

theorem pairIso_raw (k f g : Fin 4) : (pairIso k f g).hom ≫ pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom (fromRaw k f g)) := (pair_isPullback k f g).isoPullback_hom_fst
theorem pairIso_coefficient (k f g : Fin 4) : (pairIso k f g).hom ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (coefficient k f g)) := (pair_isPullback k f g).isoPullback_hom_snd

theorem restriction_raw_ring (k f g : Fin 4) :
    (OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g).comp
      (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f) =
    (fromRaw k f g).comp (sparseRingRestriction ℂ f g) := by
  have h (m : sparseDual f) (a : ℂ) :
      OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g
        (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f (AddMonoidAlgebra.single m a)) =
      fromRaw k f g (sparseRingRestriction ℂ f g (AddMonoidAlgebra.single m a)) := by
    change Ideal.Quotient.mk _ (sparseRingRestriction (D k) f g
        ((AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k))) (AddMonoidAlgebra.single m a))) =
      Ideal.Quotient.mk _ ((AddMonoidAlgebra.mapRingHom _ (algebraMap ℂ (D k)))
        (sparseRingRestriction ℂ f g (AddMonoidAlgebra.single m a)))
    simp only [AddMonoidAlgebra.mapRingHom_single, sparseRingRestriction,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

  apply AddMonoidAlgebra.ringHom_ext
  · intro a; exact h 0 a
  · intro m; exact h m 1

theorem restriction_coefficient_ring (k f g : Fin 4) :
    (OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g).comp
      (OriginalSmoothNormalizedCoefficientPullback.coefficient k f) = coefficient k f g := by
  apply RingHom.ext
  intro a
  change Ideal.Quotient.mk _ (AddMonoidAlgebra.mapDomain (sparseRestriction f g) (AddMonoidAlgebra.single 0 a)) =
    Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 a)
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

theorem restriction_raw (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom (OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g)) ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.fromRaw k f)) =
    Spec.map (CommRingCat.ofHom (fromRaw k f g)) ≫ Spec.map (CommRingCat.ofHom (sparseRingRestriction ℂ f g)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, restriction_raw_ring] <;> rfl

theorem restriction_coefficient (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom (OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g)) ≫
      Spec.map (CommRingCat.ofHom (OriginalSmoothNormalizedCoefficientPullback.coefficient k f)) =
    Spec.map (CommRingCat.ofHom (coefficient k f g)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, restriction_coefficient_ring] <;> rfl

theorem pairIso_face (k f g : Fin 4) : (pairIso k f g).hom ≫ toSmoothFace k f g =
    Spec.map (CommRingCat.ofHom (OriginalCrossedIntersectionUnitNormalization.normalizedRestriction k f g)) := by
  apply (OriginalCommonFaceCoefficientSquares.smooth_isPullback k f).hom_ext
  · rw [Category.assoc, toSmoothFace_raw, ← Category.assoc, pairIso_raw, restriction_raw] <;> rfl
  · rw [Category.assoc, toSmoothFace_coefficient, pairIso_coefficient, restriction_coefficient]

/-- Both actual ambient maps still agree after the exact coefficient pins. -/
theorem specialized_ambient_agreement (k f g : Fin 4) :
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g)).comp
      (OriginalCrossedSmoothAmbientBranches.branch k f g))) ≫ UniversalSectorFan.chart (OriginalSmoothCommonFourCover.selected f) =
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g)).comp
      (OriginalCrossedSmoothAmbientBranches.otherBranch k f g))) ≫ UniversalSectorFan.chart (OriginalSmoothCommonFourCover.selected g) := by
  have h := congrArg (fun m => Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (OriginalCrossedIntersectionUnitNormalization.normalizedIdeal k f g))) ≫ m)
    (OriginalCrossedSmoothAmbientBranches.ambient_agreement k f g)
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using h
end OriginalCrossedSmoothPairSpecialization
end
end E11Paper1

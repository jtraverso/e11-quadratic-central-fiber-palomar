module

public import E11Paper1.OriginalExceptionalRawDeckCoordinates

@[expose] public section

/-! The section action is EXTRACTED from the actual exceptional involution
through the fixed intrinsic comparison. Its coefficient and monomial values
are conclusions, independent of the remaining smooth equivariance proof. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
namespace OriginalCrossedSectionAction
open OriginalExceptionalFaceLattice OriginalExceptionalSmoothCoveredComparison
  OriginalCrossedParameterCompatibility OriginalCrossedActualInvolutions
  OriginalSmoothFaceNormalization
abbrev A (k f : Fin 4) := OriginalCrossedParameterCoordinates.N k f

def actionMap (k f : Fin 4) := (intrinsicComparison k f).inv ≫
  (OriginalExceptionalActualDescent.normalizedDeck k f).hom ≫ (intrinsicComparison k f).hom

def actionHom (k f : Fin 4) : A k f →+* A k f := (Spec.preimage (actionMap k f)).hom

theorem actionHom_spec (k f : Fin 4) : Spec.map (CommRingCat.ofHom (actionHom k f)) = actionMap k f := by
  rw [actionHom, CommRingCat.ofHom_hom, Spec.map_preimage]

theorem action_coefficient (k f : Fin 4) : (actionHom k f).comp (coefficient k f) =
    (coefficient k f).comp (quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k)).toRingHom := by
  have h : Spec.map (CommRingCat.ofHom (actionHom k f)) ≫ Spec.map (CommRingCat.ofHom (coefficient k f)) =
      Spec.map (CommRingCat.ofHom (coefficient k f)) ≫ (commonDeck k).hom := by
    rw [actionHom_spec, actionMap]
    simp only [Category.assoc, intrinsicComparison_coefficient, exceptionalDeck_common_cover,
      intrinsicComparison_inverse_coefficient_assoc]
  change Spec.map (CommRingCat.ofHom (actionHom k f)) ≫ Spec.map (CommRingCat.ofHom (coefficient k f)) =
    Spec.map (CommRingCat.ofHom (coefficient k f)) ≫
      Spec.map (CommRingCat.ofHom (quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k)).toRingHom) at h
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem action_coefficient_apply (k f : Fin 4) (a : D k) :
    actionHom k f (coefficient k f a) = coefficient k f (quadraticUnitDeckEquiv (OriginalExceptionalCommonRoot.leftUnit k) a) :=
  RingHom.congr_fun (action_coefficient k f) a

theorem action_raw (k f : Fin 4) : (actionHom k f).comp (rawHom k f) = (rawHom k f).comp
    (gradedMonoidTwist (OriginalExceptionalRawDeckCoordinates.degree k f) (-1 : ℂˣ)).toRingHom := by
  have h : Spec.map (CommRingCat.ofHom (actionHom k f)) ≫ Spec.map (CommRingCat.ofHom (rawHom k f)) =
      Spec.map (CommRingCat.ofHom (rawHom k f)) ≫ (OriginalExceptionalRawDeckCoordinates.rawDeck k f).hom := by
    rw [actionHom_spec, rawHom_spec, actionMap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, OriginalExceptionalRawDeckCoordinates.normalizedDeck_raw]
  change Spec.map (CommRingCat.ofHom (actionHom k f)) ≫ Spec.map (CommRingCat.ofHom (rawHom k f)) =
    Spec.map (CommRingCat.ofHom (rawHom k f)) ≫ Spec.map (CommRingCat.ofHom
      (gradedMonoidTwist (OriginalExceptionalRawDeckCoordinates.degree k f) (-1 : ℂˣ)).toRingHom) at h
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem action_fromRaw (k f : Fin 4) : (actionHom k f).comp (fromRaw k f) = (fromRaw k f).comp
    (gradedMonoidTwist (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ)).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (faceRingIso k f).surjective x
  have h := RingHom.congr_fun (action_raw k f) y
  have hc := RingHom.congr_fun (OriginalExceptionalRawDeckCoordinates.faceRingIso_character k f) y
  change actionHom k f (fromRaw k f (faceRingIso k f y)) =
    fromRaw k f (gradedMonoidTwist (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ) (faceRingIso k f y))
  change gradedMonoidTwist (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ) (faceRingIso k f y) =
    faceRingIso k f (gradedMonoidTwist (OriginalExceptionalRawDeckCoordinates.degree k f) (-1 : ℂˣ) y) at hc
  rw [hc]
  exact h

theorem scalar_sign (k : Fin 4) (n : ℤ) :
    algebraMap ℂ (D k) (((-1 : ℂˣ)^n : ℂˣ) : ℂ) = (((-1 : (D k)ˣ)^n : (D k)ˣ) : D k) := by
  have h := congrArg (fun u : (D k)ˣ => (u : D k))
    ((Units.map (algebraMap ℂ (D k)).toMonoidHom).map_zpow (-1 : ℂˣ) n)
  have hn : (-1 : ℂˣ).map (algebraMap ℂ (D k)).toMonoidHom = (-1 : (D k)ˣ) := by
    apply Units.ext
    simp
  change algebraMap ℂ (D k) (((-1 : ℂˣ)^n : ℂˣ) : ℂ) =
    ((((-1 : ℂˣ).map (algebraMap ℂ (D k)).toMonoidHom)^n : (D k)ˣ) : D k) at h
  rw [hn] at h
  exact h

theorem fromRaw_single_scalar (k f : Fin 4) (m : sparseDual f) (c : ℂ) :
    fromRaw k f (AddMonoidAlgebra.single m c) =
      coefficient k f (algebraMap ℂ (D k) c) * fromRaw k f (AddMonoidAlgebra.single m 1) := by
  have hc : fromRaw k f (AddMonoidAlgebra.single m c) =
      Ideal.Quotient.mk (OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) (AddMonoidAlgebra.single m (algebraMap ℂ (D k) c)) := by
    exact MonoidPolynomialCoefficientBaseChange.fromSource_single _ _ m c
  rw [hc, OriginalCrossedParameterCoordinates.fromRaw_single]
  change Ideal.Quotient.mk (OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) (AddMonoidAlgebra.single m (algebraMap ℂ (D k) c)) =
    Ideal.Quotient.mk (OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) (AddMonoidAlgebra.single 0 (algebraMap ℂ (D k) c)) *
      Ideal.Quotient.mk (OriginalSmoothIntrinsicUnitQuotient.normalizedIdeal k f) (AddMonoidAlgebra.single m 1)
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem action_monomial (k f : Fin 4) (m : sparseDual f) :
    actionHom k f (fromRaw k f (AddMonoidAlgebra.single m 1)) =
      coefficient k f (((-1 : (D k)ˣ) ^ m.val 3 : (D k)ˣ) : D k) *
        fromRaw k f (AddMonoidAlgebra.single m 1) := by
  have h := RingHom.congr_fun (action_fromRaw k f) (AddMonoidAlgebra.single m 1)
  change actionHom k f (fromRaw k f (AddMonoidAlgebra.single m 1)) =
    fromRaw k f (gradedMonoidTwist (OriginalSmoothFaceNormalization.degree f 3) (-1 : ℂˣ) (AddMonoidAlgebra.single m 1)) at h
  rw [gradedMonoidTwist_single, one_mul] at h
  change actionHom k f (fromRaw k f (AddMonoidAlgebra.single m 1)) =
    fromRaw k f (AddMonoidAlgebra.single m (((-1 : ℂˣ)^m.val 3 : ℂˣ) : ℂ)) at h
  have hs := fromRaw_single_scalar k f m (((-1 : ℂˣ)^m.val 3 : ℂˣ) : ℂ)
  rw [scalar_sign] at hs
  exact h.trans hs

end OriginalCrossedSectionAction
end
end E11Paper1

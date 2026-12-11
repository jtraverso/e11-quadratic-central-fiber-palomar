module

public import E11Paper1.Chart4.BZeroRDenseOpenNormalization

@[expose] public section

/-! Exact sections of the actual R relative normalization inside its dense
w-open. Integral elements must also extend to the WHOLE resolved preimage.
This does not assume that all integral elements extend, or identify an
absolute normalization or a function field. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory AlgebraicGeometry

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

theorem bZeroResolvedWOpen_schemeDominant :
    IsSchemeTheoreticallyDominant bZeroResolvedWOpenι := by
  letI := bZeroResolvedWOpen_dominant
  haveI := bZeroThirdSlopeResolved_reduced
  exact IsSchemeTheoreticallyDominant.of_isDominant _

theorem bZeroResolvedWOpen_app_injective (V : BZeroThirdSlopeResolved.Opens) :
    Function.Injective (bZeroResolvedWOpenι.app V) := by
  letI := bZeroResolvedWOpen_schemeDominant
  exact Scheme.Hom.app_injective _ _

namespace BZeroRSectionNormalization

variable (U : (Spec (CommRingCat.of BZeroThirdSlopeQuadRing)).Opens)

abbrev Base := Γ(Spec (CommRingCat.of BZeroThirdSlopeQuadRing), U)
abbrev Resolved := Γ(BZeroThirdSlopeResolved, bZeroResToQuadChart ⁻¹ᵁ U)
abbrev Dense := Γ(Spec (CommRingCat.of BZeroResolvedWOpenRing),
  bZeroResolvedWOpenι ⁻¹ᵁ (bZeroResToQuadChart ⁻¹ᵁ U))
abbrev Normalized := Γ(BZeroRRelativeNormalization,
  bZeroResToQuadChart.fromNormalization ⁻¹ᵁ U)

instance resolvedAlgebra : Algebra (Base U) (Resolved U) :=
  (bZeroResToQuadChart.app U).hom.toAlgebra

instance denseAlgebra : Algebra (Base U) (Dense U) :=
  ((bZeroResolvedWOpenι.app (bZeroResToQuadChart ⁻¹ᵁ U)).hom.comp
    (bZeroResToQuadChart.app U).hom).toAlgebra

/-- Restriction to the actual dense w-open, over the ORIGINAL quadratic chart. -/
def restriction : Resolved U →ₐ[Base U] Dense U where
  toRingHom := (bZeroResolvedWOpenι.app (bZeroResToQuadChart ⁻¹ᵁ U)).hom
  commutes' _ := rfl

theorem restriction_injective : Function.Injective (restriction U) :=
  bZeroResolvedWOpen_app_injective _

/-- The actual normalization section is embedded using the actual relative
integral-closure comparison, not by defining a replacement scheme. -/
def embedding (hU : IsAffineOpen U) : Normalized U →+* Dense U :=
  (restriction U).toRingHom.comp
    ((integralClosure (Base U) (Resolved U)).val.toRingHom.comp
      (bZeroResToQuadChart.normalizationObjIso hU).hom.hom)

theorem embedding_injective (hU : IsAffineOpen U) :
    Function.Injective (embedding U hU) := by
  exact (restriction_injective U).comp
    (Subtype.val_injective.comp (ConcreteCategory.bijective_of_isIso
      (bZeroResToQuadChart.normalizationObjIso hU).hom).injective)

/-- The embedding uses the original base-ring map, including its literal
parameter, rather than merely giving an abstract ring embedding. -/
theorem embedding_fromBase (hU : IsAffineOpen U) (a : Base U) :
    embedding U hU ((bZeroResToQuadChart.fromNormalization.app U) a) =
      restriction U ((bZeroResToQuadChart.app U) a) := by
  have h : (bZeroResToQuadChart.normalizationObjIso hU).hom
      ((bZeroResToQuadChart.fromNormalization.app U) a) =
      algebraMap (Base U) (integralClosure (Base U) (Resolved U)) a := by
    rw [bZeroResToQuadChart.fromNormalization_app hU]
    simp
  change restriction U
      ((bZeroResToQuadChart.normalizationObjIso hU).hom
        ((bZeroResToQuadChart.fromNormalization.app U) a)).val = _
  rw [h]
  rfl

/-- Membership requires BOTH integrality and extension to the entire
resolved inverse image; no extension hypothesis is silently discharged. -/
theorem integralClosure_image :
    (integralClosure (Base U) (Resolved U)).map (restriction U) =
      integralClosure (Base U) (Dense U) ⊓ (restriction U).range := by
  ext z
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.map (restriction U), ⟨x, rfl⟩⟩
  · rintro ⟨hz, x, rfl⟩
    exact ⟨x, (isIntegral_algHom_iff (restriction U)
      (restriction_injective U)).mp hz, rfl⟩

theorem mem_embedding_range_iff (hU : IsAffineOpen U) (z : Dense U) :
    z ∈ Set.range (embedding U hU) ↔
      IsIntegral (Base U) z ∧ ∃ x : Resolved U, restriction U x = z := by
  constructor
  · rintro ⟨n, rfl⟩
    let x := (bZeroResToQuadChart.normalizationObjIso hU).hom n
    exact ⟨x.property.map (restriction U), ⟨x.val, rfl⟩⟩
  · rintro ⟨hz, x, rfl⟩
    have hx : IsIntegral (Base U) x :=
      (isIntegral_algHom_iff (restriction U) (restriction_injective U)).mp hz
    obtain ⟨n, hn⟩ := (ConcreteCategory.bijective_of_isIso
      (bZeroResToQuadChart.normalizationObjIso hU).hom).surjective
      (⟨x, hx⟩ : integralClosure (Base U) (Resolved U))
    refine ⟨n, ?_⟩
    change restriction U ((bZeroResToQuadChart.normalizationObjIso hU).hom n).val = _
    rw [hn]

/-- Uniqueness is unconditional for this actual scheme. Existence is exactly
the integral-and-extendable criterion above. -/
theorem existsUnique_embedding_iff (hU : IsAffineOpen U) (z : Dense U) :
    (∃! n : Normalized U, embedding U hU n = z) ↔
      IsIntegral (Base U) z ∧ ∃ x : Resolved U, restriction U x = z := by
  constructor
  · rintro ⟨n, hn, _⟩
    exact (mem_embedding_range_iff U hU z).mp ⟨n, hn⟩
  · intro hz
    obtain ⟨n, hn⟩ := (mem_embedding_range_iff U hU z).mpr hz
    exact ⟨n, hn, fun n' hn' => embedding_injective U hU (hn'.trans hn.symm)⟩

/-- Exact remaining extension obligation for replacing the intersection
by the full integral closure in this concrete dense-open section ring. -/
theorem image_eq_integralClosure_iff :
    (integralClosure (Base U) (Resolved U)).map (restriction U) =
      integralClosure (Base U) (Dense U) ↔
      ∀ z : Dense U, IsIntegral (Base U) z →
        ∃ x : Resolved U, restriction U x = z := by
  rw [integralClosure_image, inf_eq_left]
  rfl

end BZeroRSectionNormalization
end
end E11Paper1.Chart4

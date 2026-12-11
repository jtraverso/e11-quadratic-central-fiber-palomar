module

public import E11Paper1.Chart4.BZeroSPQRGlobalFiberProduct
public import E11Paper1.Chart4.OriginalPencilBZeroChart1QuadraticObstruction
public import Mathlib.AlgebraicGeometry.Normalization

@[expose] public section

/-! The genuine RELATIVE integral normalization of the actual map from
the existing resolved SPQR family to the actual quadratic base-change family.
Its qcqs hypotheses are proved from the actual finite atlas, not assumed.
This does NOT identify it with the absolute normalization in a function field
or identify the resolution with a certified toroidal refinement. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

instance bZeroResolvedSPQRFamily_noetherian : IsNoetherian BZeroResolvedSPQRFamily where
  toIsLocallyNoetherian := bZeroResolvedSPQRFamily_locallyNoetherian
  toCompactSpace := by
    haveI : Finite bZeroSPQRAffineOpenCover.I₀ := inferInstanceAs (Finite BZeroSPQRChart)
    exact Scheme.OpenCover.compactSpace bZeroSPQRAffineOpenCover

instance bZeroResolvedSPQRToQuadFamily_quasiCompact :
    QuasiCompact bZeroResolvedSPQRToQuadFamily := inferInstance

instance bZeroResolvedSPQRToQuadFamily_quasiSeparated :
    QuasiSeparated bZeroResolvedSPQRToQuadFamily := inferInstance

theorem bZeroResolvedSPQRFamily_isReduced : AlgebraicGeometry.IsReduced BZeroResolvedSPQRFamily := by
  haveI : ∀ c, _root_.IsReduced (BZeroSPQRChartRing c) := fun c => by
    haveI := bZeroSPQRChart_algebraSmooth c
    exact isReduced_of_smooth _
  exact isReduced_of_jointlyCovering _ bZeroSPQRChartι bZeroSPQRChart_cover

abbrev BZeroSPQRRelativeNormalization : Scheme := bZeroResolvedSPQRToQuadFamily.normalization

abbrev bZeroSPQRToRelativeNormalization :
    BZeroResolvedSPQRFamily ⟶ BZeroSPQRRelativeNormalization :=
  bZeroResolvedSPQRToQuadFamily.toNormalization

abbrev bZeroSPQRRelativeNormalizationToQuad :
    BZeroSPQRRelativeNormalization ⟶ BZeroChart1QuadraticFamily :=
  bZeroResolvedSPQRToQuadFamily.fromNormalization

theorem bZeroSPQRRelativeNormalization_integral :
    IsIntegralHom bZeroSPQRRelativeNormalizationToQuad := inferInstance

theorem bZeroSPQRToRelativeNormalization_dominant :
    IsDominant bZeroSPQRToRelativeNormalization := inferInstance

theorem bZeroSPQRRelativeNormalization_factorization :
    bZeroSPQRToRelativeNormalization ≫ bZeroSPQRRelativeNormalizationToQuad =
      bZeroResolvedSPQRToQuadFamily :=
  Scheme.Hom.toNormalization_fromNormalization _

theorem bZeroSPQRRelativeNormalization_reduced :
    AlgebraicGeometry.IsReduced BZeroSPQRRelativeNormalization := by
  haveI := bZeroResolvedSPQRFamily_isReduced
  infer_instance

def bZeroSPQRRelativeNormalizationParameter :
    BZeroSPQRRelativeNormalization ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroSPQRRelativeNormalizationToQuad ≫ bZeroChart1QuadParameter

def bZeroSPQRRelativeNormalizationToGlobal :
    BZeroSPQRRelativeNormalization ⟶ OriginalPencilGlobalFamily :=
  bZeroSPQRRelativeNormalizationToQuad ≫ bZeroChart1QuadToGlobal

theorem bZeroSPQRRelativeNormalization_literal_square :
    bZeroSPQRRelativeNormalizationToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSPQRRelativeNormalizationParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSPQRRelativeNormalizationToGlobal, Category.assoc,
    bZeroChart1Quad_literal_square, bZeroSPQRRelativeNormalizationParameter, Category.assoc]

@[reassoc]
theorem bZeroSPQRToRelativeNormalization_parameter :
    bZeroSPQRToRelativeNormalization ≫ bZeroSPQRRelativeNormalizationParameter =
      bZeroResolvedSPQRParameter := by
  rw [bZeroSPQRRelativeNormalizationParameter, ← Category.assoc,
    bZeroSPQRRelativeNormalization_factorization]
  rfl

@[reassoc]
theorem bZeroSPQRToRelativeNormalization_global :
    bZeroSPQRToRelativeNormalization ≫ bZeroSPQRRelativeNormalizationToGlobal =
      bZeroResolvedSPQRToGlobal := by
  rw [bZeroSPQRRelativeNormalizationToGlobal, ← Category.assoc,
    bZeroSPQRRelativeNormalization_factorization]
  rfl

abbrev BZeroSPQRRelativeNormalizationZeroFiber : Scheme :=
  pullback bZeroSPQRRelativeNormalizationParameter (polynomialZeroLocusι ℂ)

abbrev bZeroSPQRRelativeNormalizationZeroFiberι :
    BZeroSPQRRelativeNormalizationZeroFiber ⟶ BZeroSPQRRelativeNormalization :=
  pullback.fst bZeroSPQRRelativeNormalizationParameter (polynomialZeroLocusι ℂ)

/-- The ACTUAL fibre ideal pulls back to the SAME ten component ideals. -/
theorem bZeroSPQRRelativeNormalization_fiberKernel_pullback :
    bZeroSPQRRelativeNormalizationZeroFiberι.ker.comap bZeroSPQRToRelativeNormalization =
      ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r := by
  rw [bZeroSPQRRelativeNormalizationZeroFiberι,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.comap_comp, bZeroSPQRToRelativeNormalization_parameter,
    ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact bZeroSPQRLiteralFiberKer_eq_product

/-- Canonical relative normalization satisfies the actual universal property.
The quantified integral factorization is a test object, not a missing E11 hypothesis. -/
theorem bZeroSPQRRelativeNormalization_universal {T : Scheme}
    (a : BZeroResolvedSPQRFamily ⟶ T) (b : T ⟶ BZeroChart1QuadraticFamily)
    [IsIntegralHom b] (h : bZeroResolvedSPQRToQuadFamily = a ≫ b) :
    ∃! k : BZeroSPQRRelativeNormalization ⟶ T,
      bZeroSPQRToRelativeNormalization ≫ k = a ∧
      k ≫ b = bZeroSPQRRelativeNormalizationToQuad := by
  let k := bZeroResolvedSPQRToQuadFamily.normalizationDesc a b h
  have hk₁ : bZeroSPQRToRelativeNormalization ≫ k = a :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ h
  have hk₂ : k ≫ b = bZeroSPQRRelativeNormalizationToQuad :=
    Scheme.Hom.normalizationDesc_comp _ _ _ h
  refine ⟨k, ⟨hk₁, hk₂⟩, ?_⟩
  intro k' hk'
  exact Scheme.Hom.normalization.hom_ext _ k' k b (hk'.1.trans hk₁.symm) hk'.2 hk₂

set_option backward.isDefEq.respectTransparency false in
/-- The smooth resolved family is NOT the literal singular quadratic pullback. -/
theorem bZeroResolvedSPQRToQuadFamily_not_isIso : ¬ IsIso bZeroResolvedSPQRToQuadFamily := by
  intro h
  letI := h
  apply bZeroChart1QuadraticFamily_not_smooth
  rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth bZeroResolvedSPQRToQuadFamily]
  exact bZeroResolvedSPQRFamily_smooth

theorem bZeroSPQRRelativeNormalization_not_both_isIso :
    ¬ (IsIso bZeroSPQRToRelativeNormalization ∧ IsIso bZeroSPQRRelativeNormalizationToQuad) := by
  rintro ⟨ha, hb⟩
  letI := ha
  letI := hb
  apply bZeroResolvedSPQRToQuadFamily_not_isIso
  rw [← bZeroSPQRRelativeNormalization_factorization]
  infer_instance

/-- A hypothesis-free relative integral factorization consumer, NOT point-3 closure. -/
theorem bZeroSPQRRelativeNormalization_complete :
    IsNoetherian BZeroResolvedSPQRFamily ∧
    QuasiCompact bZeroResolvedSPQRToQuadFamily ∧ QuasiSeparated bZeroResolvedSPQRToQuadFamily ∧
    IsIntegralHom bZeroSPQRRelativeNormalizationToQuad ∧
    IsDominant bZeroSPQRToRelativeNormalization ∧
    bZeroSPQRToRelativeNormalization ≫ bZeroSPQRRelativeNormalizationToQuad =
      bZeroResolvedSPQRToQuadFamily ∧
    AlgebraicGeometry.IsReduced BZeroSPQRRelativeNormalization ∧
    bZeroSPQRRelativeNormalizationZeroFiberι.ker.comap bZeroSPQRToRelativeNormalization =
      ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r :=
  ⟨inferInstance, inferInstance, inferInstance, bZeroSPQRRelativeNormalization_integral,
    bZeroSPQRToRelativeNormalization_dominant, bZeroSPQRRelativeNormalization_factorization,
    bZeroSPQRRelativeNormalization_reduced, bZeroSPQRRelativeNormalization_fiberKernel_pullback⟩

end
end E11Paper1.Chart4

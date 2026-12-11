module

public import E11Paper1.OriginalExceptionalCoverage

@[expose] public section

/-! A genuine all-point original/global cover using ten smooth cones and
only B != 0 on the exceptional cone. This removes a coverage obstruction
for using the existing exceptional unit model, but does not glue any
modified models or discharge their geometric properties. -/

namespace E11Paper1
noncomputable section
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000

theorem originalPencilOpenGraphSpec_range (i : Fin 11) :
    Set.range (originalPencilOpenGraphSpec i) =
      (PrimeSpectrum.basicOpen (rawAffinePencilCoefficient
        (originalPencilCentralSection i) (originalPencilSparseSection i)) :
          Set (PrimeSpectrum (OriginalPencilChartAlgebra i))) := by
  unfold originalPencilOpenGraphSpec originalPencilOpenGraphHom
  rw [originalPencil_range_spec_comp_iso]
  exact range_localizationAwaySpecι _

def originalExceptionalNeighbor : Fin 4 → Fin 10 := ![7, 5, 3, 0]

theorem originalExceptionalNeighbor_face (k : Fin 4) :
    originalPencilRayFacePositions 0
      (originalPencilCommonRays 0 (originalExceptionalNeighbor k).succ) = {k}ᶜ := by
  fin_cases k <;> decide

theorem originalExceptionalCoordinate_in_overlap
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0)) (k : Fin 4)
    (hk : originalPencilChartCoordinate 0 k ∉ p.asIdeal) :
    p ∈ Set.range (originalPencilSchemeLeft 0 (originalExceptionalNeighbor k).succ) := by
  rw [originalPencilSchemeLeft_range, originalExceptionalNeighbor_face]
  intro l hl
  have hlk : l = k := by simpa using hl
  simpa [hlk] using hk

theorem originalExceptionalBZero_in_smooth_original
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0))
    (hB : originalExceptionalSparseValue ∈ p.asIdeal) :
    ∃ j : Fin 10, ∃ y,
      originalPencilGlobalFamilyChart j.succ y = originalPencilGlobalFamilyChart 0 p := by
  obtain ⟨k, hk⟩ := originalExceptionalSparse_mem_prime p hB
  obtain ⟨w, hw⟩ := originalExceptionalCoordinate_in_overlap p k hk
  let j := (originalExceptionalNeighbor k).succ
  have hcomp : originalPencilSchemeLeft 0 j ≫ originalPencilGlobalFamilyChart 0 =
      originalPencilSchemeRight 0 j ≫ originalPencilGlobalFamilyChart j :=
    (originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing 0 j).w
  refine ⟨originalExceptionalNeighbor k, originalPencilSchemeRight 0 j w, ?_⟩
  rw [← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomp]

/-- All primes, not just closed points or a neighbourhood of the origin. -/
theorem originalExceptional_chart_covered
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0)) :
    (∃ y, originalPencilGlobalGraphOpen 0 y = originalPencilGlobalFamilyChart 0 p) ∨
    (∃ j : Fin 10, ∃ y,
      originalPencilGlobalFamilyChart j.succ y = originalPencilGlobalFamilyChart 0 p) := by
  by_cases hB : originalExceptionalSparseValue ∈ p.asIdeal
  · exact Or.inr (originalExceptionalBZero_in_smooth_original p hB)
  · have hp : p ∈ Set.range (originalPencilOpenGraphSpec 0) := by
      rw [originalPencilOpenGraphSpec_range]
      exact hB
    obtain ⟨y, hy⟩ := hp
    exact Or.inl ⟨y, by rw [originalPencilGlobalGraphOpen, Scheme.Hom.comp_apply, hy]⟩

theorem originalGlobal_exceptionalUnit_smooth_cover (z : OriginalPencilGlobalFamily) :
    (∃ y, originalPencilGlobalGraphOpen 0 y = z) ∨
    (∃ j : Fin 10, ∃ y, originalPencilGlobalFamilyChart j.succ y = z) := by
  obtain ⟨i, p, rfl⟩ := originalPencilGlobalCompleteGate.gluing.glueData.ι_jointly_surjective z
  cases i using Fin.cases with
  | zero => exact originalExceptional_chart_covered p
  | succ j => exact Or.inr ⟨j, p, rfl⟩

abbrev OriginalReducedCoverIndex := Option (Fin 10)

def OriginalReducedCoverChart : OriginalReducedCoverIndex → Scheme
  | none => Spec (CommRingCat.of (OriginalPencilOpenCoefficients 0))
  | some j => OriginalPencilSchemeChart j.succ

def originalReducedCoverι (i : OriginalReducedCoverIndex) :
    OriginalReducedCoverChart i ⟶ OriginalPencilGlobalFamily :=
  match i with
  | none => originalPencilGlobalGraphOpen 0
  | some j => originalPencilGlobalFamilyChart j.succ

instance (i : OriginalReducedCoverIndex) : IsOpenImmersion (originalReducedCoverι i) := by
  cases i with
  | none => exact originalPencilGlobalGraphOpen_isOpenImmersion 0
  | some j => exact originalPencilGlobalFamilyChart_isOpenImmersion j.succ

theorem originalReducedCover_all_points (z : OriginalPencilGlobalFamily) :
    ∃ i y, originalReducedCoverι i y = z := by
  obtain (⟨y, hy⟩ | ⟨j, y, hy⟩) := originalGlobal_exceptionalUnit_smooth_cover z
  · exact ⟨none, y, hy⟩
  · exact ⟨some j, y, hy⟩

def originalReducedCover : OriginalPencilGlobalFamily.OpenCover :=
  Scheme.Cover.mkOfCovers OriginalReducedCoverIndex OriginalReducedCoverChart
    originalReducedCoverι originalReducedCover_all_points

abbrev OriginalReducedQuadraticChart (i : OriginalReducedCoverIndex) : Scheme :=
  pullback (originalReducedCoverι i) originalPencilGlobalQuadraticProjection

def originalReducedQuadraticChartι (i : OriginalReducedCoverIndex) :
    OriginalReducedQuadraticChart i ⟶ OriginalPencilGlobalQuadraticFamily :=
  pullback.snd _ _

instance (i : OriginalReducedCoverIndex) :
    IsOpenImmersion (originalReducedQuadraticChartι i) := by
  unfold originalReducedQuadraticChartι
  infer_instance

theorem originalReducedQuadratic_all_points (z : OriginalPencilGlobalQuadraticFamily) :
    ∃ i y, originalReducedQuadraticChartι i y = z := by
  obtain ⟨i, p, hp⟩ := originalReducedCover_all_points (originalPencilGlobalQuadraticProjection z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback p z hp
  exact ⟨i, w, hw⟩

def originalReducedQuadraticCover : OriginalPencilGlobalQuadraticFamily.OpenCover :=
  Scheme.Cover.mkOfCovers OriginalReducedCoverIndex OriginalReducedQuadraticChart
    originalReducedQuadraticChartι originalReducedQuadratic_all_points

/-- The exceptional member is the EXISTING literal unit-quadratic algebra,
with the forced original parameter -q/B, not a new toric substitute. -/
def originalReducedExceptionalQuadraticIso :
    Spec (CommRingCat.of (OriginalPencilQuadraticAlgebra 0)) ≅
      OriginalReducedQuadraticChart none :=
  (originalPencilQuadratic_isPullback 0).isoPullback ≪≫
    pullback.congrHom (originalPencilGlobalGraphOpen_over_complex_parameter 0).symm rfl ≪≫
    (pullbackRightPullbackFstIso originalPencilGlobalFamilyParameter
      bZeroIncidenceSquareParameter (originalPencilGlobalGraphOpen 0)).symm

@[reassoc]
theorem originalReducedExceptionalQuadraticIso_parameter :
    originalReducedExceptionalQuadraticIso.hom ≫ originalReducedQuadraticChartι none ≫
      originalPencilGlobalQuadraticParameter =
      Spec.map (CommRingCat.ofHom (quadraticRootParameterHom (originalPencilOpenComplexHom 0)
        (originalPencilOpenParameter 0))) := by
  unfold originalReducedExceptionalQuadraticIso originalReducedQuadraticChartι
    originalPencilGlobalQuadraticParameter
  change ((originalPencilQuadratic_isPullback 0).isoPullback ≪≫
    pullback.congrHom (originalPencilGlobalGraphOpen_over_complex_parameter 0).symm rfl ≪≫
    (pullbackRightPullbackFstIso originalPencilGlobalFamilyParameter
      bZeroIncidenceSquareParameter (originalPencilGlobalGraphOpen 0)).symm).hom ≫
    pullback.snd (originalPencilGlobalGraphOpen 0)
      (pullback.fst originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter) ≫
      pullback.snd originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter = _
  erw [Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_snd, pullback.congrHom_hom, pullback.map,
    pullback.lift_snd, Category.comp_id]
  exact (originalPencilQuadratic_isPullback 0).isoPullback_hom_snd

def originalReducedQuadraticSmoothIso (j : Fin 10) :
    OriginalReducedQuadraticChart (some j) ≅ OriginalPencilGlobalQuadraticChart j.succ :=
  (originalPencilGlobalQuadraticChartIso j.succ).symm

@[reassoc]
theorem originalReducedQuadraticSmoothIso_chart (j : Fin 10) :
    (originalReducedQuadraticSmoothIso j).hom ≫ originalPencilGlobalQuadraticChartι j.succ =
      originalReducedQuadraticChartι (some j) := by
  change (originalPencilGlobalQuadraticChartIso j.succ).inv ≫
    ((originalPencilGlobalQuadraticChartIso j.succ).hom ≫ pullback.snd _ _) = _
  rw [Iso.inv_hom_id_assoc]
  rfl

theorem originalGlobal_quadratic_exceptionalUnit_smooth_cover
    (z : OriginalPencilGlobalQuadraticFamily) :
    (∃ y, (originalReducedExceptionalQuadraticIso.hom ≫
      originalReducedQuadraticChartι none) y = z) ∨
    (∃ j : Fin 10, ∃ y, originalPencilGlobalQuadraticChartι j.succ y = z) := by
  obtain ⟨i, y, hy⟩ := originalReducedQuadratic_all_points z
  cases i with
  | none =>
      refine Or.inl ⟨originalReducedExceptionalQuadraticIso.inv y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
      exact hy
  | some j =>
      refine Or.inr ⟨j, (originalReducedQuadraticSmoothIso j).hom y, ?_⟩
      rw [← Scheme.Hom.comp_apply, originalReducedQuadraticSmoothIso_chart]
      exact hy

abbrev OriginalReducedLiteralZeroChart (i : OriginalReducedCoverIndex) : Scheme :=
  pullback (originalReducedQuadraticChartι i)
    (pullback.fst originalPencilGlobalQuadraticParameter (polynomialZeroLocusι ℂ))

def originalReducedLiteralZeroChartι (i : OriginalReducedCoverIndex) :
    OriginalReducedLiteralZeroChart i ⟶ OriginalPencilGlobalQuadraticZeroFiber :=
  pullback.snd _ _

instance (i : OriginalReducedCoverIndex) :
    IsOpenImmersion (originalReducedLiteralZeroChartι i) := by
  unfold originalReducedLiteralZeroChartι
  infer_instance

theorem originalReducedLiteralZero_all_points (z : OriginalPencilGlobalQuadraticZeroFiber) :
    ∃ i y, originalReducedLiteralZeroChartι i y = z := by
  obtain ⟨i, p, hp⟩ := originalReducedQuadratic_all_points
    (pullback.fst originalPencilGlobalQuadraticParameter (polynomialZeroLocusι ℂ) z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback p z hp
  exact ⟨i, w, hw⟩

def originalReducedLiteralZeroCover : OriginalPencilGlobalQuadraticZeroFiber.OpenCover :=
  Scheme.Cover.mkOfCovers OriginalReducedCoverIndex OriginalReducedLiteralZeroChart
    originalReducedLiteralZeroChartι originalReducedLiteralZero_all_points

theorem originalReducedOriginalZero_all_points (z : OriginalPencilGlobalOriginalZeroFiber) :
    ∃ i y, (originalReducedLiteralZeroChartι i ≫
      originalPencilGlobalQuadraticZeroFiberIso.hom) y = z := by
  obtain ⟨i, y, hy⟩ := originalReducedLiteralZero_all_points
    (originalPencilGlobalQuadraticZeroFiberIso.inv z)
  refine ⟨i, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

/-- Unconditional ORIGINAL-target coverage reduction, not the modified T1 consumer. -/
theorem original_global_coverage_reduction_complete :
    (∀ p : PrimeSpectrum (OriginalPencilChartAlgebra 0),
      originalExceptionalSparseValue ∈ p.asIdeal →
      ∃ j : Fin 10, ∃ y,
        originalPencilGlobalFamilyChart j.succ y = originalPencilGlobalFamilyChart 0 p) ∧
    (∀ z : OriginalPencilGlobalFamily, ∃ i y, originalReducedCoverι i y = z) ∧
    (∀ z : OriginalPencilGlobalQuadraticFamily, ∃ i y, originalReducedQuadraticChartι i y = z) ∧
    (∀ z : OriginalPencilGlobalQuadraticZeroFiber,
      ∃ i y, originalReducedLiteralZeroChartι i y = z) ∧
    (∀ z : OriginalPencilGlobalOriginalZeroFiber, ∃ i y,
      (originalReducedLiteralZeroChartι i ≫ originalPencilGlobalQuadraticZeroFiberIso.hom) y = z) :=
  ⟨originalExceptionalBZero_in_smooth_original, originalReducedCover_all_points,
    originalReducedQuadratic_all_points, originalReducedLiteralZero_all_points,
    originalReducedOriginalZero_all_points⟩

end
end E11Paper1

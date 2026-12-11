module

public import E11Paper1.OriginalFinalAbsoluteNormalization

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace OriginalFinalAtlas
open OriginalFinalGlobalGlue (Model ι toGlobalQuadratic parameter)
open OriginalFinalSectors (atlas)

/-- An index of the existing affine atlas in its actual glued sector. -/
abbrev Index := Σ i : OriginalReducedCoverIndex, (atlas i).I₀

abbrev chart (a : Index) := (atlas a.1).X a.2

def inclusion (a : Index) : chart a ⟶ Model :=
  (atlas a.1).f a.2 ≫ ι a.1

instance (a : Index) : IsAffine (chart a) :=
  inferInstanceAs (IsAffine ((atlas a.1).X a.2))

instance (a : Index) : IsOpenImmersion (inclusion a) := by
  unfold inclusion
  infer_instance

theorem source_covered (x : Model) : ∃ a y, inclusion a y = x := by
  obtain ⟨i, z, rfl⟩ := OriginalFinalGlobalGlue.cover x
  obtain ⟨c, y, hy⟩ := OriginalFinalSectors.chart_cover i z
  exact ⟨⟨i,c⟩, y, by rw [inclusion, Scheme.Hom.comp_apply, hy]⟩

/-- The source atlas on the very same global model as the absolute comparison. -/
def affineCover : Model.OpenCover :=
  Scheme.Cover.mkOfCovers Index chart inclusion source_covered

@[reassoc] theorem inclusion_over_target (a : Index) :
    inclusion a ≫ toGlobalQuadratic =
      (atlas a.1).f a.2 ≫ OriginalFinalSectors.toGlobalQuadratic a.1 := by
  rw [inclusion, Category.assoc, OriginalFinalGlobalGlue.ι_toGlobalQuadratic]

@[reassoc] theorem inclusion_parameter (a : Index) :
    inclusion a ≫ parameter =
      (atlas a.1).f a.2 ≫ OriginalFinalSectors.parameter a.1 := by
  rw [inclusion, Category.assoc, OriginalFinalGlobalGlue.ι_parameter]

abbrev ZeroFiber := pullback parameter (polynomialZeroLocusι ℂ)

/-- The induced atlas of the literal zero fibre of the global model. -/
def zeroCover : ZeroFiber.OpenCover :=
  affineCover.pullback₂ (pullback.fst parameter (polynomialZeroLocusι ℂ))

/-- Every quadratic target point above the exceptional B=0 locus lies in a
smooth original chart, for arbitrary scheme points. -/
theorem exceptional_BZero_in_smooth (z : OriginalPencilGlobalQuadraticFamily)
    (p : PrimeSpectrum (OriginalPencilChartAlgebra 0))
    (hp : originalPencilGlobalFamilyChart 0 p = originalPencilGlobalQuadraticProjection z)
    (hB : originalExceptionalSparseValue ∈ p.asIdeal) :
    ∃ j : Fin 10, ∃ y, originalReducedQuadraticChartι (some j) y = z := by
  obtain ⟨j, y, hy⟩ := originalExceptionalBZero_in_smooth_original p hB
  have h : originalReducedCoverι (some j) y = originalPencilGlobalQuadraticProjection z := hy.trans hp
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y z h
  exact ⟨j, w, hw⟩

/-- Any sector whose actual map is surjective already gives coverage by the
global atlas of every point of its original target chart. -/
theorem target_from_sector (i : OriginalReducedCoverIndex)
    (h : Surjective (OriginalFinalSectors.member i).toTarget)
    (x : OriginalReducedQuadraticChart i) :
    ∃ a : Index, ∃ y, (inclusion a ≫ toGlobalQuadratic) y = originalReducedQuadraticChartι i x := by
  letI := h
  obtain ⟨z, hz⟩ := ((OriginalFinalSectors.member i).toTarget).surjective x
  obtain ⟨c, y, hy⟩ := OriginalFinalSectors.chart_cover i z
  refine ⟨⟨i,c⟩, y, ?_⟩
  rw [inclusion_over_target, OriginalFinalSectors.toGlobalQuadratic, Scheme.Hom.comp_apply, hy,
    Scheme.Hom.comp_apply, hz]

theorem first_target_surjective : Surjective (OriginalFinalSectors.member (some 0)).toTarget :=
  inferInstanceAs (Surjective (SPQRRees.toOriginalQuadraticChart ≫ (originalReducedQuadraticSmoothIso 0).inv))

theorem fourth_target_surjective : Surjective (OriginalFinalSectors.member (some 3)).toTarget := by
  let i : Fin 10 := 3
  let f := Chart4.SPQRRees.toOriginalQuadraticChart
  let g : OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ ⟶ OriginalReducedQuadraticChart (some i) :=
    (originalReducedQuadraticSmoothIso i).inv
  have hf : Surjective f := inferInstanceAs (Surjective Chart4.SPQRRees.toOriginalQuadraticChart)
  have hg : Surjective g := inferInstanceAs (Surjective (originalReducedQuadraticSmoothIso i).inv)
  change Surjective (f ≫ g)
  exact ⟨hg.1.comp hf.1⟩

end OriginalFinalAtlas
end
end E11Paper1

module

public import E11Paper1.OriginalFinalGlobalGlue
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace OriginalFinalRelativeNormalization
open OriginalFinalGlobalGlue (Model toGlobalQuadratic)

private theorem compact_of_finite_cover {X : Scheme} (U : X.OpenCover)
    [Finite U.I₀] (h : ∀ i, CompactSpace (U.X i)) : CompactSpace X := by
  constructor
  rw [← U.iUnion_range]
  exact isCompact_iUnion fun i => by
    letI := h i
    exact isCompact_range (U.f i).continuous

private theorem exceptional_noetherian : IsNoetherian OriginalExceptionalFinal.Model := by
  haveI := e11UnitDescendedExceptionalModel_smooth ℂ OriginalExceptionalFinal.unit
    OriginalExceptionalFinal.coefficientHom
  have hn := LocallyOfFiniteType.isLocallyNoetherian
    (e11UnitDescendedExceptionalStructureMap ℂ OriginalExceptionalFinal.unit
      OriginalExceptionalFinal.coefficientHom)
  let U := OriginalFinalSectors.atlas none
  letI : Finite U.I₀ := inferInstanceAs (Finite (Fin 16))
  rw [AlgebraicGeometry.isNoetherian_iff]
  exact ⟨hn, compact_of_finite_cover U (fun c => inferInstance)⟩

private theorem smooth_noetherian (j : Fin 10) :
    IsNoetherian (OriginalFinalSectors.Model (some j)) := by
  let U := OriginalFinalSectors.graphCover j
  letI : Finite U.I₀ := inferInstanceAs (Finite (Fin 15))
  have hn (c : U.I₀) : IsLocallyNoetherian (U.X c) := by
    change IsLocallyNoetherian (Spec (CommRingCat.of
      (OriginalSectorCharts.Ring j (OriginalSectorGraph.oldIndex c))))
    infer_instance
  letI := (isLocallyNoetherian_iff_openCover U).mpr hn
  let m := OriginalFinalSectorGraphTransport.modelIso j
  have hc := compact_of_finite_cover U (fun c => by
    change CompactSpace (Spec (CommRingCat.of
      (OriginalSectorCharts.Ring j (OriginalSectorGraph.oldIndex c))))
    infer_instance)
  letI := hc
  rw [AlgebraicGeometry.isNoetherian_iff]
  refine ⟨isLocallyNoetherian_of_isOpenImmersion m.hom, ⟨?_⟩⟩
  rw [← Set.range_eq_univ.mpr m.inv.surjective]
  exact isCompact_range m.inv.continuous

instance model_noetherian : IsNoetherian Model := by
  let U := OriginalFinalGlobalGlue.glueData.openCover
  letI : Finite U.I₀ := inferInstanceAs (Finite OriginalReducedCoverIndex)
  have h (j : U.I₀) : IsNoetherian (U.X j) := by
    change IsNoetherian (OriginalFinalSectors.Model j)
    cases j with
    | none => exact exceptional_noetherian
    | some j => exact smooth_noetherian j
  rw [AlgebraicGeometry.isNoetherian_iff]
  exact ⟨(isLocallyNoetherian_iff_openCover U).mpr (fun j => (h j).toIsLocallyNoetherian),
    compact_of_finite_cover U (fun j => (h j).toCompactSpace)⟩

/-- The canonical relative integral normalization of the constructed global morphism. -/
abbrev Normalization : Scheme := toGlobalQuadratic.normalization

abbrev refinement : Model ⟶ Normalization := toGlobalQuadratic.toNormalization

abbrev toQuadratic : Normalization ⟶ OriginalPencilGlobalQuadraticFamily :=
  toGlobalQuadratic.fromNormalization

theorem refinement_factor : refinement ≫ toQuadratic = toGlobalQuadratic :=
  toGlobalQuadratic.toNormalization_fromNormalization

def parameter : Normalization ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  toQuadratic ≫ originalPencilGlobalQuadraticParameter

theorem refinement_parameter : refinement ≫ parameter = OriginalFinalGlobalGlue.parameter := by
  rw [parameter, ← Category.assoc, refinement_factor]
  rfl

theorem integral : IsIntegralHom toQuadratic := inferInstance

theorem refinement_dominant : IsDominant refinement := inferInstance

/-- The canonical integral normalization commutes with restriction to each
original quadratic target open. -/
def restrictNormalization (j : OriginalReducedCoverIndex) :
    (pullback.snd toGlobalQuadratic (originalReducedQuadraticChartι j)).normalization ≅
      pullback toQuadratic (originalReducedQuadraticChartι j) := by
  let g := originalReducedQuadraticChartι j
  change (pullback.snd toGlobalQuadratic g).normalization ≅ pullback toQuadratic g
  exact asIso (toGlobalQuadratic.normalizationPullback g)

theorem restrictNormalization_over_target (j : OriginalReducedCoverIndex) :
    (restrictNormalization j).hom ≫ pullback.snd toQuadratic (originalReducedQuadraticChartι j) =
      (pullback.snd toGlobalQuadratic (originalReducedQuadraticChartι j)).fromNormalization :=
  toGlobalQuadratic.normalizationPullback_snd _

end OriginalFinalRelativeNormalization
end
end E11Paper1

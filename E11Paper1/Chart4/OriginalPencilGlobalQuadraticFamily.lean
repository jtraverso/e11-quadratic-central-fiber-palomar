module

public import E11Paper1.OriginalPencilGlobalSourceConsumer
public import E11Paper1.Chart4.OriginalPencilBZeroChart1Quadratic

@[expose] public section

/-! The literal UNLOCALIZED quadratic base change of the actual eleven-chart
global original pencil. This is the original target, NOT a smooth modified
family. In particular its eleven-chart cover does not by itself close T1-F. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 50000

abbrev OriginalPencilGlobalQuadraticFamily : Scheme :=
  pullback originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter

def originalPencilGlobalQuadraticParameter :
    OriginalPencilGlobalQuadraticFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  pullback.snd _ _

def originalPencilGlobalQuadraticProjection :
    OriginalPencilGlobalQuadraticFamily ⟶ OriginalPencilGlobalFamily :=
  pullback.fst _ _

theorem originalPencilGlobalQuadratic_literal_square :
    originalPencilGlobalQuadraticProjection ≫ originalPencilGlobalFamilyParameter =
      originalPencilGlobalQuadraticParameter ≫ bZeroIncidenceSquareParameter :=
  pullback.condition

abbrev OriginalPencilGlobalQuadraticChart (i : Fin 11) : Scheme :=
  pullback (originalPencilChartToParameterSpec i) bZeroIncidenceSquareParameter

def originalPencilGlobalQuadraticChartIso (i : Fin 11) :
    OriginalPencilGlobalQuadraticChart i ≅
      pullback (originalPencilGlobalFamilyChart i)
        (pullback.fst originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter) :=
  pullback.congrHom (originalPencilGlobalFamilyChart_over_complex_parameter i).symm rfl ≪≫
    (pullbackRightPullbackFstIso originalPencilGlobalFamilyParameter
      bZeroIncidenceSquareParameter (originalPencilGlobalFamilyChart i)).symm

def originalPencilGlobalQuadraticChartι (i : Fin 11) :
    OriginalPencilGlobalQuadraticChart i ⟶ OriginalPencilGlobalQuadraticFamily :=
  (originalPencilGlobalQuadraticChartIso i).hom ≫ pullback.snd _ _

instance (i : Fin 11) : IsOpenImmersion (originalPencilGlobalQuadraticChartι i) := by
  unfold originalPencilGlobalQuadraticChartι
  infer_instance

@[reassoc]
theorem originalPencilGlobalQuadraticChartι_projection (i : Fin 11) :
    originalPencilGlobalQuadraticChartι i ≫ originalPencilGlobalQuadraticProjection =
      pullback.fst (originalPencilChartToParameterSpec i) bZeroIncidenceSquareParameter ≫
        originalPencilGlobalFamilyChart i := by
  simp [originalPencilGlobalQuadraticChartι, originalPencilGlobalQuadraticChartIso,
    originalPencilGlobalQuadraticProjection, pullback.congrHom, Category.assoc]

@[reassoc]
theorem originalPencilGlobalQuadraticChartι_parameter (i : Fin 11) :
    originalPencilGlobalQuadraticChartι i ≫ originalPencilGlobalQuadraticParameter =
      pullback.snd (originalPencilChartToParameterSpec i) bZeroIncidenceSquareParameter := by
  simp [originalPencilGlobalQuadraticChartι, originalPencilGlobalQuadraticChartIso,
    originalPencilGlobalQuadraticParameter, pullback.congrHom, Category.assoc]

theorem originalPencilGlobalQuadratic_chart_cover (z : OriginalPencilGlobalQuadraticFamily) :
    ∃ i y, originalPencilGlobalQuadraticChartι i y = z := by
  obtain ⟨i, p, hp⟩ := originalPencilGlobalCompleteGate.gluing.glueData.ι_jointly_surjective
    (originalPencilGlobalQuadraticProjection z)
  change originalPencilGlobalFamilyChart i p =
    pullback.fst originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter z at hp
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback p z hp
  let e := originalPencilGlobalQuadraticChartIso i
  let f := originalPencilGlobalQuadraticChartι i
  refine ⟨i, e.inv w, ?_⟩
  have he : e.inv ≫ f = pullback.snd (originalPencilGlobalFamilyChart i) _ := by
    change e.inv ≫ e.hom ≫ _ = _
    exact e.inv_hom_id_assoc _
  exact (Scheme.Hom.comp_apply e.inv f w).symm.trans <|
    (congrArg (fun m => m w) he).trans hw

def originalPencilGlobalQuadraticCover : OriginalPencilGlobalQuadraticFamily.OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 11) OriginalPencilGlobalQuadraticChart
    originalPencilGlobalQuadraticChartι originalPencilGlobalQuadratic_chart_cover

/-- Entire intersections, not only common dense tori. -/
theorem originalPencilGlobalQuadratic_pair_isPullback (i j : Fin 11) :
    IsPullback (originalPencilGlobalQuadraticCover.gluedCover.f i j)
      (originalPencilGlobalQuadraticCover.gluedCover.t i j ≫
        originalPencilGlobalQuadraticCover.gluedCover.f j i)
      (originalPencilGlobalQuadraticChartι i) (originalPencilGlobalQuadraticChartι j) := by
  change IsPullback (pullback.fst _ _) ((pullbackSymmetry _ _).hom ≫ pullback.fst _ _) _ _
  let f := originalPencilGlobalQuadraticChartι i
  let g := originalPencilGlobalQuadraticChartι j
  change IsPullback (pullback.fst f g) ((pullbackSymmetry f g).hom ≫ pullback.fst g f) f g
  rw [pullbackSymmetry_hom_comp_fst f g]
  exact IsPullback.of_hasPullback f g

theorem originalPencilGlobalQuadratic_cocycle (i j k : Fin 11) :
    originalPencilGlobalQuadraticCover.gluedCover.t' i j k ≫
      originalPencilGlobalQuadraticCover.gluedCover.t' j k i ≫
      originalPencilGlobalQuadraticCover.gluedCover.t' k i j = 𝟙 _ :=
  originalPencilGlobalQuadraticCover.glued_cover_cocycle i j k

abbrev OriginalPencilGlobalQuadraticZeroFiber : Scheme :=
  pullback originalPencilGlobalQuadraticParameter (polynomialZeroLocusι ℂ)

abbrev OriginalPencilGlobalOriginalZeroFiber : Scheme :=
  pullback originalPencilGlobalFamilyParameter (polynomialZeroLocusι ℂ)

def originalPencilGlobalQuadraticZeroFiberIso :
    OriginalPencilGlobalQuadraticZeroFiber ≅ OriginalPencilGlobalOriginalZeroFiber :=
  pullbackLeftPullbackSndIso originalPencilGlobalFamilyParameter bZeroIncidenceSquareParameter
      (polynomialZeroLocusι ℂ) ≪≫
    pullback.congrHom rfl polynomialZeroLocusι_squareParameter

end
end E11Paper1.Chart4

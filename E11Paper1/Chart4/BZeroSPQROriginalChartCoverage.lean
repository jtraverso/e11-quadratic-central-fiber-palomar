module

public import E11Paper1.Chart4.OriginalPencilIncidenceSurjectivity
public import E11Paper1.Chart4.OriginalPencilGlobalQuadraticFamily
public import E11Paper1.Chart4.BZeroSPQRLocalClosure

@[expose] public section

/-! The SAME independent SPQR Rees model covers the ACTUAL unlocalized
original chart 1, not merely the intermediate incidence target. Both literal
central fibres and arbitrary base changes are included. This is not coverage
of the other ten original charts, nor a global modified family. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 50000

@[reassoc]
theorem bZeroIncidenceGluedToOriginal_global :
    bZeroIncidenceGluedToOriginal ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ =
      bZeroIncidenceGluedToGlobal := by
  apply bZeroIncidenceGlueData.openCover.hom_ext
  intro side
  change bZeroIncidenceGlueData.ι side ≫ (bZeroIncidenceGluedToOriginal ≫ _) =
    bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedToGlobal
  erw [bZeroIncidenceGluedToOriginal_chart_assoc, bZeroIncidenceGluedToGlobal_chart]
  rfl

@[reassoc]
theorem bZeroIncidenceGluedToOriginal_parameter :
    bZeroIncidenceGluedToOriginal ≫ originalPencilChartToParameterSpec (3 : Fin 10).succ =
      bZeroIncidenceGluedParameter := by
  rw [← originalPencilGlobalFamilyChart_over_complex_parameter,
    ← Category.assoc, bZeroIncidenceGluedToOriginal_global]
  rfl

def bZeroIncidenceOriginalQuadraticPullbackIso : BZeroIncidenceGluedQuadraticFamily ≅
    pullback bZeroIncidenceGluedToOriginal
      (pullback.fst (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        bZeroIncidenceSquareParameter) :=
  pullback.congrHom bZeroIncidenceGluedToOriginal_parameter.symm rfl ≪≫
    (pullbackRightPullbackFstIso (originalPencilChartToParameterSpec (3 : Fin 10).succ)
      bZeroIncidenceSquareParameter bZeroIncidenceGluedToOriginal).symm

def bZeroIncidenceQuadraticToOriginalChart : BZeroIncidenceGluedQuadraticFamily ⟶
    OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ :=
  bZeroIncidenceOriginalQuadraticPullbackIso.hom ≫ pullback.snd _ _

instance : Surjective bZeroIncidenceQuadraticToOriginalChart := by
  unfold bZeroIncidenceQuadraticToOriginalChart
  infer_instance

@[reassoc]
theorem bZeroIncidenceQuadraticToOriginalChart_parameter :
    bZeroIncidenceQuadraticToOriginalChart ≫
      pullback.snd (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        bZeroIncidenceSquareParameter = bZeroIncidenceGluedQuadraticParameter := by
  simp [bZeroIncidenceQuadraticToOriginalChart, bZeroIncidenceOriginalQuadraticPullbackIso,
    bZeroIncidenceGluedQuadraticParameter, pullback.congrHom, Category.assoc]

@[reassoc]
theorem bZeroIncidenceQuadraticToOriginalChart_projection :
    bZeroIncidenceQuadraticToOriginalChart ≫
      pullback.fst (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        bZeroIncidenceSquareParameter =
      pullback.fst bZeroIncidenceGluedParameter bZeroIncidenceSquareParameter ≫
        bZeroIncidenceGluedToOriginal := by
  simp [bZeroIncidenceQuadraticToOriginalChart, bZeroIncidenceOriginalQuadraticPullbackIso,
    pullback.congrHom, Category.assoc]

abbrev OriginalPencilChart1ZeroFiber : Scheme :=
  pullback (originalPencilChartToParameterSpec (3 : Fin 10).succ) (polynomialZeroLocusι ℂ)

def bZeroIncidenceOriginalZeroPullbackIso : BZeroIncidenceGluedZeroFiber ≅
    pullback bZeroIncidenceGluedToOriginal
      (pullback.fst (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        (polynomialZeroLocusι ℂ)) :=
  pullback.congrHom bZeroIncidenceGluedToOriginal_parameter.symm rfl ≪≫
    (pullbackRightPullbackFstIso (originalPencilChartToParameterSpec (3 : Fin 10).succ)
      (polynomialZeroLocusι ℂ) bZeroIncidenceGluedToOriginal).symm

def bZeroIncidenceZeroToOriginalChart : BZeroIncidenceGluedZeroFiber ⟶
    OriginalPencilChart1ZeroFiber :=
  bZeroIncidenceOriginalZeroPullbackIso.hom ≫ pullback.snd _ _

instance : Surjective bZeroIncidenceZeroToOriginalChart := by
  unfold bZeroIncidenceZeroToOriginalChart
  infer_instance

namespace SPQRRees

def toOriginalQuadraticChart : Model ⟶ OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ :=
  toIncidenceQuadratic ≫ bZeroIncidenceQuadraticToOriginalChart

instance : Surjective toOriginalQuadraticChart := by
  unfold toOriginalQuadraticChart
  infer_instance

@[reassoc]
theorem toOriginalQuadraticChart_parameter :
    toOriginalQuadraticChart ≫
      pullback.snd (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        bZeroIncidenceSquareParameter = parameter := by
  rw [toOriginalQuadraticChart, Category.assoc,
    bZeroIncidenceQuadraticToOriginalChart_parameter, toIncidenceQuadratic_parameter]

@[reassoc]
theorem toOriginalQuadraticChart_global :
    toOriginalQuadraticChart ≫
      pullback.fst (originalPencilChartToParameterSpec (3 : Fin 10).succ)
        bZeroIncidenceSquareParameter ≫ originalPencilGlobalFamilyChart (3 : Fin 10).succ =
      toGlobal := by
  rw [toOriginalQuadraticChart, Category.assoc,
    bZeroIncidenceQuadraticToOriginalChart_projection_assoc,
    bZeroIncidenceGluedToOriginal_global]
  exact toIncidenceQuadratic_global

theorem original_chart_covered (z : OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ) :
    ∃ c y, (chart c ≫ toOriginalQuadraticChart) y = z := by
  obtain ⟨x, hx⟩ := toOriginalQuadraticChart.surjective z
  obtain ⟨c, y, hy⟩ := chart_cover x
  refine ⟨c, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, hx]

theorem original_chart_baseChange_surjective {T : Scheme}
    (g : T ⟶ OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ) :
    Surjective (pullback.snd toOriginalQuadraticChart g) := inferInstance

def toOriginalChartZeroFiber : ZeroFiber ⟶ OriginalPencilChart1ZeroFiber :=
  toOriginalIncidenceZeroFiber ≫ bZeroIncidenceZeroToOriginalChart

instance : Surjective toOriginalChartZeroFiber := by
  unfold toOriginalChartZeroFiber
  infer_instance

theorem original_chart_zeroFiber_covered (z : OriginalPencilChart1ZeroFiber) :
    ∃ c y, (fiberChart c ≫ toOriginalChartZeroFiber) y = z := by
  obtain ⟨x, hx⟩ := toOriginalChartZeroFiber.surjective z
  obtain ⟨c, y, hy⟩ := fiberChart_cover x
  refine ⟨c, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy, hx]

theorem original_chart_zeroFiber_baseChange_surjective {T : Scheme}
    (g : T ⟶ OriginalPencilChart1ZeroFiber) :
    Surjective (pullback.snd toOriginalChartZeroFiber g) := inferInstance

def toOriginalGlobalQuadratic : Model ⟶ OriginalPencilGlobalQuadraticFamily :=
  toOriginalQuadraticChart ≫ originalPencilGlobalQuadraticChartι (3 : Fin 10).succ

@[reassoc]
theorem toOriginalGlobalQuadratic_parameter :
    toOriginalGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter = parameter := by
  rw [toOriginalGlobalQuadratic, Category.assoc,
    originalPencilGlobalQuadraticChartι_parameter, toOriginalQuadraticChart_parameter]

@[reassoc]
theorem toOriginalGlobalQuadratic_projection :
    toOriginalGlobalQuadratic ≫ originalPencilGlobalQuadraticProjection = toGlobal := by
  rw [toOriginalGlobalQuadratic, Category.assoc,
    originalPencilGlobalQuadraticChartι_projection]
  exact toOriginalQuadraticChart_global

/-- Exact image: the original global chart 1, not the whole global family. -/
theorem original_global_exact_range : Set.range toOriginalGlobalQuadratic =
    Set.range (originalPencilGlobalQuadraticChartι (3 : Fin 10).succ) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨toOriginalQuadraticChart x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := toOriginalQuadraticChart.surjective x
    exact ⟨y, by rw [toOriginalGlobalQuadratic, Scheme.Hom.comp_apply, hy]⟩

theorem original_chart_modification_complete :
    Surjective toOriginalQuadraticChart ∧
    (∀ z : OriginalPencilGlobalQuadraticChart (3 : Fin 10).succ,
      ∃ c y, (chart c ≫ toOriginalQuadraticChart) y = z) ∧
    Surjective toOriginalChartZeroFiber ∧
    (∀ z : OriginalPencilChart1ZeroFiber,
      ∃ c y, (fiberChart c ≫ toOriginalChartZeroFiber) y = z) ∧
    toOriginalGlobalQuadratic ≫ originalPencilGlobalQuadraticParameter = parameter ∧
    toOriginalGlobalQuadratic ≫ originalPencilGlobalQuadraticProjection = toGlobal ∧
    Smooth structureMap ∧ AlgebraicGeometry.IsReduced ZeroFiber ∧
    (∀ c (p : Ideal (BZeroSPQRChartRing c)) [p.IsPrime],
      IsStrictNormalCrossingsAt (bZeroSPQRLabels c) (bZeroSPQRComponentEq c) p) ∧
    toNormalized ≫ normalizedQuadraticFamilyToQuad = toQuad :=
  ⟨inferInstance, original_chart_covered, inferInstance, original_chart_zeroFiber_covered,
    toOriginalGlobalQuadratic_parameter, toOriginalGlobalQuadratic_projection,
    smooth, zeroFiber_reduced, fun c p _ => strictSNC c p, toNormalized_factorization⟩

end SPQRRees
end
end E11Paper1.Chart4

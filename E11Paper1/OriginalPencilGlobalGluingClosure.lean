module

public import E11Paper1.OriginalPencilGlobalGluingTask
public import E11Paper1.OriginalPencilGlobalGluingData

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

/-! # Closure of the four ORIGINAL eleven-chart pencil gates

1. `originalPencilGluingGate` (in `E11Paper1.OriginalPencilGlobalGluingData`) is the
   unconditional gluing gate on the frozen chart and overlap spectra.
2. `originalPencilParameterGate` descends the full original complex parameter.
3. `originalPencilIntersectionGate` identifies the pullback of two chart inclusions
   in the glued scheme with the frozen common-face overlap, with both projections.
4. `originalPencilFiberGate` covers the literal central fiber by the chart zero fibers.

All four are assembled with the same gluing witness in
`originalPencilGlobalCompleteGate`. -/

/-! ## Gate 2: the full original complex parameter -/

/-- The parameter morphism of the glued scheme, descended from the chart parameters. -/
def originalPencilGlobalParameter (g : OriginalPencilGluingGate) :
    g.glueData.glued ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Multicoequalizer.desc g.glueData.diagram _ (fun i => originalPencilChartToParameterSpec i)
    (by
      rintro ⟨i, j⟩
      change originalPencilSchemeLeft i j ≫ originalPencilChartToParameterSpec i =
        ((g.transition i j).hom ≫ originalPencilSchemeLeft j i) ≫
          originalPencilChartToParameterSpec j
      exact (originalPencilOverlap_over_complex_parameter_spec i j).trans
        (congrArg (fun f => f ≫ originalPencilChartToParameterSpec j) (g.right_triangle i j)).symm)

theorem originalPencilGlobalParameter_chart (g : OriginalPencilGluingGate) (i : Fin 11) :
    g.glueData.ι i ≫ originalPencilGlobalParameter g = originalPencilChartToParameterSpec i := by
  show Multicoequalizer.π g.glueData.diagram i ≫ _ = _
  exact Multicoequalizer.π_desc _ _ _ _ _

/-- Gate 2. -/
def originalPencilParameterGate (g : OriginalPencilGluingGate) :
    OriginalPencilParameterGate g where
  parameter := originalPencilGlobalParameter g
  chart_parameter := originalPencilGlobalParameter_chart g

/-! ## Gate 3: chart intersections in the glued scheme -/

theorem originalPencil_glue_isPullback (g : OriginalPencilGluingGate) (i j : Fin 11) :
    IsPullback (originalPencilSchemeLeft i j) (originalPencilSchemeRight i j)
      (g.glueData.ι i) (g.glueData.ι j) := by
  have h : IsPullback (g.glueData.f i j) (g.glueData.t i j ≫ g.glueData.f j i)
      (g.glueData.ι i) (g.glueData.ι j) :=
    IsPullback.of_isLimit (g.glueData.vPullbackConeIsLimit i j)
  have hr : g.glueData.t i j ≫ g.glueData.f j i = originalPencilSchemeRight i j :=
    g.right_triangle i j
  rw [hr] at h
  exact h

/-- Gate 3. -/
def originalPencilIntersectionGate (g : OriginalPencilGluingGate) :
    OriginalPencilIntersectionGate g where
  iso i j := (originalPencil_glue_isPullback g i j).isoPullback
  fst_eq i j := (originalPencil_glue_isPullback g i j).isoPullback_hom_fst
  snd_eq i j := (originalPencil_glue_isPullback g i j).isoPullback_hom_snd

/-! ## Gate 4: the literal central fiber -/

section Fiber

variable (g : OriginalPencilGluingGate) (p : OriginalPencilParameterGate g)

/-- The chart zero fiber mapping into the global zero fiber. -/
def originalPencilChartFiberMap (i : Fin 11) :
    OriginalPencilChartZeroFiber i ⟶ OriginalPencilGlobalZeroFiber g p :=
  pullback.map _ _ _ _ (g.glueData.ι i) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (p.chart_parameter i).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem originalPencilChartFiberMap_fst (i : Fin 11) :
    originalPencilChartFiberMap g p i ≫ pullback.fst _ _ =
      pullback.fst (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ) ≫
        g.glueData.ι i :=
  pullback.lift_fst _ _ _

theorem originalPencilChartFiberMap_snd (i : Fin 11) :
    originalPencilChartFiberMap g p i ≫ pullback.snd _ _ =
      pullback.snd (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ) := by
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem originalPencilChartFiberMap_cartesian (i : Fin 11) :
    IsPullback (pullback.fst (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ))
      (originalPencilChartFiberMap g p i) (g.glueData.ι i) (pullback.fst _ _) := by
  have hright : IsPullback (pullback.snd p.parameter (polynomialZeroLocusι ℂ))
      (pullback.fst p.parameter (polynomialZeroLocusι ℂ)) (polynomialZeroLocusι ℂ)
      p.parameter :=
    (IsPullback.of_hasPullback p.parameter (polynomialZeroLocusι ℂ)).flip
  have houter : IsPullback (originalPencilChartFiberMap g p i ≫
        pullback.snd p.parameter (polynomialZeroLocusι ℂ))
      (pullback.fst (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ))
      (polynomialZeroLocusι ℂ) (g.glueData.ι i ≫ p.parameter) := by
    erw [originalPencilChartFiberMap_snd g p i, p.chart_parameter i]
    exact (IsPullback.of_hasPullback _ _).flip
  exact (IsPullback.of_right houter (originalPencilChartFiberMap_fst g p i) hright).flip

instance originalPencilChartFiberMap_isOpenImmersion (i : Fin 11) :
    IsOpenImmersion (originalPencilChartFiberMap g p i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalPencilChartFiberMap_cartesian g p i) (g.glueData.ι_isOpenImmersion i)

theorem originalPencilChartFiberMap_covers (x : (OriginalPencilGlobalZeroFiber g p).carrier) :
    ∃ (i : Fin 11) (y : (OriginalPencilChartZeroFiber i).carrier),
      originalPencilChartFiberMap g p i y = x := by
  obtain ⟨i, u, hu⟩ := g.glueData.ι_jointly_surjective
    (pullback.fst p.parameter (polynomialZeroLocusι ℂ) x)
  have hsq := originalPencilChartFiberMap_cartesian g p i
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.glueData.ι i)
    (g := pullback.fst p.parameter (polynomialZeroLocusι ℂ)) u x hu
  refine ⟨i, hsq.isoPullback.inv z, ?_⟩
  exact (congrArg (fun f => f z) hsq.isoPullback_inv_snd).trans hz

/-- Gate 4. -/
def originalPencilFiberGate : OriginalPencilFiberGate g p where
  chartMap := originalPencilChartFiberMap g p
  chart_fst := originalPencilChartFiberMap_fst g p
  chart_snd := originalPencilChartFiberMap_snd g p
  chart_open := originalPencilChartFiberMap_isOpenImmersion g p
  cartesian := originalPencilChartFiberMap_cartesian g p
  covers := originalPencilChartFiberMap_covers g p

end Fiber

/-! ## The complete gate with one gluing witness -/

/-- All four original pencil gates, built on the single gluing witness
`originalPencilGluingGate`. -/
def originalPencilGlobalCompleteGate : OriginalPencilGlobalCompleteGate where
  gluing := originalPencilGluingGate
  parameter := originalPencilParameterGate originalPencilGluingGate
  intersections := originalPencilIntersectionGate originalPencilGluingGate
  fiber := originalPencilFiberGate originalPencilGluingGate
    (originalPencilParameterGate originalPencilGluingGate)

theorem originalPencilGlobalCompleteGate_gluing :
    originalPencilGlobalCompleteGate.gluing = originalPencilGluingGate := rfl

/-- Simultaneous consumer of all four fields of the complete gate: the eleven
original charts are open immersions jointly covering the glued scheme, every
pairwise intersection is the frozen common-face overlap with both frozen
projections, the full original complex parameter restricts to every chart
parameter, and the original chart zero fibers are open, cartesian and jointly
cover the literal central fiber. -/
theorem originalPencilGlobalCompleteGate_consumer :
    let G := originalPencilGlobalCompleteGate
    (∀ i, IsOpenImmersion (G.gluing.glueData.ι i)) ∧
    (∀ x : G.gluing.glueData.glued.carrier, ∃ (i : Fin 11)
      (y : (OriginalPencilSchemeChart i).carrier), G.gluing.glueData.ι i y = x) ∧
    (∀ i j, (G.intersections.iso i j).hom ≫ pullback.fst _ _ = originalPencilSchemeLeft i j ∧
      (G.intersections.iso i j).hom ≫ pullback.snd _ _ = originalPencilSchemeRight i j) ∧
    (∀ i, G.gluing.glueData.ι i ≫ G.parameter.parameter =
      originalPencilChartToParameterSpec i) ∧
    (∀ i, IsOpenImmersion (G.fiber.chartMap i) ∧
      IsPullback (pullback.fst (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ))
        (G.fiber.chartMap i) (G.gluing.glueData.ι i) (pullback.fst _ _)) ∧
    (∀ x : (OriginalPencilGlobalZeroFiber G.gluing G.parameter).carrier,
      ∃ (i : Fin 11) (y : (OriginalPencilChartZeroFiber i).carrier), G.fiber.chartMap i y = x) :=
  ⟨fun _ => inferInstance,
    originalPencilGlobalCompleteGate.gluing.glueData.ι_jointly_surjective,
    fun i j => ⟨originalPencilGlobalCompleteGate.intersections.fst_eq i j,
      originalPencilGlobalCompleteGate.intersections.snd_eq i j⟩,
    originalPencilGlobalCompleteGate.parameter.chart_parameter,
    fun i => ⟨originalPencilGlobalCompleteGate.fiber.chart_open i,
      originalPencilGlobalCompleteGate.fiber.cartesian i⟩,
    originalPencilGlobalCompleteGate.fiber.covers⟩

end
end E11Paper1

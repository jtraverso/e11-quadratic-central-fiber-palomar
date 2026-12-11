module

public import E11Paper1.E11DescendedCentralFiberRayProduct

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- Equality of closed-immersion kernels gives an isomorphism over the
original ambient scheme, not just an abstract source isomorphism. -/
def closedImmersionArrowIsoOfKernelEq {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : f.ker = g.ker) :
    Arrow.mk f ≅ Arrow.mk g := by
  let ℓ := IsClosedImmersion.lift g f h.symm.le
  letI : IsIso ℓ := IsClosedImmersion.isIso_of_ker_eq f g ℓ
    (IsClosedImmersion.lift_fac g f h.symm.le) h
  exact Arrow.isoMk (asIso ℓ) (Iso.refl _) (by
    change ℓ ≫ g = f ≫ 𝟙 Z
    exact (IsClosedImmersion.lift_fac g f h.symm.le).trans (Category.comp_id f).symm)

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

/-- Each existing root-covered chart maps into the actual descended model. -/
def e11UnitDescendedExceptionalRootChartMap (i : Fin 16) :
    e11UnitTwistedExceptionalChart u K φ i ⟶ e11UnitDescendedExceptionalModel K u φ :=
  e11UnitExceptionalChartDescentMap u K φ i ≫
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i

set_option backward.isDefEq.respectTransparency false in
theorem e11UnitDescendedExceptionalRootChartMap_etale (i : Fin 16) :
    Etale (e11UnitDescendedExceptionalRootChartMap K u φ i) := by
  letI : Etale (e11UnitExceptionalChartDescentMap u K φ i) :=
    MorphismProperty.of_isPullback (e11UnitExceptionalChartDescent_isPullback u K φ i).flip
      (quadraticUnitCoverMap_etale u)
  let j := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i
  have hj : Etale j := by
    letI : IsOpenImmersion j := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι_isOpenImmersion i
    infer_instance
  exact MorphismProperty.comp_mem (@Etale) (e11UnitExceptionalChartDescentMap u K φ i) j ‹_› hj

theorem e11UnitDescendedExceptionalRootCharts_cover :
    ∀ y : e11UnitDescendedExceptionalModel K u φ, ∃ i : Fin 16,
      ∃ x : e11UnitTwistedExceptionalChart u K φ i,
        e11UnitDescendedExceptionalRootChartMap K u φ i x = y := by
  letI : Surjective (e11UnitExceptionalGlobalDescentMap K u φ) :=
    (e11UnitExceptionalGlobalDescentMap_fpqc K u φ).1.1
  intro y
  obtain ⟨z, hz⟩ := (e11UnitExceptionalGlobalDescentMap K u φ).surjective y
  obtain ⟨i, x, hx⟩ := (e11UnitTwistedExceptionalOpenCover K u φ).exists_eq z
  refine ⟨i, x, ?_⟩
  rw [← hx] at hz
  change (e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    e11UnitExceptionalGlobalDescentMap K u φ) x = y at hz
  change Fin 16 at i
  exact (congrArg (fun m => m x) (e11UnitExceptionalGlobalDescentMap_chart K u φ i)).symm.trans hz

/-- Pulling the actual downstairs central fibre to a covering etale chart
gives precisely the pullback of the canonical squarefree coordinate boundary.
The isomorphism is an arrow isomorphism over the same covered chart. -/
def e11UnitDescendedExceptionalRootChartBoundaryArrowIso (i : Fin 16) :
    Arrow.mk (pullback.fst (e11UnitDescendedExceptionalRootChartMap K u φ i)
      (e11UnitDescendedExceptionalCentralFiberι K u φ)) ≅
    Arrow.mk (pullback.fst (e11UnitCoveredExceptionalChartToricMap K u φ i)
      (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i))) := by
  letI := e11UnitDescendedExceptionalCentralFiber_isClosedImmersion K u φ
  letI : IsClosedImmersion (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i)) := by
    unfold e11AffineChartBoundaryι
    exact unimodularAffineToricBoundary_isClosedImmersion K _ _
  apply closedImmersionArrowIsoOfKernelEq
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  let I := (e11UnitDescendedExceptionalCentralFiberι K u φ).ker
  let v := e11UnitTwistedExceptionalChartInclusion u K φ i
  let g := e11UnitExceptionalGlobalDescentMap K u φ
  exact (congrArg (fun m => I.comap m)
    (e11UnitExceptionalGlobalDescentMap_chart K u φ i).symm).trans <|
    (I.comap_comp v g).trans <|
    (congrArg (fun J => J.comap v) (e11UnitDescendedExceptionalCentralFiber_kernel_cover K u φ)).trans <|
    e11UnitCoveredExceptionalCentralFiber_kernel_chart_toric K u φ i

/-- Concrete etale coordinate-boundary atlas for the existing descended
exceptional model. This does not identify it with the whole manuscript pencil. -/
theorem e11UnitDescendedExceptional_etaleCoordinateBoundary
    [Etale (Spec.map (CommRingCat.ofHom φ))] :
    IsClosedImmersion (e11UnitDescendedExceptionalCentralFiberι K u φ) ∧
    (∀ i : Fin 16,
      Etale (e11UnitDescendedExceptionalRootChartMap K u φ i) ∧
      Etale (e11UnitCoveredExceptionalChartToricMap K u φ i) ∧
      Nonempty (Arrow.mk (pullback.fst (e11UnitDescendedExceptionalRootChartMap K u φ i)
        (e11UnitDescendedExceptionalCentralFiberι K u φ)) ≅
          Arrow.mk (pullback.fst (e11UnitCoveredExceptionalChartToricMap K u φ i)
            (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i))))) ∧
    (∀ y : e11UnitDescendedExceptionalModel K u φ, ∃ i : Fin 16,
      ∃ x : e11UnitTwistedExceptionalChart u K φ i,
        e11UnitDescendedExceptionalRootChartMap K u φ i x = y) := by
  exact ⟨e11UnitDescendedExceptionalCentralFiber_isClosedImmersion K u φ,
    (fun i => ⟨e11UnitDescendedExceptionalRootChartMap_etale K u φ i,
      e11UnitCoveredExceptionalChartToricMap_etale K u φ i,
      ⟨e11UnitDescendedExceptionalRootChartBoundaryArrowIso K u φ i⟩⟩),
    e11UnitDescendedExceptionalRootCharts_cover K u φ⟩

end
end E11Paper1

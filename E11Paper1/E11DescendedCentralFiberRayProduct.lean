module

public import E11Paper1.E11RayBoundaryProduct
public import E11Paper1.E11CoveredCentralFiberToricComparison

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

theorem e11UnitCoveredExceptionalCentralFiber_kernel_toric :
    (e11UnitCoveredExceptionalCentralFiberι K u φ).ker =
    (e11ExceptionalCentralFiberι K).ker.comap (e11UnitTwistedExceptionalProjection K φ u) := by
  letI := e11ExceptionalCentralFiber_isClosedImmersion K
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso (e11UnitCoveredExceptionalCentralFiberToricIso K u φ).hom,
    e11UnitCoveredExceptionalCentralFiberToricIso_hom_fst]

theorem e11UnitCoveredExceptionalCentralFiber_kernel_chart_toric (i : Fin 16) :
    (e11UnitCoveredExceptionalCentralFiberι K u φ).ker.comap
      (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    (e11AffineChartBoundaryIdealSheaf K (e11ExceptionalChartIndex i)).comap
      (e11UnitCoveredExceptionalChartToricMap K u φ i) := by
  rw [e11UnitCoveredExceptionalCentralFiber_kernel_toric,
    ← Scheme.IdealSheafData.comap_comp]
  change (e11ExceptionalCentralFiberι K).ker.comap
    (e11UnitTwistedExceptionalChartInclusion u K φ i ≫ CategoryTheory.Limits.pullback.fst _ _) = _
  rw [e11UnitTwistedExceptionalChartInclusion_fst]
  exact (Scheme.IdealSheafData.comap_comp (e11ExceptionalCentralFiberι K).ker
    (e11UnitCoveredExceptionalChartToricMap K u φ i) ((e11ExceptionalSchemeGlueData K).ι i)).trans
    (congrArg (fun I => I.comap (e11UnitCoveredExceptionalChartToricMap K u φ i))
      (e11ExceptionalCentralFiber_kernel_chart K i))

/-- Product decomposition for the literal upstairs zero fibre of s. The
proved comparison retains its projection and the unit-scaled parameter. -/
theorem e11UnitCoveredExceptionalCentralFiber_kernel_eq_rayProduct :
    (e11UnitCoveredExceptionalCentralFiberι K u φ).ker =
      ∏ r ∈ e11ExceptionalRayLabels, e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r := by
  apply idealSheaf_eq_of_comap_openCover (e11UnitTwistedExceptionalOpenCover K u φ)
    (fun i => e11UnitTwistedExceptionalChart_isAffine u K φ i)
  intro i
  change Fin 16 at i
  change (e11UnitCoveredExceptionalCentralFiberι K u φ).ker.comap
      (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    (∏ r ∈ e11ExceptionalRayLabels, e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitTwistedExceptionalChartInclusion u K φ i)
  let v := e11UnitTwistedExceptionalChartInclusion u K φ i
  let p := e11UnitCoveredExceptionalChartToricMap K u φ i
  let J := e11UnitCoveredGlobalRayComponentIdealSheaf K u φ
  have hv := @idealSheaf_comap_finset_prod_of_isOpenImmersion _ _ RefinedRay v
    (e11UnitTwistedExceptionalChartInclusion_isOpenImmersion u K φ i)
    e11ExceptionalRayLabels J
  exact (e11UnitCoveredExceptionalCentralFiber_kernel_chart_toric K u φ i).trans <|
    (congrArg (fun I => I.comap p)
      (e11ExceptionalChartBoundaryIdealSheaf_eq_rayProduct K i)).trans <|
    (specIdealSheafOfIdeal_finset_prod_comap_affine p e11ExceptionalRayLabels
      (e11AffineChartRayComponentIdeal K (e11ExceptionalChartIndex i))).trans <|
    (Finset.prod_congr rfl (fun r _ =>
      (e11UnitCoveredGlobalRayComponentIdealSheaf_chart_toric K u φ r i).symm)).trans hv.symm

variable [Invertible (2 : B)]

theorem e11UnitDescendedExceptionalCentralFiber_kernel_cover :
    (e11UnitDescendedExceptionalCentralFiberι K u φ).ker.comap
      (e11UnitExceptionalGlobalDescentMap K u φ) =
    (e11UnitCoveredExceptionalCentralFiberι K u φ).ker := by
  letI := e11UnitDescendedExceptionalCentralFiber_isClosedImmersion K u φ
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso
      (e11UnitExceptionalCentralFiberDescent_isPullback K u φ).flip.isoPullback.hom,
    (e11UnitExceptionalCentralFiberDescent_isPullback K u φ).flip.isoPullback_hom_fst]

/-- Scheme-theoretic product decomposition on the existing descended
model. Faithful ideal-sheaf pullback supplies the reverse equality; no
reducedness or decomposition outcome is assumed. -/
theorem e11UnitDescendedExceptionalCentralFiber_kernel_eq_rayProduct :
    (e11UnitDescendedExceptionalCentralFiberι K u φ).ker =
      ∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r := by
  apply idealSheaf_eq_of_comap_openCover
    (e11UnitDescendedExceptionalSchemeGlueData K u φ).openCover
    (fun i => by
      change IsAffine (e11UnitDescendedExceptionalChart u K φ i)
      unfold e11UnitDescendedExceptionalChart
      infer_instance)
  intro i
  change Fin 16 at i
  letI := e11UnitTwistedExceptionalChart_isAffine u K φ i
  apply quadraticAffineSchemeIdealSheafDescent_comap_injective u
    (e11UnitTwistedExceptionalChartCoverProjection u K φ i)
    (e11UnitTwistedExceptionalChartDeckIso u K φ i)
    (e11UnitTwistedExceptionalChartDeck_sq u K φ i)
    (e11UnitTwistedExceptionalChartDeck_over_cover u K φ i)
  change ((e11UnitDescendedExceptionalCentralFiberι K u φ).ker.comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)).comap
        (e11UnitExceptionalChartDescentMap u K φ i) =
    ((∏ r ∈ e11ExceptionalRayLabels, e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)).comap
        (e11UnitExceptionalChartDescentMap u K φ i)
  let I := (e11UnitDescendedExceptionalCentralFiberι K u φ).ker
  let v := e11UnitTwistedExceptionalChartInclusion u K φ i
  let g := e11UnitExceptionalGlobalDescentMap K u φ
  let d := e11UnitExceptionalChartDescentMap u K φ i
  let j := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i
  have hv : v ≫ g = d ≫ j := e11UnitExceptionalGlobalDescentMap_chart K u φ i
  have hI : (I.comap j).comap d = (I.comap g).comap v :=
    ((I.comap_comp d j).symm.trans (congrArg (fun m => I.comap m) hv.symm)).trans
      (I.comap_comp v g)
  change (I.comap j).comap d = _
  rw [hI]
  dsimp only [I, g, v]
  rw [e11UnitDescendedExceptionalCentralFiber_kernel_cover,
    e11UnitCoveredExceptionalCentralFiber_kernel_eq_rayProduct]
  let U := e11UnitCoveredGlobalRayComponentIdealSheaf K u φ
  let D := e11UnitDescendedGlobalRayComponentIdealSheaf K u φ
  let A := e11UnitDescendedChartRayComponentIdeal K u φ i
  let L := e11UnitCoveredChartRayComponentIdealSheaf K u φ i
  let S := e11ExceptionalRayLabels
  have h₁ := @idealSheaf_comap_finset_prod_of_isOpenImmersion _ _ RefinedRay v
    (e11UnitTwistedExceptionalChartInclusion_isOpenImmersion u K φ i) S U
  have h₂ := @idealSheaf_comap_finset_prod_of_isOpenImmersion _ _ RefinedRay j
    ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι_isOpenImmersion i) S D
  have hU : (∏ r ∈ S, U r).comap v = ∏ r ∈ S, L r :=
    h₁.trans (Finset.prod_congr rfl (fun r _ =>
      e11UnitCoveredGlobalRayComponentIdealSheaf_chart K u φ r i))
  have hD : (∏ r ∈ S, D r).comap j = ∏ r ∈ S, specIdealSheafOfIdeal (A r) :=
    h₂.trans (Finset.prod_congr rfl (fun r _ =>
      e11UnitDescendedGlobalRayComponentIdealSheaf_chart K u φ r i))
  have hA : (∏ r ∈ S, specIdealSheafOfIdeal (A r)).comap d = ∏ r ∈ S, L r :=
    (specIdealSheafOfIdeal_finset_prod_comap_affine d S A).trans
      (Finset.prod_congr rfl (fun r _ => e11UnitDescendedChartRayComponentIdealSheaf_cover K u φ i r))
  exact hU.trans (hA.symm.trans (congrArg (fun J => J.comap d) hD.symm))

end
end E11Paper1

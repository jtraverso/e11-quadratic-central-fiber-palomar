module

public import E11Paper1.E11CoveredGlobalRayComponentIdeals
public import E11Paper1.QuadraticAffineIdealSheafDescentInjectivity

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

def e11UnitDescendedChartRayComponentIdeal (i : Fin 16) (r : RefinedRay) :
    Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) :=
  Ideal.comap (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
    (e11UnitCoveredChartRayComponentIdeal K u φ i r)

def e11UnitDescendedChartRayComponentIdealSheaf (i : Fin 16) (r : RefinedRay) :
    (e11UnitDescendedExceptionalChart u K φ i).IdealSheafData :=
  specIdealSheafOfIdeal (e11UnitDescendedChartRayComponentIdeal K u φ i r)

theorem e11UnitDescendedChartRayComponentIdeal_present (i : Fin 16) (k : Fin 4) :
    e11UnitDescendedChartRayComponentIdeal K u φ i
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k) =
    e11UnitDescendedExceptionalCoordinateComponentIdeal K u φ i k := by
  unfold e11UnitDescendedChartRayComponentIdeal
  rw [e11UnitCoveredChartRayComponentIdeal_present]
  rfl

theorem e11UnitDescendedChartRayComponentIdeal_absent (i : Fin 16) (r : RefinedRay)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    e11UnitDescendedChartRayComponentIdeal K u φ i r = ⊤ := by
  unfold e11UnitDescendedChartRayComponentIdeal
  rw [e11UnitCoveredChartRayComponentIdeal_absent K u φ i r hr, Ideal.comap_top]

variable [Invertible (2 : B)]

theorem e11UnitDescendedChartRayComponentIdeal_effective (i : Fin 16) (r : RefinedRay) :
    Ideal.map (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))).subtype
      (e11UnitDescendedChartRayComponentIdeal K u φ i r) =
    e11UnitCoveredChartRayComponentIdeal K u φ i r := by
  by_cases hr : r ∈ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    rw [e11UnitDescendedChartRayComponentIdeal_present, e11UnitCoveredChartRayComponentIdeal_present]
    exact e11UnitDescendedExceptionalCoordinateComponentIdeal_effective K u φ i k
  · rw [e11UnitDescendedChartRayComponentIdeal_absent K u φ i r hr,
      e11UnitCoveredChartRayComponentIdeal_absent K u φ i r hr, Ideal.map_top]

theorem e11UnitDescendedChartRayComponentIdealSheaf_cover (i : Fin 16) (r : RefinedRay) :
    (e11UnitDescendedChartRayComponentIdealSheaf K u φ i r).comap
      (e11UnitExceptionalChartDescentMap u K φ i) =
    e11UnitCoveredChartRayComponentIdealSheaf K u φ i r := by
  unfold e11UnitDescendedChartRayComponentIdealSheaf e11UnitExceptionalChartDescentMap
    quadraticAffineSchemeDescentMap
  erw [Scheme.IdealSheafData.comap_comp, specIdealSheafOfIdeal_comap_specMap_any,
    e11UnitDescendedChartRayComponentIdeal_effective]
  rfl

/-- Compatibility on the ACTUAL descended overlaps, proved by faithful ideal
sheaf pullback and the already globally glued covered ray ideals. -/
theorem e11UnitDescendedChartRayComponentIdealSheaf_overlapCompatible
    (r : RefinedRay) (i j : Fin 16) :
    (e11UnitDescendedChartRayComponentIdealSheaf K u φ i r).comap
      (e11UnitDescendedExceptionalOverlapInclusion K u φ i j) =
    (e11UnitDescendedChartRayComponentIdealSheaf K u φ j r).comap
      ((e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ j i) := by
  apply quadraticAffineSchemeIdealSheafDescent_comap_injective u
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
  change ((e11UnitDescendedChartRayComponentIdealSheaf K u φ i r).comap
      (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)).comap
        (e11UnitExceptionalOverlapDescentMap K u φ i j) =
    ((e11UnitDescendedChartRayComponentIdealSheaf K u φ j r).comap
      ((e11UnitDescendedExceptionalOverlapSwapIso K u φ i j).hom ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ j i)).comap
          (e11UnitExceptionalOverlapDescentMap K u φ i j)
  simp only [← Scheme.IdealSheafData.comap_comp,
    e11UnitDescendedExceptionalOverlapInclusion_factor,
    e11UnitDescendedExceptionalOverlapSwap_factor_assoc]
  simp only [Scheme.IdealSheafData.comap_comp, e11UnitDescendedChartRayComponentIdealSheaf_cover]
  rw [← e11UnitCoveredGlobalRayComponentIdealSheaf_chart,
    ← e11UnitCoveredGlobalRayComponentIdealSheaf_chart]
  simp only [← Scheme.IdealSheafData.comap_comp]
  change (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
    (e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j) =
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitTwistedExceptionalOverlapSwap K u φ i j ≫
        e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ j i)
  rw [e11UnitTwistedExceptionalOverlapSwap_global]

/-- Global component ideal on the existing descended model, with an intrinsic
ray label. No new ambient scheme or assumed transition data is introduced. -/
def e11UnitDescendedGlobalRayComponentIdealSheaf (r : RefinedRay) :
    (e11UnitDescendedExceptionalModel K u φ).IdealSheafData :=
  ⨅ i : Fin 16, (e11UnitDescendedChartRayComponentIdealSheaf K u φ i r).map
    ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)

theorem e11UnitDescendedGlobalRayComponentIdealSheaf_chart (r : RefinedRay) (i : Fin 16) :
    (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
    e11UnitDescendedChartRayComponentIdealSheaf K u φ i r := by
  letI : Finite (e11UnitDescendedExceptionalSchemeGlueData K u φ).J := inferInstanceAs (Finite (Fin 16))
  exact (idealSheaf_finiteDescent_chart_eq (e11UnitDescendedExceptionalSchemeGlueData K u φ)
    (e11UnitDescendedChartRayComponentIdealSheaf K u φ · r)
    (e11UnitDescendedChartRayComponentIdealSheaf_overlapCompatible K u φ r)
    (fun j => schemeGlueData_ι_quasiCompact_of_affine_overlaps
      (e11UnitDescendedExceptionalSchemeGlueData K u φ)
      (fun j => by
        change IsAffine (e11UnitDescendedExceptionalChart u K φ j)
        unfold e11UnitDescendedExceptionalChart
        infer_instance)
      (fun j k => by
        change IsAffine (e11UnitDescendedExceptionalOverlap K u φ j k)
        unfold e11UnitDescendedExceptionalOverlap
        infer_instance) j) i).symm

theorem e11UnitDescendedGlobalRayComponentIdealSheaf_cover (r : RefinedRay) :
    (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitExceptionalGlobalDescentMap K u φ) =
    e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r := by
  apply idealSheaf_eq_of_comap_openCover (e11UnitTwistedExceptionalOpenCover K u φ)
    (fun i => e11UnitTwistedExceptionalChart_isAffine u K φ i)
  intro i
  change Fin 16 at i
  change ((e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).comap
      (e11UnitExceptionalGlobalDescentMap K u φ)).comap (e11UnitTwistedExceptionalChartInclusion u K φ i) =
    (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ r).comap (e11UnitTwistedExceptionalChartInclusion u K φ i)
  erw [← Scheme.IdealSheafData.comap_comp, e11UnitExceptionalGlobalDescentMap_chart K u φ i,
    Scheme.IdealSheafData.comap_comp, e11UnitDescendedGlobalRayComponentIdealSheaf_chart,
    e11UnitDescendedChartRayComponentIdealSheaf_cover, e11UnitCoveredGlobalRayComponentIdealSheaf_chart]

/-- Faithful pullback on all ideal sheaves of the actual descended model,
not just the ray ideals. The proof uses the existing sixteen affine charts. -/
theorem e11UnitExceptionalGlobalDescentMap_idealSheaf_comap_injective :
    Function.Injective (fun I : (e11UnitDescendedExceptionalModel K u φ).IdealSheafData =>
      I.comap (e11UnitExceptionalGlobalDescentMap K u φ)) := by
  intro I J h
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
  let v := e11UnitTwistedExceptionalChartInclusion u K φ i
  let g := e11UnitExceptionalGlobalDescentMap K u φ
  let d := e11UnitExceptionalChartDescentMap u K φ i
  let j := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i
  have hv : v ≫ g = d ≫ j := e11UnitExceptionalGlobalDescentMap_chart K u φ i
  have restrict (H : (e11UnitDescendedExceptionalModel K u φ).IdealSheafData) :
      (H.comap g).comap v = (H.comap j).comap d :=
    ((H.comap_comp v g).symm.trans (congrArg (fun m => H.comap m) hv)).trans
      (H.comap_comp d j)
  have hc : (I.comap g).comap v = (J.comap g).comap v :=
    congrArg (fun H : (e11UnitTwistedExceptionalModel K φ u).IdealSheafData => H.comap v) h
  exact (restrict I).symm.trans (hc.trans (restrict J))

end
end E11Paper1

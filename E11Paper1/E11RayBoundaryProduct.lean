module

public import E11Paper1.IdealSheafFiniteProducts
public import E11Paper1.E11CoordinateStratumCentralFiber

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- Exactly the global ray labels occurring in the actual exceptional atlas. -/
def e11ExceptionalRayLabels : Finset RefinedRay :=
  Finset.univ.biUnion (fun i : Fin 16 =>
    globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)))

theorem e11ExceptionalRayLabels_mem (i : Fin 16) (k : Fin 4) :
    e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k ∈ e11ExceptionalRayLabels := by
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

theorem e11AffineChartRayComponentIdeal_product (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (S : Finset RefinedRay)
    (hS : globalRefinedCellVertices (e11AffineChartGlobalCell i) ⊆ S) :
    (∏ r ∈ S, e11AffineChartRayComponentIdeal R i r) =
    unimodularAffineToricBoundaryIdeal R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) := by
  have hprod := Finset.prod_subset (f := e11AffineChartRayComponentIdeal R i) hS
    (fun r _ hr => by
      simpa only [Ideal.one_eq_top] using e11AffineChartRayComponentIdeal_absent R i r hr)
  rw [← hprod]
  change (∏ r ∈ Finset.univ.image (e11AffineChartGlobalCell i),
    e11AffineChartRayComponentIdeal R i r) = _
  rw [Finset.prod_image (fun k _ l _ h => e11AffineChartGlobalCell_injective i h)]
  simp only [e11AffineChartRayComponentIdeal_present, e11AffineChartCoordinateComponentIdeal]
  rw [← ideal_span_singleton_finset_prod, ← e11AffineChartBoundaryElement_eq_coordinateProduct]
  rfl

theorem e11ExceptionalChartRayComponentIdeal_product (R : Type) [CommRing R] (i : Fin 16) :
    (∏ r ∈ e11ExceptionalRayLabels,
      e11AffineChartRayComponentIdeal R (e11ExceptionalChartIndex i) r) =
    unimodularAffineToricBoundaryIdeal R (e11AffineChartMatrix (e11ExceptionalChartIndex i))
      (e11AffineChartMatrix_det_isUnit (e11ExceptionalChartIndex i)) := by
  apply e11AffineChartRayComponentIdeal_product
  intro r hr
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
  exact e11ExceptionalRayLabels_mem i k

theorem e11ExceptionalCentralFiber_kernel_chart (R : Type) [CommRing R] (i : Fin 16) :
    (e11ExceptionalCentralFiberι R).ker.comap ((e11ExceptionalSchemeGlueData R).ι i) =
      e11AffineChartBoundaryIdealSheaf R (e11ExceptionalChartIndex i) := by
  letI := e11ExceptionalCentralFiber_isClosedImmersion R
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← e11ExceptionalCentralFiberChartIso_hom_fst R i]
  letI := (e11ExceptionalCentralFiberChartIso R i).isIso_hom
  erw [Scheme.Hom.ker_comp_of_isIso]
  letI : IsClosedImmersion (e11AffineChartBoundaryι R (e11ExceptionalChartIndex i)) := by
    unfold e11AffineChartBoundaryι
    exact unimodularAffineToricBoundary_isClosedImmersion R _ _
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion
    (e11AffineChartBoundaryι R (e11ExceptionalChartIndex i)) (𝟙 _)).trans
    (Scheme.IdealSheafData.comap_id _)

theorem e11ExceptionalChartBoundaryIdealSheaf_eq_rayProduct (R : Type) [CommRing R] (i : Fin 16) :
    e11AffineChartBoundaryIdealSheaf R (e11ExceptionalChartIndex i) =
      ∏ r ∈ e11ExceptionalRayLabels,
        e11AffineChartRayComponentIdealSheaf R (e11ExceptionalChartIndex i) r := by
  simp only [e11AffineChartRayComponentIdealSheaf]
  rw [← specIdealSheafOfIdeal_finset_prod, e11ExceptionalChartRayComponentIdeal_product]
  exact specQuotientKer_eq_specIdealSheafOfIdeal _

/-- The actual universal exceptional central-fibre ideal is the product of
the individual globally glued ray ideals, with multiplicities retained. -/
theorem e11ExceptionalCentralFiber_kernel_eq_rayProduct (R : Type) [CommRing R] :
    (e11ExceptionalCentralFiberι R).ker =
      ∏ r ∈ e11ExceptionalRayLabels, e11ExceptionalGlobalRayComponentIdealSheaf R r := by
  apply idealSheaf_eq_of_comap_openCover (e11ExceptionalSchemeGlueData R).openCover
    (fun i => inferInstanceAs (IsAffine (e11AffineChart R (e11ExceptionalChartIndex i))))
  intro i
  change (e11ExceptionalCentralFiberι R).ker.comap ((e11ExceptionalSchemeGlueData R).ι i) =
    (∏ r ∈ e11ExceptionalRayLabels, e11ExceptionalGlobalRayComponentIdealSheaf R r).comap
      ((e11ExceptionalSchemeGlueData R).ι i)
  change Fin 16 at i
  let f := (e11ExceptionalSchemeGlueData R).ι i
  let J := e11ExceptionalGlobalRayComponentIdealSheaf R
  have h := @idealSheaf_comap_finset_prod_of_isOpenImmersion _ _ RefinedRay f
    ((e11ExceptionalSchemeGlueData R).ι_isOpenImmersion i) e11ExceptionalRayLabels J
  exact (e11ExceptionalCentralFiber_kernel_chart R i).trans <|
    (e11ExceptionalChartBoundaryIdealSheaf_eq_rayProduct R i).trans <|
    (Finset.prod_congr rfl (fun r _ =>
      (e11ExceptionalGlobalRayComponentIdealSheaf_chart R r i).symm)).trans h.symm

end
end E11Paper1

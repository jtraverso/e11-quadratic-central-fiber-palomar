module

public import E11Paper1.E11ActualCentralFiberBranchLabels

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- The support of the actual affine ideal sheaf is its usual zero locus. -/
theorem specIdealSheafOfIdeal_support {A : Type} [CommRing A] (I : Ideal A) :
    ((specIdealSheafOfIdeal I).support : Set (Spec (CommRingCat.of A))) =
      PrimeSpectrum.zeroLocus I := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← specQuotientKer_eq_specIdealSheafOfIdeal, Scheme.Hom.support_ker]
  change closure (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, (PrimeSpectrum.isClosed_zeroLocus _).closure_eq]

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

/-- The chart quotient comparison retains the original ambient map. -/
theorem e11UnitDescendedCentralFiberChartQuotientIso_hom_fst (i : Fin 16) :
    (e11UnitDescendedCentralFiberChartQuotientIso K u φ i).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))) =
      pullback.fst ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
        (e11UnitDescendedExceptionalCentralFiberι K u φ) := by
  have h := (e11UnitDescendedCentralFiberChartQuotientArrowIso K u φ i).hom.w
  change _ = _ ≫ 𝟙 _ at h
  exact h.trans (Category.comp_id _)

/-- Restriction of a GLOBAL ray support to a literal fibre chart, expressed
through the proved quotient comparison. This is the overlap-compatible
support, not a newly chosen coordinate label. -/
theorem e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff
    (i : Fin 16)
    (x : (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).X i)
    (r : RefinedRay) :
    e11UnitDescendedExceptionalCentralFiberι K u φ
        ((e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i x) ∈
      (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support ↔
    e11UnitDescendedChartRayComponentIdeal K u φ i r ≤
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))
          ((e11UnitDescendedCentralFiberChartQuotientIso K u φ i).hom x).asIdeal := by
  have hmap :
      (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i ≫
          e11UnitDescendedExceptionalCentralFiberι K u φ =
        (e11UnitDescendedCentralFiberChartQuotientIso K u φ i).hom ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))) ≫
          (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i := by
    exact pullback.condition.symm.trans <|
      (congrArg (· ≫ (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
        (e11UnitDescendedCentralFiberChartQuotientIso_hom_fst K u φ i).symm).trans <|
      Category.assoc _ _ _
  erw [← Scheme.Hom.comp_apply, hmap, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})))
        ((e11UnitDescendedCentralFiberChartQuotientIso K u φ i).hom x) ∈
    (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support.preimage
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i).continuous ↔ _
  erw [← Scheme.IdealSheafData.support_comap,
    e11UnitDescendedGlobalRayComponentIdealSheaf_chart K u φ r i]
  change _ ∈ ((specIdealSheafOfIdeal
    (e11UnitDescendedChartRayComponentIdeal K u φ i r)).support : Set
      (Spec (CommRingCat.of (quadraticFixedSubring
        (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i)))))) ↔ _
  rw [specIdealSheafOfIdeal_support]
  rfl

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- At a generic point of a quotient branch, precisely one ray ideal
vanishes. Minimal-prime classification alone would not state this support
criterion, which is needed for global gluing. -/
theorem e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_support
    (i : Fin 16) (q : Ideal (e11UnitDescendedChartCentralFiberRing K u φ i))
    (hq : q ∈ minimalPrimes (e11UnitDescendedChartCentralFiberRing K u φ i)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      e11UnitDescendedChartRayComponentIdeal K u φ i r ≤
        Ideal.comap (Ideal.Quotient.mk
          (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})) q := by
  obtain ⟨r, ⟨hr, hpr⟩, _⟩ :=
    e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_ray K u φ i q hq
  refine ⟨r, ⟨hr, hpr.1.2⟩, ?_⟩
  intro s hs
  by_contra hsr
  apply e11UnitDescendedChartRayBranch_avoids_other_ray K u φ i _ r s (Ne.symm hsr) hpr
  exact hs.2 (by
    rw [e11UnitDescendedChartRayComponentIdeal_span]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Every generic point of an ACTUAL global fibre component belongs to the
support of exactly one global ray. Choosing a chart is only a proof step;
the resulting assertion and its uniqueness are intrinsic to the glued fibre. -/
theorem e11UnitDescendedExceptionalCentralFiber_genericPoint_unique_ray
    (x : e11UnitDescendedExceptionalCentralFiber K u φ)
    (hx : closure {x} ∈ irreducibleComponents
      (e11UnitDescendedExceptionalCentralFiber K u φ)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      e11UnitDescendedExceptionalCentralFiberι K u φ x ∈
        (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support := by
  obtain ⟨i, y, rfl⟩ := (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).exists_eq x
  let e := e11UnitDescendedCentralFiberChartQuotientIso K u φ i
  have hy : closure {y} ∈ irreducibleComponents
      ((e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).X i) := by
    rw [((e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i).isOpenEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    exact preimage_mem_irreducibleComponents hx
      ((e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i).isOpenEmbedding
      ⟨_, subset_closure rfl, y, rfl⟩
  have he : e.inv (e.hom y) = y := (Scheme.homeoOfIso e).symm_apply_apply y
  have hq : (e.hom y).asIdeal ∈
      minimalPrimes (e11UnitDescendedChartCentralFiberRing K u φ i) := by
    erw [← PrimeSpectrum.vanishingIdeal_singleton,
      PrimeSpectrum.vanishingIdeal_mem_minimalPrimes]
    erw [e.inv.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, he]
    exact preimage_mem_irreducibleComponents hy e.inv.isOpenEmbedding
      ⟨y, subset_closure rfl, e.hom y, he⟩
  refine (existsUnique_congr (fun r => and_congr_right (fun _ =>
    e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ i y r))).mpr ?_
  exact e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_support K u φ i _ hq

/-- GLOBAL branch-to-ray correspondence on genuine topological irreducible
components. Several components may carry the same label; this theorem does
not assert they are disjoint or that every label occurs after specialization. -/
theorem e11UnitDescendedExceptionalCentralFiber_component_unique_ray
    (C : irreducibleComponents (e11UnitDescendedExceptionalCentralFiber K u φ)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
        e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
          (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support := by
  have hg := C.property.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents C.1 C.2)
  have hx : closure {C.property.1.genericPoint} ∈ irreducibleComponents
      (e11UnitDescendedExceptionalCentralFiber K u φ) := by
    rw [hg.def]
    exact C.2
  have h := e11UnitDescendedExceptionalCentralFiber_genericPoint_unique_ray K u φ _ hx
  have hs (r : RefinedRay) :
      C.property.1.genericPoint ∈ e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
          (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support ↔
        (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
          e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
            (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support :=
    hg.mem_closed_set_iff
      ((e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support.isClosed.preimage
        (e11UnitDescendedExceptionalCentralFiberι K u φ).continuous)
  change ∃! r, r ∈ e11ExceptionalRayLabels ∧
    C.property.1.genericPoint ∈ e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
      (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support at h
  simpa only [hs] using h

/-- Labels computed on different actual charts agree whenever they
represent the same global generic point. The hypothesis retains equality
under the REAL fibre inclusions; chart indices are not identified by hand. -/
theorem e11UnitDescendedExceptionalCentralFiber_chart_labels_agree
    (i j : Fin 16)
    (x : (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).X i)
    (y : (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).X j)
    (hxy : (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i x =
      (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f j y)
    (hx : closure {(e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i x} ∈
      irreducibleComponents (e11UnitDescendedExceptionalCentralFiber K u φ))
    (r s : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels) (hs : s ∈ e11ExceptionalRayLabels)
    (hri : e11UnitDescendedChartRayComponentIdeal K u φ i r ≤
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))
          ((e11UnitDescendedCentralFiberChartQuotientIso K u φ i).hom x).asIdeal)
    (hsj : e11UnitDescendedChartRayComponentIdeal K u φ j s ≤
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ j}))
          ((e11UnitDescendedCentralFiberChartQuotientIso K u φ j).hom y).asIdeal) :
    r = s := by
  obtain ⟨t, _, ht⟩ :=
    e11UnitDescendedExceptionalCentralFiber_genericPoint_unique_ray K u φ _ hx
  have hxr := (e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ i x r).mpr hri
  have hys := (e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ j y s).mpr hsj
  rw [← hxy] at hys
  exact (ht r ⟨hr, hxr⟩).trans (ht s ⟨hs, hys⟩).symm

end
end E11Paper1

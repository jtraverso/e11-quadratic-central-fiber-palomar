module

public import E11Paper1.E11GlobalCentralFiberBranchLabels

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- A genuine component of an open chart extends to a genuine component
of the whole space, not merely to an irreducible closed subset. -/
theorem closure_image_mem_irreducibleComponents_of_isOpenEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsOpenEmbedding f) (C : Set Y)
    (hC : C ∈ irreducibleComponents Y) :
    closure (f '' C) ∈ irreducibleComponents X := by
  refine ⟨(hC.1.image f hf.continuous.continuousOn).closure, ?_⟩
  intro Z hZ hCZ
  obtain ⟨y, hy⟩ := hC.1.1
  have hmeet : (Z ∩ Set.range f).Nonempty :=
    ⟨f y, hCZ (subset_closure ⟨y, hy, rfl⟩), y, rfl⟩
  have hpre : f ⁻¹' Z ⊆ C :=
    hC.2 (hZ.preimage hf hmeet) (fun y hy => hCZ (subset_closure ⟨y, hy, rfl⟩))
  have himage : Z ∩ Set.range f ⊆ f '' C := by
    rintro _ ⟨hz, y, rfl⟩
    exact ⟨y, hpre hz, rfl⟩
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2
    hf.isOpen_range hmeet).trans (closure_mono himage)

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
  [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- There are no stray pieces of a labelled support: EVERY actual fibre
point on a ray lies on a global irreducible component carrying that ray.
This is the converse missing from unique labelling alone. -/
theorem e11UnitDescendedExceptionalCentralFiber_rayPoint_on_component
    (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (x : e11UnitDescendedExceptionalCentralFiber K u φ)
    (hx : e11UnitDescendedExceptionalCentralFiberι K u φ x ∈
      (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support) :
    ∃ C : irreducibleComponents (e11UnitDescendedExceptionalCentralFiber K u φ),
      x ∈ (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ∧
        (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
          e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
            (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support := by
  obtain ⟨i, y, rfl⟩ := (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).exists_eq x
  let e := e11UnitDescendedCentralFiberChartQuotientIso K u φ i
  let q : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing K u φ i) := e.hom y
  let κ := Ideal.Quotient.mk
    (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})
  have hIq : e11UnitDescendedChartRayComponentIdeal K u φ i r ≤ Ideal.comap κ q.asIdeal :=
    (e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ i y r).mp hx
  letI : (Ideal.comap κ q.asIdeal).IsPrime := q.isPrime.comap κ
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hIq
  have hcentral : p ∈ (Ideal.span
      {e11UnitDescendedChartCentralFiberGenerator K u φ i}).minimalPrimes := by
    erw [e11UnitDescendedChartRayComponentIdeal_span] at hp
    exact mem_minimalPrimes_span_prod_of_mem_factor e11ExceptionalRayLabels
      (e11UnitDescendedChartRayComponentGenerator K u φ i)
      (e11UnitDescendedChartRayGenerator_regular_mod_other K u φ i) p r hr hp
  rw [Ideal.minimalPrimes_eq_comap] at hcentral
  obtain ⟨pQ, hpQ, hpQp⟩ := hcentral
  let z : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing K u φ i) :=
    ⟨pQ, hpQ.1.1⟩
  have hCq : closure {z} ∈ irreducibleComponents
      (PrimeSpectrum (e11UnitDescendedChartCentralFiberRing K u φ i)) := by
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, PrimeSpectrum.vanishingIdeal_singleton]
    exact hpQ
  have hzq : z ≤ q := by
    change pQ ≤ q.asIdeal
    apply (Ideal.comap_le_comap_iff_of_surjective κ Ideal.Quotient.mk_surjective _ _).mp
    rw [hpQp]
    exact hpq
  have he : e.hom (e.inv z) = z := (Scheme.homeoOfIso e).apply_symm_apply z
  have hClocal : closure {e.inv z} ∈ irreducibleComponents
      ((e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).X i) := by
    rw [e.hom.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, he]
    exact preimage_mem_irreducibleComponents hCq e.hom.isOpenEmbedding
      ⟨z, subset_closure rfl, e.inv z, he⟩
  have hylocal : y ∈ closure {e.inv z} := by
    rw [e.hom.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, he]
    exact (PrimeSpectrum.le_iff_mem_closure z q).mp hzq
  let f := (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i
  have hCglobal := closure_image_mem_irreducibleComponents_of_isOpenEmbedding
    f.isOpenEmbedding _ hClocal
  erw [closure_image_closure f.continuous, Set.image_singleton] at hCglobal
  refine ⟨⟨closure {f (e.inv z)}, hCglobal⟩, ?_, ?_⟩
  · have h : f y ∈ closure (f '' closure {e.inv z}) :=
      subset_closure ⟨y, hylocal, rfl⟩
    erw [closure_image_closure f.continuous, Set.image_singleton] at h
    exact h
  · apply closure_minimal
    · apply Set.singleton_subset_iff.mpr
      apply (e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ i (e.inv z) r).mpr
      rw [he, hpQp]
      exact hp.1.2
    · exact (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support.isClosed.preimage
        (e11UnitDescendedExceptionalCentralFiberι K u φ).continuous

/-- Exact set-theoretic decomposition of each labelled ray support into
the genuine GLOBAL fibre components it contains. Together with unique
labelling, this gives a complete one-to-many grouping, not a bijection
between ray labels and individual irreducible components. -/
theorem e11UnitDescendedExceptionalCentralFiber_mem_raySupport_iff_component
    (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (x : e11UnitDescendedExceptionalCentralFiber K u φ) :
    e11UnitDescendedExceptionalCentralFiberι K u φ x ∈
        (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support ↔
      ∃ C : irreducibleComponents (e11UnitDescendedExceptionalCentralFiber K u φ),
        x ∈ (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ∧
          (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
            e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
              (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support := by
  constructor
  · exact e11UnitDescendedExceptionalCentralFiber_rayPoint_on_component K u φ r hr x
  · rintro ⟨C, hxC, hCr⟩
    exact hCr hxC

end
end E11Paper1

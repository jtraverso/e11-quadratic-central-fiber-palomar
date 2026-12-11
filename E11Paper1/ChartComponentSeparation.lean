module

public import E11Paper1.ComponentSeparation

@[expose] public section

/-!
# Irreducible components through a cover by principal affine charts

A space covered by open embeddings of spectra `Spec (A_i ⧸ (g_i))`, with a closed
set `Z` whose trace on each chart is cut out by an ideal `I_i` that is either the
unit ideal or a minimal prime over `(g_i)`, and whose localized quotients are
domains: then distinct irreducible components inside `Z` are disjoint, and `Z` is
the union of the irreducible components it contains. The components here are the
genuine irreducible components of the space.
-/

namespace E11Paper1

open Topology Set

/-- The closure of the image of an irreducible component of an open subspace
is an irreducible component. -/
theorem closure_image_mem_irreducibleComponents {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) {C : Set Y}
    (hC : C ∈ irreducibleComponents Y) :
    closure (f '' C) ∈ irreducibleComponents X := by
  refine ⟨(hC.1.image f hf.continuous.continuousOn).closure, fun Z hZ hle => ?_⟩
  have hne : (Z ∩ range f).Nonempty := by
    obtain ⟨y, hy⟩ := hC.1.nonempty
    exact ⟨f y, hle (subset_closure ⟨y, hy, rfl⟩), y, rfl⟩
  have hpre : f ⁻¹' Z ∈ {s | IsIrreducible s} := hZ.preimage hf hne
  have hCZ : C ⊆ f ⁻¹' Z := fun y hy => hle (subset_closure ⟨y, hy, rfl⟩)
  have heq : f ⁻¹' Z ⊆ C := hC.2 hpre hCZ
  calc Z ⊆ closure (Z ∩ range f) :=
        subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 hf.isOpen_range hne
    _ = closure (f '' (f ⁻¹' Z)) := by rw [image_preimage_eq_inter_range]
    _ ⊆ closure (f '' C) := closure_mono (image_mono heq)

/-- The zero locus of a minimal prime over `(g)`, in `Spec (A ⧸ (g))`, is an
irreducible component. -/
theorem zeroLocus_map_mem_irreducibleComponents_of_minimalPrime {A : Type*} [CommRing A]
    {J I : Ideal A} (hI : I ∈ J.minimalPrimes) :
    PrimeSpectrum.zeroLocus ((I.map (Ideal.Quotient.mk J) : Ideal (A ⧸ J)) : Set (A ⧸ J)) ∈
      irreducibleComponents (PrimeSpectrum (A ⧸ J)) := by
  rw [Ideal.minimalPrimes_eq_comap] at hI
  obtain ⟨q, hq, rfl⟩ := hI
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
    PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents]
  haveI := hq.1.1
  rw [Ideal.IsPrime.radical ‹_›]
  exact hq

theorem comap_mk_le_of_mem_zeroLocus_map {A : Type*} [CommRing A] {J I : Ideal A}
    (y : PrimeSpectrum (A ⧸ J)) :
    y ∈ PrimeSpectrum.zeroLocus ((I.map (Ideal.Quotient.mk J) : Ideal (A ⧸ J)) : Set (A ⧸ J)) ↔
      I ≤ y.asIdeal.comap (Ideal.Quotient.mk J) := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]

/-- Separation and support exhaustion by genuine irreducible components for a
closed set described chartwise by unit ideals or minimal primes. -/
theorem chartCover_components_separation_exhaustion {F : Type*} [TopologicalSpace F]
    {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] (g : ∀ i, A i) (I : ∀ i, Ideal (A i))
    (hI : ∀ i, I i = ⊤ ∨ I i ∈ (Ideal.span {g i}).minimalPrimes)
    (hdom : ∀ i (p : Ideal (A i)) [p.IsPrime], I i ≤ p →
      IsDomain (Localization.AtPrime p ⧸ (I i).map (algebraMap (A i) (Localization.AtPrime p))))
    (j : ∀ i, PrimeSpectrum (A i ⧸ Ideal.span {g i}) → F) (hj : ∀ i, IsOpenEmbedding (j i))
    (hcov : ∀ z, ∃ i y, j i y = z) (Z : Set F) (hZ : IsClosed Z)
    (hZj : ∀ i y, j i y ∈ Z ↔ I i ≤ y.asIdeal.comap (Ideal.Quotient.mk _)) :
    (∀ C D : irreducibleComponents F, C ≠ D → (C : Set F) ⊆ Z → (D : Set F) ⊆ Z →
      Disjoint (C : Set F) (D : Set F)) ∧
    (∀ x, x ∈ Z ↔ ∃ C : irreducibleComponents F, x ∈ (C : Set F) ∧ (C : Set F) ⊆ Z) := by
  have hgI : ∀ i, g i ∈ I i := by
    intro i
    rcases hI i with h | h
    · rw [h]; trivial
    · exact h.1.2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun C D hCD hCZ hDZ => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [Set.disjoint_left]
    intro z hzC hzD
    apply hCD
    obtain ⟨i, y, rfl⟩ := hcov z
    have hCm : ((C : Set F) ∩ range (j i)).Nonempty := ⟨_, hzC, y, rfl⟩
    have hDm : ((D : Set F) ∩ range (j i)).Nonempty := ⟨_, hzD, y, rfl⟩
    have hC' := preimage_mem_irreducibleComponents C.2 (hj i) hCm
    have hD' := preimage_mem_irreducibleComponents D.2 (hj i) hDm
    have hpre : j i ⁻¹' (C : Set F) = j i ⁻¹' (D : Set F) :=
      primeSpectrum_components_eq_of_localization_domain (g i) (I i) (hgI i)
        (fun p _ hp => hdom i p hp) hC' hD'
        (fun w hw => (hZj i w).mp (hCZ hw)) (fun w hw => (hZj i w).mp (hDZ hw))
        (show y ∈ j i ⁻¹' (C : Set F) from hzC) (show y ∈ j i ⁻¹' (D : Set F) from hzD)
    exact Subtype.ext (irreducibleComponent_eq_of_preimage_eq (hj i) C.2 D.2 hCm hDm hpre)
  · obtain ⟨i, y, rfl⟩ := hcov x
    have hy := (hZj i y).mp hx
    rcases hI i with htop | hmin
    · exfalso
      rw [htop, top_le_iff] at hy
      exact (Ideal.comap_isPrime (Ideal.Quotient.mk _) y.asIdeal).ne_top hy
    · set C' := PrimeSpectrum.zeroLocus
        (((I i).map (Ideal.Quotient.mk (Ideal.span {g i})) : Ideal (A i ⧸ Ideal.span {g i})) :
          Set (A i ⧸ Ideal.span {g i}))
      have hC' : C' ∈ irreducibleComponents _ :=
        zeroLocus_map_mem_irreducibleComponents_of_minimalPrime hmin
      refine ⟨⟨_, closure_image_mem_irreducibleComponents (hj i) hC'⟩,
        subset_closure ⟨y, (comap_mk_le_of_mem_zeroLocus_map y).mpr hy, rfl⟩, ?_⟩
      apply closure_minimal _ hZ
      rintro _ ⟨w, hw, rfl⟩
      exact (hZj i w).mpr ((comap_mk_le_of_mem_zeroLocus_map w).mp hw)
  · rintro ⟨C, hxC, hCZ⟩
    exact hCZ hxC

end E11Paper1

module

public import E11Paper1.E11T1SClosure
public import E11Paper1.ComponentSeparation

@[expose] public section

/-!
# T1-S obligation 2: same-label separation of genuine global components

Distinct genuine irreducible components of the LITERAL global central fibre
contained in the SAME ray support are disjoint. Several components may carry one
label; nothing about the number of components per label is assumed.
-/

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable (K : Type) [Field K] [Invertible (2 : K)]
  {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)
  [Invertible (2 : B)] [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartCentralFiberGenerator_mem_rayComponentIdeal
    (i : Fin 16) (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels) :
    e11UnitDescendedChartCentralFiberGenerator K u φ i ∈
      e11UnitDescendedChartRayComponentIdeal K u φ i r := by
  rw [e11UnitDescendedChartRayComponentIdeal_span]
  exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ hr)

theorem e11UnitDescendedChartRayComponent_atPrime_quotient_isDomain
    (i : Fin 16) (r : RefinedRay)
    (p : Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))))
    [p.IsPrime] (hp : e11UnitDescendedChartRayComponentIdeal K u φ i r ≤ p) :
    IsDomain ((Localization.AtPrime p) ⧸
      Ideal.map (algebraMap _ (Localization.AtPrime p))
        (e11UnitDescendedChartRayComponentIdeal K u φ i r)) := by
  have h : e11UnitDescendedChartRayStratumIdeal K u φ i {r} =
      e11UnitDescendedChartRayComponentIdeal K u φ i r := Finset.sup_singleton
  have := e11UnitDescendedChartRayStratum_atPrime_quotient_isDomain' K u φ i {r} p (h ▸ hp)
  rwa [h] at this

theorem e11UnitDescendedExceptionalCentralFiber_sameLabel_components_disjoint'
    (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (C D : irreducibleComponents (e11UnitDescendedExceptionalCentralFiber K u φ))
    (hCD : C ≠ D)
    (hC : (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
      e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
        (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support)
    (hD : (D : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) ⊆
      e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
        (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support) :
    Disjoint (C : Set (e11UnitDescendedExceptionalCentralFiber K u φ))
      (D : Set (e11UnitDescendedExceptionalCentralFiber K u φ)) := by
  rw [Set.disjoint_left]
  intro x hxC hxD
  apply hCD
  obtain ⟨i, y, rfl⟩ := (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).exists_eq x
  let f := (e11UnitDescendedExceptionalCentralFiberOpenCover K u φ).f i
  let e := e11UnitDescendedCentralFiberChartQuotientIso K u φ i
  have hf : Topology.IsOpenEmbedding f := f.isOpenEmbedding
  have hCm : ((C : Set _) ∩ Set.range f).Nonempty := ⟨f y, hxC, y, rfl⟩
  have hDm : ((D : Set _) ∩ Set.range f).Nonempty := ⟨f y, hxD, y, rfl⟩
  have hC1 := preimage_mem_irreducibleComponents C.2 hf hCm
  have hD1 := preimage_mem_irreducibleComponents D.2 hf hDm
  have heinv : Topology.IsOpenEmbedding e.inv := e.inv.isOpenEmbedding
  have he : ∀ w, e.hom (e.inv w) = w := fun w => (Scheme.homeoOfIso e).apply_symm_apply w
  have he' : ∀ w, e.inv (e.hom w) = w := fun w => (Scheme.homeoOfIso e).symm_apply_apply w
  have hrange : ∀ Z : Set _, (Z ∩ Set.range e.inv).Nonempty ↔ Z.Nonempty := fun Z =>
    ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, e.hom a, he' a⟩⟩
  have hC2 := preimage_mem_irreducibleComponents hC1 heinv ((hrange _).mpr ⟨y, hxC⟩)
  have hD2 := preimage_mem_irreducibleComponents hD1 heinv ((hrange _).mpr ⟨y, hxD⟩)
  have hsupp : ∀ Z : Set (e11UnitDescendedExceptionalCentralFiber K u φ),
      Z ⊆ e11UnitDescendedExceptionalCentralFiberι K u φ ⁻¹'
        (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ r).support →
      ∀ w ∈ e.inv ⁻¹' (f ⁻¹' Z), e11UnitDescendedChartRayComponentIdeal K u φ i r ≤
        w.asIdeal.comap (Ideal.Quotient.mk _) := by
    intro Z hZ w hw
    have h1 := (e11UnitDescendedCentralFiberChart_mem_globalRaySupport_iff K u φ i
      (e.inv w) r).mp (hZ hw)
    rwa [he] at h1
  have hz : e.hom y ∈ e.inv ⁻¹' (f ⁻¹' (C : Set _)) := by
    show f (e.inv (e.hom y)) ∈ (C : Set _); erw [he']; exact hxC
  have hz' : e.hom y ∈ e.inv ⁻¹' (f ⁻¹' (D : Set _)) := by
    show f (e.inv (e.hom y)) ∈ (D : Set _); erw [he']; exact hxD
  have h2 := primeSpectrum_components_eq_of_localization_domain
    (e11UnitDescendedChartCentralFiberGenerator K u φ i)
    (e11UnitDescendedChartRayComponentIdeal K u φ i r)
    (e11UnitDescendedChartCentralFiberGenerator_mem_rayComponentIdeal K u φ i r hr)
    (fun p _ hp => e11UnitDescendedChartRayComponent_atPrime_quotient_isDomain K u φ i r p hp)
    hC2 hD2 (hsupp _ hC) (hsupp _ hD) hz hz'
  have h1 : f ⁻¹' (C : Set _) = f ⁻¹' (D : Set _) := by
    ext w
    have := congrArg (fun Z => e.hom w ∈ Z) h2
    change (f (e.inv (e.hom w)) ∈ (C : Set _)) =
      (f (e.inv (e.hom w)) ∈ (D : Set _)) at this
    erw [he'] at this
    exact Iff.of_eq this
  exact Subtype.ext (irreducibleComponent_eq_of_preimage_eq hf C.2 D.2 hCm hDm h1)

end
end E11Paper1

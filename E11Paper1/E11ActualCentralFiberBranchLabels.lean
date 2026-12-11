module

public import E11Paper1.E11CentralFiberChartIrreducibleBranches

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- Transport the actual irreducible components of a space along a
homeomorphism. This uses the topological notion, not a chosen label set. -/
def homeomorphIrreducibleComponentsEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    irreducibleComponents X ≃o irreducibleComponents Y := by
  refine (irreducibleComponentsEquivOfIsPreirreducibleFiber e e.continuous e.isOpenMap
    (fun y => ?_) e.surjective).symm
  have hf : e ⁻¹' {y} = {e.symm y} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply y).symm)
    · intro h
      rw [h, e.apply_symm_apply]
  rw [hf]
  exact isPreirreducible_singleton

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
  [Etale (Spec.map (CommRingCat.ofHom φ))]

/-- Minimal prime of a genuine irreducible component of the ACTUAL
parameter-fibre chart, transported by its proved scheme isomorphism.
The closed fibre is not replaced by a reduction or a different model. -/
def e11UnitDescendedActualCentralFiberChartBranchPrime (i : Fin 16)
    (C : irreducibleComponents
      (pullback ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
        (e11UnitDescendedExceptionalCentralFiberι K u φ) : Scheme)) :
    minimalPrimes (e11UnitDescendedChartCentralFiberRing K u φ i) :=
  e11UnitDescendedChartCentralFiberIrreducibleBranchPrime K u φ i
    (homeomorphIrreducibleComponentsEquiv
      (Scheme.homeoOfIso (e11UnitDescendedCentralFiberChartQuotientIso K u φ i)) C)

/-- Every genuine irreducible component of an actual fibre chart has a
unique global-ray label. This is a consumer on the actual fibre, not merely
a statement about an auxiliary coordinate product. It does NOT assert
that each ray label has just one branch, or that distinct branches of
one label cannot meet; those need the remaining regular-local bridge. -/
theorem e11UnitDescendedActualCentralFiberChartBranch_unique_ray
    (i : Fin 16)
    (C : irreducibleComponents
      (pullback ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
        (e11UnitDescendedExceptionalCentralFiberι K u φ) : Scheme)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))
          (e11UnitDescendedActualCentralFiberChartBranchPrime K u φ i C).1 ∈
            (e11UnitDescendedChartRayComponentIdeal K u φ i r).minimalPrimes :=
  e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_ray K u φ i _
    (e11UnitDescendedActualCentralFiberChartBranchPrime K u φ i C).2

end
end E11Paper1

module

public import E11Paper1.E11DescendedCentralFiberMinimalBranches
public import E11Paper1.E11DescendedEtaleCoordinateBoundary
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The literal ring defined by the ACTUAL descended central generator.
Its identification with the parameter fibre is proved below as an arrow
isomorphism, rather than presumed from equal supports. -/
abbrev e11UnitDescendedChartCentralFiberRing (i : Fin 16) : Type :=
  (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) ⧸
      Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}

variable [Invertible (2 : B)]

set_option backward.isDefEq.respectTransparency false in
def e11UnitDescendedCentralFiberChartQuotientArrowIso (i : Fin 16) :
    Arrow.mk (pullback.fst ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
      (e11UnitDescendedExceptionalCentralFiberι K u φ)) ≅
    Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})))) := by
  let f := (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i
  let g := e11UnitDescendedExceptionalCentralFiberι K u φ
  let J := Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}
  let q := Ideal.Quotient.mk J
  have hg := e11UnitDescendedExceptionalCentralFiber_isClosedImmersion K u φ
  have hp := MorphismProperty.pullback_fst (P := @IsClosedImmersion) f g hg
  have hq := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q) Ideal.Quotient.mk_surjective
  refine @closedImmersionArrowIsoOfKernelEq _ _ _ (pullback.fst f g)
    (Spec.map (CommRingCat.ofHom q)) hp hq ?_
  exact (@Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _ _ g f hg).trans <|
    (e11UnitDescendedExceptionalCentralFiber_kernel_chart_span K u φ i).trans
      (specQuotientKer_eq_specIdealSheafOfIdeal J).symm

def e11UnitDescendedCentralFiberChartQuotientIso (i : Fin 16) :
    pullback ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
      (e11UnitDescendedExceptionalCentralFiberι K u φ) ≅
    Spec (CommRingCat.of (e11UnitDescendedChartCentralFiberRing K u φ i)) :=
  (Arrow.leftFunc : Arrow Scheme ⥤ Scheme).mapIso
    (e11UnitDescendedCentralFiberChartQuotientArrowIso K u φ i)

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

theorem e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_ray
    (i : Fin 16) (q : Ideal (e11UnitDescendedChartCentralFiberRing K u φ i))
    (hq : q ∈ minimalPrimes (e11UnitDescendedChartCentralFiberRing K u φ i)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i})) q ∈
          (e11UnitDescendedChartRayComponentIdeal K u φ i r).minimalPrimes := by
  apply (e11UnitDescendedChartCentralFiber_minimalPrimes_iff_unique_ray K u φ i _).mp
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨q, hq, rfl⟩

/-- The genuine topological irreducible component determines its minimal
prime via Mathlib's spectrum/component equivalence. No component is defined
to be a ray label, and multiple components may receive the same label. -/
def e11UnitDescendedChartCentralFiberIrreducibleBranchPrime (i : Fin 16)
    (C : irreducibleComponents (PrimeSpectrum (e11UnitDescendedChartCentralFiberRing K u φ i))) :
    minimalPrimes (e11UnitDescendedChartCentralFiberRing K u φ i) :=
  (minimalPrimes.equivIrreducibleComponents
    (e11UnitDescendedChartCentralFiberRing K u φ i)).symm C

theorem e11UnitDescendedChartCentralFiberIrreducibleBranch_unique_ray
    (i : Fin 16)
    (C : irreducibleComponents (PrimeSpectrum (e11UnitDescendedChartCentralFiberRing K u φ i))) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      Ideal.comap (Ideal.Quotient.mk
        (Ideal.span {e11UnitDescendedChartCentralFiberGenerator K u φ i}))
          (e11UnitDescendedChartCentralFiberIrreducibleBranchPrime K u φ i C).1 ∈
            (e11UnitDescendedChartRayComponentIdeal K u φ i r).minimalPrimes :=
  e11UnitDescendedChartCentralFiberQuotient_minimalPrime_unique_ray K u φ i _
    (e11UnitDescendedChartCentralFiberIrreducibleBranchPrime K u φ i C).2

end
end E11Paper1

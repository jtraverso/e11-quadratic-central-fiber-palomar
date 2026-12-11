module

public import E11Paper1.OriginalFinalFiberCharts
public import E11Paper1.ChartComponentSeparation
public import E11Paper1.RegularPrincipalProductMinimalPrimes
public import E11Paper1.E11CentralFiberChartIrreducibleBranches

@[expose] public section

namespace E11Paper1
noncomputable section
open Topology Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace PrincipalFiberComponents

variable {A ι X : Type} [CommRing A] [TopologicalSpace X]
  (L : Finset ι) (g : ι → A)

abbrev J := Ideal.span {∏ r ∈ L, g r}
abbrev Q := A ⧸ J L g
abbrev κ : A →+* Q L g := Ideal.Quotient.mk _

variable (f : PrimeSpectrum (Q L g) → X)

/-- The prime in the ambient affine chart obtained by restricting the closed
support of an actual global component to the open fibre chart. -/
def tracePrime (C : irreducibleComponents X) : Ideal A :=
  (PrimeSpectrum.vanishingIdeal (f ⁻¹' (C : Set X))).comap (κ L g)

private theorem trace_mem_minimalPrimes (hf : IsOpenEmbedding f)
    (y : PrimeSpectrum (Q L g)) (C : irreducibleComponents X) (hy : f y ∈ (C : Set X)) :
    tracePrime L g f C ∈ (J L g).minimalPrimes := by
  have hC := preimage_mem_irreducibleComponents C.2 hf ⟨f y, hy, y, rfl⟩
  have hc : IsClosed (f ⁻¹' (C : Set X)) := (isClosed_of_mem_irreducibleComponents _ hC)
  have hp : PrimeSpectrum.vanishingIdeal (f ⁻¹' (C : Set X)) ∈ minimalPrimes (Q L g) := by
    rw [PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, hc.closure_eq]
    exact hC
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨_, hp, rfl⟩

private theorem trace_le (C : irreducibleComponents X) (y : PrimeSpectrum (Q L g))
    (hy : f y ∈ (C : Set X)) :
    tracePrime L g f C ≤ y.asIdeal.comap (κ L g) := by
  apply Ideal.comap_mono
  intro a ha
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha y hy

/-- Every genuine global component through a chart point has exactly one
local factor label. -/
theorem component_factor (hf : IsOpenEmbedding f)
    (hreg : ∀ r s, r ≠ s → IsRegular (Ideal.Quotient.mk (Ideal.span {g r}) (g s)))
    (y : PrimeSpectrum (Q L g)) (C : irreducibleComponents X) (hy : f y ∈ (C : Set X)) :
    ∃! r, r ∈ L ∧ tracePrime L g f C ∈ (Ideal.span {g r}).minimalPrimes :=
  (mem_minimalPrimes_span_prod_iff_existsUnique_factor L g hreg _).mp
    (trace_mem_minimalPrimes L g f hf y C hy)

/-- Conversely, each factor through the point arises from exactly one actual
global component, provided the local quotient by that factor is a domain. -/
theorem factor_component (hf : IsOpenEmbedding f)
    (hreg : ∀ r s, r ≠ s → IsRegular (Ideal.Quotient.mk (Ideal.span {g r}) (g s)))
    (y : PrimeSpectrum (Q L g)) (r : ι) (hr : r ∈ L)
    (hy : g r ∈ y.asIdeal.comap (κ L g))
    (hdom : IsDomain (Localization.AtPrime (y.asIdeal.comap (κ L g)) ⧸
      (Ideal.span {g r}).map (algebraMap A (Localization.AtPrime (y.asIdeal.comap (κ L g)))))) :
    ∃! C : irreducibleComponents X, f y ∈ (C : Set X) ∧
      tracePrime L g f C ∈ (Ideal.span {g r}).minimalPrimes := by
  classical
  haveI : (y.asIdeal.comap (κ L g)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p, hp, hpy⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy))
  have hprod := mem_minimalPrimes_span_prod_of_mem_factor L g hreg p r hr hp
  rw [Ideal.minimalPrimes_eq_comap] at hprod
  obtain ⟨q, hq, rfl⟩ := hprod
  let D : Set (PrimeSpectrum (Q L g)) := PrimeSpectrum.zeroLocus q
  have hD : D ∈ irreducibleComponents (PrimeSpectrum (Q L g)) := by
    haveI := hq.1.1
    rw [PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents, Ideal.IsPrime.radical ‹_›]
    exact hq
  let C : irreducibleComponents X :=
    ⟨closure (f '' D), closure_image_mem_irreducibleComponents hf hD⟩
  have hyD : y ∈ D :=
    (Ideal.comap_le_comap_iff_of_surjective (κ L g) Ideal.Quotient.mk_surjective _ _).mp hpy
  have hyC : f y ∈ (C : Set X) := subset_closure ⟨y, hyD, rfl⟩
  have htrace : f ⁻¹' (C : Set X) = D := by
    change f ⁻¹' closure (f '' D) = D
    rw [← hf.closure_eq_preimage_closure_image, (isClosed_of_mem_irreducibleComponents _ hD).closure_eq]
  have hC : tracePrime L g f C ∈ (Ideal.span {g r}).minimalPrimes := by
    unfold tracePrime
    rw [htrace, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
    haveI := hq.1.1
    rwa [Ideal.IsPrime.radical ‹_›]
  refine ⟨C, ⟨hyC, hC⟩, ?_⟩
  intro E hE
  have ht := minimalPrimes_eq_of_isDomain_localization (Ideal.span {g r})
    (y.asIdeal.comap (κ L g)) hdom hE.2 hC
    (trace_le L g f E y hE.1) (trace_le L g f C y hyC)
  have hv := congrArg (Ideal.map (κ L g)) ht
  simp only [tracePrime, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hv
  have hE' := preimage_mem_irreducibleComponents E.2 hf ⟨f y, hE.1, y, rfl⟩
  have hC' := preimage_mem_irreducibleComponents C.2 hf ⟨f y, hyC, y, rfl⟩
  apply Subtype.ext
  apply irreducibleComponent_eq_of_preimage_eq hf E.2 C.2
    ⟨f y, hE.1, y, rfl⟩ ⟨f y, hyC, y, rfl⟩
  rw [← (isClosed_of_mem_irreducibleComponents _ hE').closure_eq,
    ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hv,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    (isClosed_of_mem_irreducibleComponents _ hC').closure_eq]


/-- A factor with a domain quotient cuts out exactly the component ideal
in the local ring at the given point. -/
theorem trace_local_eq (y : PrimeSpectrum (Q L g)) (C : irreducibleComponents X)
    (hy : f y ∈ (C : Set X)) (r : ι)
    (hC : tracePrime L g f C ∈ (Ideal.span {g r}).minimalPrimes)
    (hdom : IsDomain (Localization.AtPrime (y.asIdeal.comap (κ L g)) ⧸
      (Ideal.span {g r}).map (algebraMap A (Localization.AtPrime (y.asIdeal.comap (κ L g)))))) :
    (tracePrime L g f C).map (algebraMap A (Localization.AtPrime (y.asIdeal.comap (κ L g)))) =
      (Ideal.span {g r}).map (algebraMap A (Localization.AtPrime (y.asIdeal.comap (κ L g)))) := by
  let p := y.asIdeal.comap (κ L g)
  letI : p.IsPrime := Ideal.comap_isPrime _ _
  let l := algebraMap A (Localization.AtPrime p)
  let I := Ideal.span {g r}
  let J := (I.map l).comap l
  haveI : (I.map l).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  haveI : J.IsPrime := Ideal.comap_isPrime _ _
  let P := tracePrime L g f C
  haveI : P.IsPrime := hC.1.1
  have hPp : P ≤ p := trace_le L g f C y hy
  have hd : Disjoint (p.primeCompl : Set A) P := by
    rw [Set.disjoint_left]
    exact fun _ hx hP => hx (hPp hP)
  have hJP : J ≤ P := by
    have h := Ideal.comap_mono (f := l) (Ideal.map_mono (f := l) hC.1.2)
    have he : (P.map l).comap l = P :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) ‹P.IsPrime› hd
    exact h.trans_eq he
  have heq : P = J := le_antisymm (hC.2 ⟨inferInstance, Ideal.le_comap_map⟩ hJP) hJP
  change P.map l = I.map l
  rw [heq, IsLocalization.map_comap p.primeCompl]

end PrincipalFiberComponents

namespace OriginalFinalFiberComponents
open OriginalSectorCentralFiber (F active)
open OriginalFinalFiberCharts (fiberProduct smoothFiberChart smoothChart_strict_snc)

private theorem chart_regular (i : Fin 10) (c : Fin 15) (r s : Fin 5) (hrs : r ≠ s) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {(hypX r : HypChartRing (F i c))}) (hypX s)) := by
  rw [hyp_span_single, hypChart_map_span]
  exact isRegular_quotient_map_mk _ _ _
    (fun x hx => hyp_nzd_poly (F i c) (OriginalSectorCentralFiber.constantCoeff_eq_one i c)
      s {r} (by simpa using hrs.symm) x hx)

private theorem chart_domain (i : Fin 10) (c : Fin 15) (r : Fin 5) (hr : r ∈ active c)
    (p : Ideal (HypChartRing (F i c))) [p.IsPrime] (hp : hypX r ∈ p) :
    let D := Localization.AtPrime p
    letI : CommRing D := inferInstanceAs (CommRing (Localization p.primeCompl))
    IsDomain (D ⧸ (Ideal.span {(hypX r : HypChartRing (F i c))}).map
      (algebraMap (HypChartRing (F i c)) D)) := by
  dsimp only
  letI : IsNoetherianRing (HypChartRing (F i c)) := Algebra.FiniteType.isNoetherianRing ℂ _
  have h := (smoothChart_strict_snc i c p).stratum_regular {r} (by simpa using hr) (by simpa using hp)
  rw [Ideal.map_span, Set.image_singleton]
  have he : ((algebraMap (HypChartRing (F i c)) (Localization.AtPrime p) ∘
      fun k : Fin 5 => hypX k) '' (({r} : Finset (Fin 5)) : Set (Fin 5))) =
        {algebraMap (HypChartRing (F i c)) (Localization.AtPrime p) (hypX r)} := by simp
  rw [he] at h
  exact h.1.2.2

abbrev smoothTrace (i : Fin 10) (c : Fin 15) :=
  PrincipalFiberComponents.tracePrime (active c) (fun r => (hypX r : HypChartRing (F i c))) (smoothFiberChart i c)

/-- Components in the full glued fibre match the actual local branches
through any point of a smooth-sector chart. -/
theorem smooth_component_factor (i : Fin 10) (c : Fin 15)
    (y : Spec (CommRingCat.of (HypChartRing (F i c) ⧸ Ideal.span {fiberProduct i c})))
    (C : irreducibleComponents OriginalFinalAtlas.ZeroFiber)
    (hy : smoothFiberChart i c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber)) :
    ∃! r, r ∈ active c ∧ smoothTrace i c C ∈ (Ideal.span {hypX r}).minimalPrimes :=
  PrincipalFiberComponents.component_factor (active c) _ _ (smoothFiberChart i c).isOpenEmbedding
    (chart_regular i c) y C hy

theorem smooth_factor_component (i : Fin 10) (c : Fin 15)
    (y : PrimeSpectrum (HypChartRing (F i c) ⧸ Ideal.span {fiberProduct i c}))
    (r : Fin 5) (hr : r ∈ active c)
    (hy : (hypX r : HypChartRing (F i c)) ∈ y.asIdeal.comap (Ideal.Quotient.mk _)) :
    ∃! C : irreducibleComponents OriginalFinalAtlas.ZeroFiber,
      smoothFiberChart i c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber) ∧
        smoothTrace i c C ∈ (Ideal.span {hypX r}).minimalPrimes := by
  letI := Ideal.comap_isPrime (Ideal.Quotient.mk _) y.asIdeal
  exact PrincipalFiberComponents.factor_component (active c) _ _ (smoothFiberChart i c).isOpenEmbedding
    (chart_regular i c) y r hr hy (chart_domain i c r hr _ hy)


theorem smooth_trace_local_eq (i : Fin 10) (c : Fin 15)
    (y : PrimeSpectrum (HypChartRing (F i c) ⧸ Ideal.span {fiberProduct i c}))
    (C : irreducibleComponents OriginalFinalAtlas.ZeroFiber)
    (hy : smoothFiberChart i c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber))
    (r : Fin 5) (hr : r ∈ active c)
    (hC : smoothTrace i c C ∈ (Ideal.span {hypX r}).minimalPrimes) :
    let p := y.asIdeal.comap (Ideal.Quotient.mk _)
    (smoothTrace i c C).map (algebraMap _ (Localization.AtPrime p)) =
      (Ideal.span {(hypX r : HypChartRing (F i c))}).map (algebraMap _ (Localization.AtPrime p)) := by
  letI := Ideal.comap_isPrime (Ideal.Quotient.mk _) y.asIdeal
  exact PrincipalFiberComponents.trace_local_eq (active c) _ (smoothFiberChart i c) y C hy r hC
    (chart_domain i c r hr _ (PrincipalFiberComponents.trace_le (active c) _
      (smoothFiberChart i c) C y hy (hC.1.2 (Ideal.mem_span_singleton_self _))))

open OriginalExceptionalFinal (unit coefficientHom)

private abbrev exceptionalRing (c : Fin 16) := quadraticFixedSubring
  (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso unit ℂ coefficientHom c))

abbrev exceptionalGenerator (c : Fin 16) :=
  e11UnitDescendedChartRayComponentGenerator ℂ unit coefficientHom c

/-- The charts of the descended exceptional fibre inside the actual global
fibre. The source is the literal product quotient. -/
def exceptionalFiberChart (c : Fin 16) :
    Spec (CommRingCat.of (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c)) ⟶
      OriginalFinalAtlas.ZeroFiber :=
  (e11UnitDescendedCentralFiberChartQuotientIso ℂ unit coefficientHom c).inv ≫
    OriginalExceptionalFinal.fiberChart c ≫ OriginalFinalSectors.exceptionalZeroIso.inv ≫
      OriginalFinalCentralFiber.sectorι none

instance (c : Fin 16) : IsOpenImmersion (exceptionalFiberChart c) := by
  let e := e11UnitDescendedCentralFiberChartQuotientIso ℂ unit coefficientHom c
  let f : pullback (OriginalExceptionalFinal.chart c) OriginalExceptionalFinal.fiberInclusion ⟶
      OriginalExceptionalFinal.ZeroFiber := OriginalExceptionalFinal.fiberChart c
  let g := OriginalFinalSectors.exceptionalZeroIso.inv
  let j := OriginalFinalCentralFiber.sectorι (none : OriginalReducedCoverIndex)
  have he : IsOpenImmersion e.inv := inferInstance
  have hf : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (OriginalExceptionalFinal.fiberChart c))
  have hg : IsOpenImmersion g := inferInstance
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (OriginalFinalCentralFiber.sectorι none))
  change IsOpenImmersion (e.inv ≫ f ≫ g ≫ j)
  exact @IsOpenImmersion.comp _ _ _ e.inv (f ≫ g ≫ j) he
    (@IsOpenImmersion.comp _ _ _ f (g ≫ j) hf (@IsOpenImmersion.comp _ _ _ g j hg hj))

theorem exceptionalFiberChart_cover (z : OriginalExceptionalFinal.ZeroFiber) :
    ∃ c y, exceptionalFiberChart c y =
      (OriginalFinalSectors.exceptionalZeroIso.inv ≫ OriginalFinalCentralFiber.sectorι none) z := by
  obtain ⟨c, x, hx⟩ := OriginalExceptionalFinal.fiberChart_cover z
  let e := e11UnitDescendedCentralFiberChartQuotientIso ℂ unit coefficientHom c
  refine ⟨c, e.hom x, ?_⟩
  let f := OriginalExceptionalFinal.fiberChart c
  let g := OriginalFinalSectors.exceptionalZeroIso.inv ≫ OriginalFinalCentralFiber.sectorι none
  have h : e.hom ≫ exceptionalFiberChart c = f ≫ g :=
    e.hom_inv_id_assoc (f ≫ g)
  have hpoint := congrArg (fun m : pullback (OriginalExceptionalFinal.chart c)
    OriginalExceptionalFinal.fiberInclusion ⟶ OriginalFinalAtlas.ZeroFiber => m x) h
  change exceptionalFiberChart c (e.hom x) = g (f x) at hpoint
  exact hpoint.trans (congrArg (fun a => g a) hx)

abbrev exceptionalTrace (c : Fin 16) :=
  PrincipalFiberComponents.tracePrime e11ExceptionalRayLabels (exceptionalGenerator c)
    (exceptionalFiberChart c)

private theorem exceptional_domain (c : Fin 16) (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (p : Ideal (exceptionalRing c)) [p.IsPrime] (hp : exceptionalGenerator c r ∈ p) :
    IsDomain (Localization.AtPrime p ⧸ (Ideal.span {exceptionalGenerator c r}).map
      (algebraMap _ (Localization.AtPrime p))) := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hglobal := e11UnitDescendedExceptional_strictSNC ℂ unit coefficientHom
  have h := hglobal.2.2.2.2.1 c p
  letI := (e11UnitDescendedChartGroundHom ℂ unit coefficientHom c).toAlgebra
  haveI : Algebra.Smooth ℂ (exceptionalRing c) :=
    e11UnitDescendedChartGroundHom_smooth ℂ unit coefficientHom c
  haveI : IsNoetherianRing (exceptionalRing c) := Algebra.FiniteType.isNoetherianRing ℂ _
  have h' := h.stratum_regular {r} (by simpa using hr) (by simpa using hp)
  rw [Ideal.map_span, Set.image_singleton]
  have he : ((algebraMap (exceptionalRing c) (Localization.AtPrime p) ∘ exceptionalGenerator c) ''
        (({r} : Finset RefinedRay) : Set RefinedRay)) =
      {algebraMap (exceptionalRing c) (Localization.AtPrime p) (exceptionalGenerator c r)} := by simp
  rw [he] at h'
  exact h'.1.2.2

theorem exceptional_component_factor (c : Fin 16)
    (y : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c))
    (C : irreducibleComponents OriginalFinalAtlas.ZeroFiber)
    (hy : exceptionalFiberChart c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber)) :
    ∃! r, r ∈ e11ExceptionalRayLabels ∧
      exceptionalTrace c C ∈ (Ideal.span {exceptionalGenerator c r}).minimalPrimes :=
  PrincipalFiberComponents.component_factor e11ExceptionalRayLabels _ _
    (exceptionalFiberChart c).isOpenEmbedding
    (e11UnitDescendedChartRayGenerator_regular_mod_other ℂ unit coefficientHom c) y C hy

theorem exceptional_factor_component (c : Fin 16)
    (y : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c))
    (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (hy : exceptionalGenerator c r ∈ y.asIdeal.comap (Ideal.Quotient.mk _)) :
    ∃! C : irreducibleComponents OriginalFinalAtlas.ZeroFiber,
      exceptionalFiberChart c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber) ∧
        exceptionalTrace c C ∈ (Ideal.span {exceptionalGenerator c r}).minimalPrimes := by
  let p : Ideal (exceptionalRing c) :=
    y.asIdeal.comap (PrincipalFiberComponents.κ e11ExceptionalRayLabels (exceptionalGenerator c))
  letI : p.IsPrime := Ideal.comap_isPrime _ _
  exact PrincipalFiberComponents.factor_component e11ExceptionalRayLabels _ _
    (exceptionalFiberChart c).isOpenEmbedding
    (e11UnitDescendedChartRayGenerator_regular_mod_other ℂ unit coefficientHom c) y r hr hy
    (exceptional_domain c r hr p hy)


theorem exceptional_trace_local_eq (c : Fin 16)
    (y : PrimeSpectrum (e11UnitDescendedChartCentralFiberRing ℂ unit coefficientHom c))
    (C : irreducibleComponents OriginalFinalAtlas.ZeroFiber)
    (hy : exceptionalFiberChart c y ∈ (C : Set OriginalFinalAtlas.ZeroFiber))
    (r : RefinedRay) (hr : r ∈ e11ExceptionalRayLabels)
    (hC : exceptionalTrace c C ∈ (Ideal.span {exceptionalGenerator c r}).minimalPrimes) :
    let p := y.asIdeal.comap (Ideal.Quotient.mk _)
    (exceptionalTrace c C).map (algebraMap _ (Localization.AtPrime p)) =
      (Ideal.span {exceptionalGenerator c r}).map (algebraMap _ (Localization.AtPrime p)) := by
  let p : Ideal (exceptionalRing c) :=
    y.asIdeal.comap (PrincipalFiberComponents.κ e11ExceptionalRayLabels (exceptionalGenerator c))
  letI : p.IsPrime := Ideal.comap_isPrime _ _
  exact PrincipalFiberComponents.trace_local_eq e11ExceptionalRayLabels _ (exceptionalFiberChart c)
    y C hy r hC (exceptional_domain c r hr p (PrincipalFiberComponents.trace_le
      e11ExceptionalRayLabels _ (exceptionalFiberChart c) C y hy
      (hC.1.2 (Ideal.mem_span_singleton_self _))))

end OriginalFinalFiberComponents
end
end E11Paper1

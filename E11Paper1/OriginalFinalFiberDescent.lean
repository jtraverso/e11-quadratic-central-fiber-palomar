module

public import E11Paper1.OriginalFinalFiberComponents
public import E11Paper1.BZeroSpGlobalComponentSubschemes

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open Scheme.IdealSheafData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace OriginalFinalFiberDescent
open OriginalFinalGlobalGlue (Model parameter)
open OriginalFinalAtlas (ZeroFiber)
open OriginalFinalCentralFiber (fiberι)
open OriginalFinalFiberCharts (smoothChart smoothFiberChart smoothFiberChartIso fiberProduct)
open OriginalSectorCentralFiber (F active)

instance : IsClosedImmersion fiberι := inferInstanceAs (IsClosedImmersion
  (pullback.fst parameter (polynomialZeroLocusι ℂ)))

/-- The genuine irreducible component of the fibre, as a reduced closed
subscheme of the ambient model. -/
def componentClosed (C : irreducibleComponents ZeroFiber) : TopologicalSpace.Closeds Model :=
  ⟨fiberι '' (C : Set ZeroFiber),
    fiberι.isClosedEmbedding.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ C.2)⟩

def componentIdeal (C : irreducibleComponents ZeroFiber) : Model.IdealSheafData :=
  vanishingIdeal (componentClosed C)

private theorem open_comap_radical {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) : (I.comap f).radical = I.radical.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [radical_ideal, ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion, radical_ideal,
    Ideal.comap_radical]

private theorem comap_component_radical {X : Scheme} (e : X ⟶ Model) [IsOpenImmersion e]
    (C : irreducibleComponents ZeroFiber) : ((componentIdeal C).comap e).radical = (componentIdeal C).comap e := by
  rw [open_comap_radical, componentIdeal, ← vanishingIdeal_support]
  congr 1

private theorem component_trace {A : Type} [CommRing A] (b : A)
    (e : Spec (CommRingCat.of A) ⟶ Model) [IsOpenImmersion e]
    (j : Spec (CommRingCat.of (A ⧸ Ideal.span {b})) ⟶ ZeroFiber)
    (H : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) j e fiberι)
    (C : irreducibleComponents ZeroFiber) :
    (componentIdeal C).comap e =
      specIdealSheafOfIdeal ((PrimeSpectrum.vanishingIdeal (j ⁻¹' (C : Set ZeroFiber))).comap
        (Ideal.Quotient.mk (Ideal.span {b}))) := by
  let κ := Ideal.Quotient.mk (Ideal.span {b})
  let D : Set (PrimeSpectrum (A ⧸ Ideal.span {b})) := j ⁻¹' (C : Set ZeroFiber)
  let q := PrimeSpectrum.vanishingIdeal D
  have hD : IsClosed D := (isClosed_of_mem_irreducibleComponents _ C.2).preimage j.continuous
  have hq : q.IsRadical := PrimeSpectrum.isRadical_vanishingIdeal _
  have himage : PrimeSpectrum.comap κ '' D = e ⁻¹' (fiberι '' (C : Set ZeroFiber)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨j y, hy, (congrArg (fun f => f y) H.w).symm⟩
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨y, hy, hy'⟩ := Scheme.exists_preimage_of_isPullback H x z hzx.symm
      exact ⟨y, by change j y ∈ (C : Set ZeroFiber); rwa [hy'], hy⟩
  have hsupp : ((componentIdeal C).comap e).support =
      (specIdealSheafOfIdeal (q.comap κ)).support := by
    apply TopologicalSpace.Closeds.ext
    simp only [support_comap, componentIdeal, TopologicalSpace.Closeds.coe_preimage,
      coe_support_vanishingIdeal, specIdealSheafOfIdeal_support]
    change e ⁻¹' (fiberι '' (C : Set ZeroFiber)) = PrimeSpectrum.zeroLocus (q.comap κ)
    rw [← PrimeSpectrum.closure_image_comap_zeroLocus κ q]
    have hzero : PrimeSpectrum.zeroLocus q = D :=
      (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure D).trans hD.closure_eq
    have hclosed : IsClosed (e ⁻¹' (fiberι '' (C : Set ZeroFiber))) :=
      (componentClosed C).isClosed.preimage e.continuous
    rw [hzero, himage]
    exact hclosed.closure_eq.symm
  calc
    _ = vanishingIdeal ((componentIdeal C).comap e).support := by
      rw [vanishingIdeal_support, comap_component_radical]
    _ = vanishingIdeal (specIdealSheafOfIdeal (q.comap κ)).support := congrArg vanishingIdeal hsupp
    _ = _ := by
      rw [vanishingIdeal_support, specIdealSheafOfIdeal_radical_of_isRadical (hq.comap κ)]

theorem smoothFiberChart_square (i : Fin 10) (c : Fin 15) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {fiberProduct i c}))))
      (smoothFiberChart i c) (smoothChart i c) fiberι := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (smoothFiberChartIso i c).symm ?_ rfl
  · exact (principalChartZeroFiberι_comp _ parameter _ (OriginalFinalFiberCharts.smoothChart_parameter i c)).symm
  · exact principalChartZeroFiberIso_inv_fst _ parameter _ (OriginalFinalFiberCharts.smoothChart_parameter i c)

/-- The canonical global component ideal restricts to the actual prime of
the trace in each smooth-sector chart. -/
theorem smooth_component_ideal (i : Fin 10) (c : Fin 15) (C : irreducibleComponents ZeroFiber) :
    (componentIdeal C).comap (smoothChart i c) =
      specIdealSheafOfIdeal (OriginalFinalFiberComponents.smoothTrace i c C) :=
  component_trace (fiberProduct i c) (smoothChart i c) (smoothFiberChart i c) (smoothFiberChart_square i c) C


theorem sector_square (i : OriginalReducedCoverIndex) :
    IsPullback (pullback.fst (OriginalFinalSectors.parameter i) (polynomialZeroLocusι ℂ))
      (OriginalFinalCentralFiber.sectorι i) (OriginalFinalGlobalGlue.ι i) fiberι := by
  refine IsPullback.of_iso_pullback ⟨(OriginalFinalCentralFiber.sectorι_fiberι i).symm⟩
    (OriginalFinalCentralFiber.sectorIso i).symm ?_ rfl
  apply (cancel_mono (OriginalFinalGlobalGlue.ι i)).mp
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact OriginalFinalCentralFiber.sectorι_fiberι i

open OriginalExceptionalFinal (unit coefficientHom)

abbrev exceptionalChart (c : Fin 16) :=
  OriginalExceptionalFinal.chart c ≫ OriginalFinalGlobalGlue.ι none

instance exceptionalChart_open (c : Fin 16) : IsOpenImmersion (exceptionalChart c) := by
  let f : OriginalExceptionalFinal.Chart c ⟶ OriginalFinalSectors.Model none :=
    OriginalExceptionalFinal.chart c
  let j := OriginalFinalGlobalGlue.ι (none : OriginalReducedCoverIndex)
  exact @IsOpenImmersion.comp _ _ _ f j
    (inferInstanceAs (IsOpenImmersion (OriginalExceptionalFinal.chart c)))
    (inferInstanceAs (IsOpenImmersion (OriginalFinalGlobalGlue.ι none)))

theorem exceptionalFiberChart_square (c : Fin 16) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span
      {e11UnitDescendedChartCentralFiberGenerator ℂ unit coefficientHom c}))))
      (OriginalFinalFiberComponents.exceptionalFiberChart c) (exceptionalChart c) fiberι := by
  let a := e11UnitDescendedCentralFiberChartQuotientArrowIso ℂ unit coefficientHom c
  let e := e11UnitDescendedCentralFiberChartQuotientIso ℂ unit coefficientHom c
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span
    {e11UnitDescendedChartCentralFiberGenerator ℂ unit coefficientHom c})))
  let f := OriginalExceptionalFinal.chart c
  let g := OriginalExceptionalFinal.fiberInclusion
  have hl : e.inv ≫ pullback.fst f g = q := by
    have h := a.inv.w
    change e.inv ≫ pullback.fst f g = q ≫ 𝟙 _ at h
    simpa only [Category.comp_id] using h
  let z := OriginalFinalSectors.exceptionalZeroIso
  have H : IsPullback q (e.inv ≫ OriginalExceptionalFinal.fiberChart c ≫ z.inv)
      f (pullback.fst (OriginalFinalSectors.parameter none) (polynomialZeroLocusι ℂ)) := by
    refine (IsPullback.of_hasPullback f g).of_iso' e.symm (Iso.refl _) z (Iso.refl _) ?_ ?_ ?_ ?_
    · exact hl.trans (Category.comp_id q).symm
    · let s := OriginalExceptionalFinal.fiberChart c
      change e.inv ≫ s = (e.inv ≫ s ≫ z.inv) ≫ z.hom
      exact ((Category.assoc e.inv (s ≫ z.inv) z.hom).trans
        (congrArg (fun m => e.inv ≫ m) ((Category.assoc s z.inv z.hom).trans
          ((congrArg (fun m => s ≫ m) z.inv_hom_id).trans (Category.comp_id s))))).symm
    · exact (Category.id_comp f).trans (Category.comp_id f).symm
    · let p := pullback.fst (OriginalFinalSectors.parameter none) (polynomialZeroLocusι ℂ)
      exact OriginalFinalSectors.exceptionalZeroIso_projection.trans (Category.comp_id p).symm
  let j := OriginalFinalCentralFiber.sectorι (none : OriginalReducedCoverIndex)
  let s := OriginalExceptionalFinal.fiberChart c
  have hside : (e.inv ≫ s ≫ z.inv) ≫ j = OriginalFinalFiberComponents.exceptionalFiberChart c :=
    (Category.assoc e.inv (s ≫ z.inv) j).trans
      (congrArg (fun m => e.inv ≫ m) (Category.assoc s z.inv j))
  exact hside ▸ H.paste_vert (sector_square none)

theorem exceptional_component_ideal (c : Fin 16) (C : irreducibleComponents ZeroFiber) :
    (componentIdeal C).comap (exceptionalChart c) =
      specIdealSheafOfIdeal (OriginalFinalFiberComponents.exceptionalTrace c C) := by
  exact @component_trace _ _ _ (exceptionalChart c) (exceptionalChart_open c)
    (OriginalFinalFiberComponents.exceptionalFiberChart c) (exceptionalFiberChart_square c) C

theorem fiber_kernel_eq_component_intersection :
    fiberι.ker = ⨅ C : irreducibleComponents ZeroFiber, componentIdeal C := by
  letI := OriginalFinalCentralFiber.reduced
  have hrad : fiberι.ker.radical = fiberι.ker := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [radical_ideal, Scheme.Hom.ker_apply]
    exact (Ideal.isRadical_bot.comap (fiberι.app U).hom).radical
  have hsup : fiberι.ker.support = ⨆ C : irreducibleComponents ZeroFiber, componentClosed C := by
    apply le_antisymm
    · intro x hx
      change x ∈ (fiberι.ker.support : Set Model) at hx
      rw [Scheme.Hom.support_ker, fiberι.isClosedEmbedding.isClosed_range.closure_eq] at hx
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨C, hC, hy⟩ := Set.mem_sUnion.mp
        (show y ∈ ⋃₀ irreducibleComponents ZeroFiber by rw [sUnion_irreducibleComponents]; trivial)
      exact (le_iSup componentClosed ⟨C, hC⟩) ⟨y, hy, rfl⟩
    · apply iSup_le
      intro C
      rintro x ⟨y, -, rfl⟩
      change fiberι y ∈ (fiberι.ker.support : Set Model)
      rw [Scheme.Hom.support_ker]
      exact subset_closure ⟨y, rfl⟩
  rw [← hrad, ← vanishingIdeal_support, hsup, vanishingIdeal_iSup]
  rfl

end OriginalFinalFiberDescent
end
end E11Paper1

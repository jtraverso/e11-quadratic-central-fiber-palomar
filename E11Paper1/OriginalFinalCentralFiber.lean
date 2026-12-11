module

public import E11Paper1.OriginalSectorCentralFiber
public import E11Paper1.E11DescendedCentralFiberReducedness
public import E11Paper1.OriginalSectorFinalTransport

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace OriginalFinalCentralFiber
open OriginalFinalGlobalGlue (Model ι parameter)
open OriginalFinalAtlas (ZeroFiber)

abbrev fiberι : ZeroFiber ⟶ Model := pullback.fst parameter (polynomialZeroLocusι ℂ)

abbrev genericParameter := OriginalSectorGlued.parameter
abbrev genericZero (i : Fin 10) := pullback (genericParameter i) (polynomialZeroLocusι ℂ)

private def chart (i : Fin 10) (c : Fin 15) :=
  principalChartZeroFiberι (OriginalSectorGlued.root i c) (genericParameter i)
    (OriginalSectorGlued.chart i c) (OriginalSectorGlued.chart_parameter i c)

private theorem genericZero_reduced (i : Fin 10) : AlgebraicGeometry.IsReduced (genericZero i) := by
  letI (c : Fin 15) := OriginalSectorCentralFiber.chart_fiber_reduced i c
  letI (c : Fin 15) : IsOpenImmersion (chart i c) := by unfold chart; infer_instance
  apply isReduced_of_jointlyCovering _ (chart i)
  intro z
  obtain ⟨c, x, hx⟩ := OriginalSectorGlued.chart_cover i (pullback.fst (genericParameter i)
    (polynomialZeroLocusι ℂ) z)
  obtain ⟨y, hy⟩ := principalChartZeroFiberι_cover (OriginalSectorGlued.root i c)
    (genericParameter i) (OriginalSectorGlued.chart i c) (OriginalSectorGlued.chart_parameter i c) z x hx
  exact ⟨c, y, hy⟩

/-- The two Rees identifications and the generic identifications induce
parameter-preserving isomorphisms on the whole smooth-sector fibres. -/
def modelFiberIso (j : Fin 10) : OriginalFinalSectors.ZeroFiber (some j) ≅ genericZero j :=
  OriginalSectorTransport.parameterPullbackIso _ _ (OriginalFinalSectorGraphTransport.modelIso j) (by
    change (OriginalFinalSectorGraphTransport.modelIso j).hom ≫ OriginalSectorGlued.parameter j =
      OriginalFinalSectors.parameter (some j)
    rw [← OriginalSectorGlued.toGlobalQuadratic_parameter, ← Category.assoc,
      OriginalFinalSectorGraphTransport.modelIso_quadratic]
    rfl) (polynomialZeroLocusι ℂ)

/-- Reducedness of the actual literal fibre of every sector. -/
theorem sector_reduced (i : OriginalReducedCoverIndex) :
    AlgebraicGeometry.IsReduced (OriginalFinalSectors.ZeroFiber i) := by
  cases i with
  | none =>
    letI := e11UnitDescendedExceptionalCentralFiber_reduced ℂ OriginalExceptionalFinal.unit
      OriginalExceptionalFinal.coefficientHom
    exact isReduced_of_isOpenImmersion OriginalFinalSectors.exceptionalZeroIso.hom
  | some j =>
    letI := genericZero_reduced j
    exact isReduced_of_isOpenImmersion (modelFiberIso j).hom

/-- Each sector fibre is the full restriction of the literal global fibre. -/
def sectorIso (i : OriginalReducedCoverIndex) :
    pullback (ι i) fiberι ≅ OriginalFinalSectors.ZeroFiber i :=
  pullbackRightPullbackFstIso parameter (polynomialZeroLocusι ℂ) (ι i) ≪≫
    pullback.congrHom (OriginalFinalGlobalGlue.ι_parameter i) rfl

def sectorι (i : OriginalReducedCoverIndex) : OriginalFinalSectors.ZeroFiber i ⟶ ZeroFiber :=
  (sectorIso i).inv ≫ pullback.snd (ι i) fiberι

instance (i : OriginalReducedCoverIndex) : IsOpenImmersion (sectorι i) := by
  unfold sectorι
  infer_instance

@[reassoc] theorem sectorι_fiberι (i : OriginalReducedCoverIndex) :
    sectorι i ≫ fiberι = pullback.fst (OriginalFinalSectors.parameter i) (polynomialZeroLocusι ℂ) ≫ ι i := by
  rw [sectorι, Category.assoc, ← pullback.condition]
  simp only [sectorIso, Iso.trans_inv, Category.assoc, pullbackRightPullbackFstIso_inv_fst_assoc,
    pullback.congrHom_inv, pullback.lift_fst_assoc, Category.comp_id]

theorem sector_cover (z : ZeroFiber) : ∃ i y, sectorι i y = z := by
  obtain ⟨i, y, hy⟩ := OriginalFinalGlobalGlue.cover (fiberι z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
  refine ⟨i, (sectorIso i).hom w, ?_⟩
  change ((sectorIso i).hom ≫ (sectorIso i).inv ≫ _) w = z
  rw [Iso.hom_inv_id_assoc]
  exact hw

/-- The scheme-theoretic fibre at the literal parameter s = 0 of the same
globally glued modification is reduced. -/
theorem reduced : AlgebraicGeometry.IsReduced ZeroFiber := by
  letI (i : OriginalReducedCoverIndex) := sector_reduced i
  exact isReduced_of_jointlyCovering _ sectorι sector_cover

end OriginalFinalCentralFiber
end
end E11Paper1

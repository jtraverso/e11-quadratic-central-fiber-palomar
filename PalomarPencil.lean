module

public import PalomarStatement
public import E11Paper1.OriginalPencilGlobalSourceConsumer
public import E11Paper1.OriginalExceptionalGlobalCoverage

@[expose] public section

/-! Identification of the independently specified pencil with the actual
global pencil used by the quadratic construction. -/
namespace E11Palomar

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open E11Paper1

set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

local instance solutionChartRing (i : Fin 11) : CommRing (ChartRing i) :=
  Ideal.Quotient.commRing (Ideal.span {pencilEquation i})

private theorem overlapLeft_eq (i j : Fin 11) :
    overlapLeft i j = originalPencilSchemeLeft i j := by
  have h : overlapLeftHom i j =
      (show ChartRing i →+* OverlapRing i j from originalPencilOverlapLeftHom i j) := by
    apply RingHom.ext
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk (Ideal.span {(pencilEquation i).map (faceLeft i j)}) (f.map (faceLeft i j)) =
      originalPencilOverlapLeftHom i j (Ideal.Quotient.mk _ f)
    exact (originalPencilOverlapLeftHom_mk i j f).symm
  exact congrArg (fun g : ChartRing i →+* OverlapRing i j =>
    Spec.map (CommRingCat.ofHom (R := ChartRing i) (S := OverlapRing i j) g)) h

private theorem overlapRight_eq (i j : Fin 11) :
    overlapRight i j = originalPencilSchemeRight i j := by
  have h : overlapRightHom i j =
      (show ChartRing j →+* OverlapRing i j from originalPencilOverlapRightHom i j) := by
    apply RingHom.ext
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk (Ideal.span {(pencilEquation i).map (faceLeft i j)}) (f.map (faceRight i j)) =
      originalPencilOverlapRightHom i j (Ideal.Quotient.mk _ f)
    exact (originalPencilOverlapRightHom_mk i j f).symm
  exact congrArg (fun g : ChartRing j →+* OverlapRing i j =>
    Spec.map (CommRingCat.ofHom (R := ChartRing j) (S := OverlapRing i j) g)) h

def originalPencil : Pencil where
  scheme := OriginalPencilGlobalFamily
  parameter := originalPencilGlobalFamilyParameter
  chart := originalPencilGlobalFamilyChart
  openChart := originalPencilGlobalFamilyChart_isOpenImmersion
  stalkIso i p :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (originalPencilGlobalFamilyChart_isOpenImmersion i)).2 p
  cover := originalPencilGlobalCompleteGate.gluing.glueData.ι_jointly_surjective
  overParameter := originalPencilGlobalFamilyChart_over_complex_parameter
  overlap i j := by
    rw [overlapLeft_eq, overlapRight_eq]
    exact originalPencil_glue_isPullback originalPencilGlobalCompleteGate.gluing i j

theorem quadraticChartInclusion_eq (i : Fin 11) :
    quadraticChartInclusion originalPencil i =
      originalPencilGlobalQuadraticChartι i := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (originalPencilGlobalQuadraticChartι_projection i).symm
  · exact (pullback.lift_snd _ _ _).trans (originalPencilGlobalQuadraticChartι_parameter i).symm

/-- Coverage of the locus where the exceptional sparse coefficient vanishes
in the quadratic base change of the independently specified pencil. -/
theorem exceptional_bZero_coverage
    (z : QuadraticFamily originalPencil) (p : PrimeSpectrum (ChartRing 0))
    (hp : originalPencil.chart 0 p = quadraticProjection originalPencil z)
    (hb : exceptionalSparseValue ∈ p.asIdeal) :
    ∃ j : Fin 10, ∃ y, quadraticChartInclusion originalPencil j.succ y = z := by
  obtain ⟨j, a, ha⟩ := originalExceptionalBZero_in_smooth_original p hb
  have hBase : originalReducedCoverι (some j) a = originalPencilGlobalQuadraticProjection z :=
    ha.trans hp
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback a z hBase
  let e := originalReducedQuadraticSmoothIso j
  refine ⟨j, e.hom w, ?_⟩
  have h := congrArg (fun m => m (e.hom w)) (quadraticChartInclusion_eq j.succ)
  have he := congrArg (fun m => m w) (originalReducedQuadraticSmoothIso_chart j)
  exact h.trans ((Scheme.Hom.comp_apply e.hom (originalPencilGlobalQuadraticChartι j.succ) w).symm.trans
    (he.trans hw))

end
end E11Palomar

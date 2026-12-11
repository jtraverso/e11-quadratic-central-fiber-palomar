module

public import E11Paper1.RetainedReesCrossImages

@[expose] public section

/-! Unit-B reduction for the existing exceptional/smooth overlap obligation.
All scheme points of the actual smooth graph source are considered; no s is inverted. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace OriginalSectorUnitSparse
open OriginalSectorGraphEmbeddings

local instance (i : Fin 10) (c : Fin 15) : CommRing ((input i).A c) := (input i).instA c

def sparseChart : Fin 15 → Fin 8 := ![0,1,2,3,4,5,6,7,3,1,6,2,3,3,2]
def sparseIndex (c : Fin 15) : Fin 15 := OriginalSectorSparseLattice.index (sparseChart c)
def bWeight (c : Fin 15) (l : Fin 5) : ℕ := (UniversalSectorFan.ray c l 4).toNat

theorem b_separator (c : Fin 15) :
    UniversalSectorFan.separator c (bWeight c) = UniversalSectorFan.character 5 := by
  fin_cases c <;> decide +kernel

theorem sparse_weight (c : Fin 15) (l : Fin 5) :
    UniversalSectorFan.weight c (sparseIndex c) l ≤ bWeight c l := by
  fin_cases c <;> fin_cases l <;> decide +kernel

theorem b_denominator (c : Fin 15) :
    UniversalSectorFan.monomialDenominator c (bWeight c) = UniversalSectorFan.charMonomial c 5 := by
  unfold UniversalSectorFan.monomialDenominator UniversalSectorFan.charMonomial
  congr 1
  exact Subtype.ext (b_separator c)

def bValue (i : Fin 10) (c : Fin 15) : OriginalSectorGlued.ChartRing i c :=
  Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial c 5)

theorem bValue_literal (i : Fin 10) (c : Fin 15) :
    bValue i c = opIncSparse i (OriginalSectorGlued.originalX i c) := OriginalSectorGlued.graph_zero i c

theorem original_sparse_value (i : Fin 10) (c : Fin 15) :
    OriginalSectorGlued.rawChartHom i c
      (Ideal.Quotient.mk _ (Polynomial.C (originalPencilSmoothSparsePolynomial i))) = bValue i c := by
  rw [OriginalSectorGlued.rawChartHom, opIncPencilHom_coefficient]
  exact (bValue_literal i c).symm

theorem separator_dvd_b (i : Fin 10) (c : Fin 15) :
    (input i).g c (sparseIndex c) ∣ bValue i c := by
  obtain ⟨f, hf⟩ := RetainedReesCrossImages.denominator_dvd c _ _ (sparse_weight c)
  refine ⟨Ideal.Quotient.mk _ f, ?_⟩
  change Ideal.Quotient.mk _ (UniversalSectorFan.charMonomial c 5) =
    Ideal.Quotient.mk _ (UniversalSectorFan.monomialDenominator c _) * Ideal.Quotient.mk _ f
  let π : UniversalSectorFan.A c →+* OriginalSectorGlued.ChartRing i c :=
    Ideal.Quotient.mk (Ideal.span {OriginalSectorGlued.graphEquation i c})
  exact (congrArg π ((b_denominator c).symm.trans hf)).trans (map_mul π _ _)

/-- All scheme points over B != 0, including those with s=0. -/
theorem point_in_sparse (i : Fin 10) (c : Fin 15)
    (a : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)))
    (hB : bValue i c ∉ a.asIdeal) :
    OriginalSectorGlued.chart i c a ∈ Set.range (OriginalSectorGlued.chart i (sparseIndex c)) := by
  have hy : (input i).g c (sparseIndex c) ∉ a.asIdeal := by
    intro hh
    obtain ⟨f, hf⟩ := separator_dvd_b i c
    let g : OriginalSectorGlued.ChartRing i c := (input i).g c (sparseIndex c)
    let b : OriginalSectorGlued.ChartRing i c := f
    have hg : g ∈ a.asIdeal := hh
    have hmul := a.asIdeal.mul_mem_left b hg
    have hh' : bValue i c = b * g := hf.trans (mul_comm g b)
    exact hB (hh'.symm ▸ hmul)
  have hr : a ∈ Set.range ((input i).f c (sparseIndex c)) := by
    change a ∈ Set.range (localizationAwaySpecι _ ((input i).g c (sparseIndex c)))
    rw [range_localizationAwaySpecι]
    exact hy
  obtain ⟨u, hu⟩ := hr
  refine ⟨((input i).t c (sparseIndex c) ≫ (input i).f (sparseIndex c) c) u, ?_⟩
  have h := congrArg (fun f => f u) (RetainedReesR.actualGraph_pair_isPullback i c (sparseIndex c)).w
  change OriginalSectorGlued.chart i c ((input i).f c (sparseIndex c) u) =
    OriginalSectorGlued.chart i (sparseIndex c)
      (((input i).t c (sparseIndex c) ≫ (input i).f (sparseIndex c) c) u) at h
  exact h.symm.trans (congrArg (OriginalSectorGlued.chart i c) hu)

theorem unit_sparse_cover (i : Fin 10) (c : Fin 15)
    (a : Spec (CommRingCat.of (OriginalSectorGlued.ChartRing i c)))
    (hB : bValue i c ∉ a.asIdeal) :
    ∃ j : Fin 8, OriginalSectorGlued.chart i c a ∈
      Set.range (OriginalSectorGlued.chart i (OriginalSectorSparseLattice.index j)) :=
  ⟨sparseChart c, point_in_sparse i c a hB⟩

end OriginalSectorUnitSparse
end
end E11Paper1

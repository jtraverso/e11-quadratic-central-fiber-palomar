module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourPModel

@[expose] public section

/-! All-point coverage of the actual sector-4 graph by the four independent
retained components. No compatibility between different components is assumed
or concluded here. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesCover

private theorem chart_range_le {U V A X : Scheme} (e : U ⟶ V) [IsIso e]
    (a : U ⟶ A) (f : A ⟶ X) (g : V ⟶ X) (h : a ≫ f = e ≫ g) :
    Set.range g ⊆ Set.range f := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := Scheme.Hom.surjective e y
  refine ⟨a z, ?_⟩
  calc
    f (a z) = (a ≫ f) z := rfl
    _ = (e ≫ g) z := congrArg (fun k => k z) h
    _ = g y := congrArg g hz

theorem sparse_chart_range (c : Fin 8) :
    Set.range (OriginalSectorGlued.chart 3 (OriginalSectorSparseLattice.index c)) ⊆
      Set.range RetainedReesSparse.sparseReesToGraph := by
  letI := isIso_spec_ringEquiv (RetainedReesSparse.chartIso c).toRingEquiv
  exact chart_range_le _ _ _ _ (RetainedReesSparse.sparseReesToGraph_chart c)

theorem p_chart_range (c : BZeroSSChart) :
    Set.range (OriginalSectorGlued.chart 3 (RetainedReesP.index c)) ⊆
      Set.range RetainedReesP.reesToGraph := by
  letI := isIso_spec_ringEquiv (RetainedReesP.chartIso c).toRingEquiv
  exact chart_range_le _ _ _ _ (RetainedReesP.reesChart_toGraph c)

theorem q_chart_range : Set.range (OriginalSectorGlued.chart 3 12) ⊆
    Set.range RetainedReesQ.toGraph := by
  let e := Spec.map (CommRingCat.ofHom RetainedReesQ.actualChartIso.toRingHom)
  letI := isIso_spec_ringEquiv RetainedReesQ.actualChartIso.toRingEquiv
  exact chart_range_le e (𝟙 _) _ _ (Category.id_comp _)

theorem rw_chart_range : Set.range (OriginalSectorGlued.chart 3 13) ⊆
    Set.range RetainedReesR.reesToGraph := by
  exact @chart_range_le _ _ _ _ _
    (isIso_spec_ringEquiv (RetainedReesR.chartIso .w).toRingEquiv) _ _ _
    RetainedReesR.reesChartW_toGraph

theorem rs_chart_range : Set.range (OriginalSectorGlued.chart 3 14) ⊆
    Set.range RetainedReesR.reesToGraph := by
  exact @chart_range_le _ _ _ _ _
    (isIso_spec_ringEquiv (RetainedReesR.chartIso .s).toRingEquiv) _ _ _
    RetainedReesR.reesChartS_toGraph

/-- Every scheme point, including the exceptional locus and s=0. -/
theorem jointly_surjective (x : OriginalSectorGlued.Model 3) :
    x ∈ Set.range RetainedReesSparse.sparseReesToGraph ∨
    x ∈ Set.range RetainedReesP.reesToGraph ∨
    x ∈ Set.range RetainedReesQ.toGraph ∨
    x ∈ Set.range RetainedReesR.reesToGraph := by
  obtain ⟨c, y, rfl⟩ := OriginalSectorGlued.chart_cover 3 x
  fin_cases c
  · exact Or.inl (sparse_chart_range 0 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 1 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 2 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 3 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 4 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 5 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 6 ⟨y, rfl⟩)
  · exact Or.inl (sparse_chart_range 7 ⟨y, rfl⟩)
  · exact Or.inr (Or.inl (p_chart_range .u1 ⟨y, rfl⟩))
  · exact Or.inr (Or.inl (p_chart_range .u2 ⟨y, rfl⟩))
  · exact Or.inr (Or.inl (p_chart_range .u3 ⟨y, rfl⟩))
  · exact Or.inr (Or.inl (p_chart_range .u4 ⟨y, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (q_chart_range ⟨y, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (rw_chart_range ⟨y, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (rs_chart_range ⟨y, rfl⟩)))

/-- The cover uses the independent Rees sources, with Q unchanged. -/
def source : Fin 4 → Scheme
  | 0 => BZeroSpReesBlowup
  | 1 => PIRMod
  | 2 => BZeroChart1QuadChart .thirdX2
  | 3 => BZeroReesBlowup

def map : (i : Fin 4) → source i ⟶ OriginalSectorGlued.Model 3
  | 0 => RetainedReesSparse.sparseReesToGraph
  | 1 => RetainedReesP.reesToGraph
  | 2 => RetainedReesQ.toGraph
  | 3 => RetainedReesR.reesToGraph

instance (i : Fin 4) : IsOpenImmersion (map i) := by
  fin_cases i
  · exact inferInstanceAs (IsOpenImmersion RetainedReesSparse.sparseReesToGraph)
  · exact inferInstanceAs (IsOpenImmersion RetainedReesP.reesToGraph)
  · exact inferInstanceAs (IsOpenImmersion RetainedReesQ.toGraph)
  · exact inferInstanceAs (IsOpenImmersion RetainedReesR.reesToGraph)

def openCover : (OriginalSectorGlued.Model 3).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 4) source map (fun x => by
    rcases jointly_surjective x with ⟨s, hs⟩ | ⟨p, hp⟩ | ⟨q, hq⟩ | ⟨r, hr⟩
    · exact ⟨0, s, hs⟩
    · exact ⟨1, p, hp⟩
    · exact ⟨2, q, hq⟩
    · exact ⟨3, r, hr⟩)

end RetainedReesCover
end
end E11Paper1.Chart4

module

public import E11Paper1.OriginalExceptionalFaceCoverData

@[expose] public section

/-! Whole scheme-point coverage of the ACTUAL glued exceptional toric source
on the original gamma-open, by the four selected boundary-face opens. -/
namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalExceptionalRawWholeFaceCover
open OriginalExceptionalFaceCoverData OriginalExceptionalFaceLattice OriginalExceptionalActualFace
abbrev G := e11ExceptionalSchemeGlueData ℂ

def originalConeHom := (e11QuadraticCoefficientToConeHom ℂ).comp originalE11ConeAlgebraEquiv.toRingHom

def originalMap : G.glued ⟶ Spec (CommRingCat.of (OriginalPencilConeAlgebra 0)) :=
  e11ExceptionalSubdivisionMap ℂ ≫ Spec.map (CommRingCat.ofHom originalConeHom)

def chartHom (i : Fin 16) : OriginalPencilConeAlgebra 0 →+* Ring i :=
  (e11ExceptionalSubdivisionCoordinateHom ℂ i).comp originalConeHom

@[reassoc]
theorem chart_original (i : Fin 16) : G.ι i ≫ originalMap = Spec.map (CommRingCat.ofHom (chartHom i)) := by
  rw [originalMap, e11ExceptionalSubdivisionMap_chart_assoc]
  change Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom ℂ i)) ≫
    Spec.map (CommRingCat.ofHom originalConeHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem chart_gamma (k : Fin 4) (i : Fin 16) :
    chartHom i (OriginalExceptionalCommonPrincipalOpen.gamma k) = chartGamma k i := by
  change e11ExceptionalSubdivisionCoordinateHom ℂ i (e11QuadraticCoefficientToConeHom ℂ
    (originalE11ConeAlgebraEquiv (AddMonoidAlgebra.single (originalPencilDualGenerator 0 k) 1))) = _
  rw [OriginalExceptionalFaceCoefficients.actual_coefficient_single]
  rfl

theorem chart_notMem (k : Fin 4) (x : G.glued)
    (hx : OriginalExceptionalCommonPrincipalOpen.gamma k ∉ (originalMap x).asIdeal)
    (i : Fin 16) (a : Spec (CommRingCat.of (Ring i))) (ha : G.ι i a = x) :
    chartGamma k i ∉ a.asIdeal := by
  have h := congrArg (fun f => f a) (chart_original i)
  change originalMap (G.ι i a) = Spec.map (CommRingCat.ofHom (chartHom i)) a at h
  rw [← ha, h] at hx
  change chartHom i (OriginalExceptionalCommonPrincipalOpen.gamma k) ∉ a.asIdeal at hx
  rwa [chart_gamma] at hx

theorem move_to_selected (k : Fin 4) (i : Fin 16)
    (a : Spec (CommRingCat.of (Ring i))) (hgamma : chartGamma k i ∉ a.asIdeal) :
    ∃ b : Spec (CommRingCat.of (Ring (exceptionalIndex k (selector k i)))),
      G.ι (exceptionalIndex k (selector k i)) b = G.ι i a := by
  let j := exceptionalIndex k (selector k i)
  have hf := face_notMem k i (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j))
    (fun l hl => overlap_positive k i l hl) a hgamma
  have hr : a ∈ Set.range (e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex i)
      (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j))) := by
    change a ∈ Set.range (localizationAwaySpecι (Ring i) _)
    rw [range_localizationAwaySpecι]
    exact hf
  obtain ⟨b,hb⟩ := hr
  let e := e11ToricOverlapIso ℂ (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
  let u : G.V (i,j) := e.inv b
  have he : e.inv ≫ G.f i j = e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex i)
      (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)) := by
    change e.inv ≫ (e11ToricSchemeGlueData ℂ).f _ _ = _
    rw [← e11ToricOverlapIso_hom_faceOpenι]
    exact e.inv_hom_id_assoc _
  have hu : G.f i j u = a := (congrArg (fun f => f b) he).trans hb
  refine ⟨(G.t i j ≫ G.f j i) u, ?_⟩
  have h := congrArg (fun f => f u) (G.glue_condition i j)
  exact h.trans (congrArg (G.ι i) hu)

def faceToGlued (k f : Fin 4) :
    E11AffineChartFaceOpen ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace ⟶ G.glued :=
  e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace ≫
    G.ι (exceptionalIndex k f)

instance (k f : Fin 4) : IsOpenImmersion (faceToGlued k f) := by
  exact @IsOpenImmersion.comp _ _ _
    (e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace)
    (G.ι (exceptionalIndex k f))
    (e11AffineChartFaceOpen_isOpenImmersion ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace)
    (G.ι_isOpenImmersion (exceptionalIndex k f))

/-- All points over gamma != 0, with no condition on the root parameter. -/
theorem whole_cover (k : Fin 4) (x : G.glued)
    (hx : OriginalExceptionalCommonPrincipalOpen.gamma k ∉ (originalMap x).asIdeal) :
    ∃ f : Fin 4, ∃ y, faceToGlued k f y = x := by
  obtain ⟨i,a,ha⟩ := G.ι_jointly_surjective x
  obtain ⟨b,hb⟩ := move_to_selected k i a (chart_notMem k x hx i a ha)
  let f := selector k i
  have hbx : G.ι (exceptionalIndex k f) b = x := hb.trans ha
  have hg := chart_notMem k x hx (exceptionalIndex k f) b hbx
  have hf := face_notMem k (exceptionalIndex k f) boundaryFace
    (fun l hl => boundary_positive k f l hl) b hg
  have hr : b ∈ Set.range (e11AffineChartFaceOpenι ℂ (e11ExceptionalChartIndex (exceptionalIndex k f)) boundaryFace) := by
    change b ∈ Set.range (localizationAwaySpecι (Ring (exceptionalIndex k f)) _)
    rw [range_localizationAwaySpecι]
    exact hf
  obtain ⟨y,hy⟩ := hr
  refine ⟨f,y,?_⟩
  change G.ι (exceptionalIndex k f) (e11AffineChartFaceOpenι ℂ _ boundaryFace y) = x
  rw [hy]
  exact hbx

end OriginalExceptionalRawWholeFaceCover
end
end E11Paper1

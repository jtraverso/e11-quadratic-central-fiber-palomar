module

public import E11Paper1.OriginalPencilFacePencilOpen
public import E11Paper1.SmoothPatternGlueData
public import E11Paper1.SmoothTwoOriginalFiberSquare

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

/- Frozen literal objects and required conclusions, NOT assumed proofs.
The remote task must construct the gates unconditionally. -/
abbrev OriginalPencilSchemeChart (i : Fin 11) :=
  Spec (CommRingCat.of (OriginalPencilChartAlgebra i))

abbrev OriginalPencilSchemeOverlap (i j : Fin 11) :=
  Spec (CommRingCat.of (OriginalPencilOverlapAlgebra i j))

abbrev originalPencilSchemeLeft (i j : Fin 11) :=
  Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra i)
    (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapLeftHom i j))

abbrev originalPencilSchemeRight (i j : Fin 11) :=
  Spec.map (CommRingCat.ofHom (R := OriginalPencilChartAlgebra j)
    (S := OriginalPencilOverlapAlgebra i j) (originalPencilOverlapRightHom i j))

structure OriginalPencilGluingGate where
  transition : ∀ i j : Fin 11, OriginalPencilSchemeOverlap i j ≅ OriginalPencilSchemeOverlap j i
  right_triangle : ∀ i j, (transition i j).hom ≫ originalPencilSchemeLeft j i =
    originalPencilSchemeRight i j
  diagonal : ∀ i, IsIso (originalPencilSchemeLeft i i)
  transition_self : ∀ i, (transition i i).hom = 𝟙 _
  tripleLift : ∀ i j k : Fin 11,
    pullback (originalPencilSchemeLeft i j) (originalPencilSchemeLeft i k) ⟶
      pullback (originalPencilSchemeLeft j k) (originalPencilSchemeLeft j i)
  triple_triangle : ∀ i j k, tripleLift i j k ≫ pullback.snd _ _ =
    pullback.fst _ _ ≫ (transition i j).hom
  triple_cocycle : ∀ i j k, tripleLift i j k ≫ tripleLift j k i ≫
    tripleLift k i j = 𝟙 _

def OriginalPencilGluingGate.glueData (g : OriginalPencilGluingGate) : Scheme.GlueData where
  J := Fin 11
  U := OriginalPencilSchemeChart
  V ij := OriginalPencilSchemeOverlap ij.1 ij.2
  f := originalPencilSchemeLeft
  f_mono i j := @IsOpenImmersion.mono _ _ (originalPencilSchemeLeft i j)
    (originalPencilOverlapLeftHom_isOpenImmersion i j)
  f_id := g.diagonal
  f_open := originalPencilOverlapLeftHom_isOpenImmersion
  t i j := (g.transition i j).hom
  t_id := g.transition_self
  t' := g.tripleLift
  t_fac := g.triple_triangle
  cocycle := g.triple_cocycle

structure OriginalPencilParameterGate (g : OriginalPencilGluingGate) where
  parameter : g.glueData.glued ⟶ Spec (CommRingCat.of (Polynomial ℂ))
  chart_parameter : ∀ i, g.glueData.ι i ≫ parameter = originalPencilChartToParameterSpec i

structure OriginalPencilIntersectionGate (g : OriginalPencilGluingGate) where
  iso : ∀ i j : Fin 11,
    OriginalPencilSchemeOverlap i j ≅ pullback (g.glueData.ι i) (g.glueData.ι j)
  fst_eq : ∀ i j, (iso i j).hom ≫ pullback.fst _ _ = originalPencilSchemeLeft i j
  snd_eq : ∀ i j, (iso i j).hom ≫ pullback.snd _ _ = originalPencilSchemeRight i j

abbrev OriginalPencilGlobalZeroFiber (g : OriginalPencilGluingGate)
    (p : OriginalPencilParameterGate g) := pullback p.parameter (polynomialZeroLocusι ℂ)

abbrev OriginalPencilChartZeroFiber (i : Fin 11) :=
  pullback (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ)

structure OriginalPencilFiberGate (g : OriginalPencilGluingGate)
    (p : OriginalPencilParameterGate g) where
  chartMap : ∀ i, OriginalPencilChartZeroFiber i ⟶ OriginalPencilGlobalZeroFiber g p
  chart_fst : ∀ i, chartMap i ≫ pullback.fst _ _ =
    pullback.fst (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ) ≫ g.glueData.ι i
  chart_snd : ∀ i, chartMap i ≫ pullback.snd _ _ =
    pullback.snd (originalPencilChartToParameterSpec i) (polynomialZeroLocusι ℂ)
  chart_open : ∀ i, IsOpenImmersion (chartMap i)
  cartesian : ∀ i, IsPullback (pullback.fst (originalPencilChartToParameterSpec i)
    (polynomialZeroLocusι ℂ)) (chartMap i) (g.glueData.ι i) (pullback.fst _ _)
  covers : ∀ x : (OriginalPencilGlobalZeroFiber g p).carrier,
    ∃ (i : Fin 11) (y : (OriginalPencilChartZeroFiber i).carrier), chartMap i y = x

structure OriginalPencilGlobalCompleteGate where
  gluing : OriginalPencilGluingGate
  parameter : OriginalPencilParameterGate gluing
  intersections : OriginalPencilIntersectionGate gluing
  fiber : OriginalPencilFiberGate gluing parameter

end
end E11Paper1

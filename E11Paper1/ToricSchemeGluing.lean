module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-!
# Scheme-theoretic gluing for the toric atlas

This file isolates the general local-to-global argument needed by T1.  Once
the affine toric charts and their overlap identifications have been organized
as `Scheme.GlueData`, compatible morphisms from the charts glue to a morphism
from the global scheme.  Smoothness then follows from smoothness on the open
cover supplied by the glue data.
-/

/-- Compatible morphisms out of the charts of scheme glue data induce a
global morphism out of the glued scheme. -/
noncomputable def glueCompatibleMorphisms
    (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (g : ∀ i, D.U i ⟶ S)
    (compatible : ∀ i j,
      D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) :
    D.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact g
  · rintro ⟨i, j⟩
    change D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j
    exact compatible i j

@[simp, reassoc]
theorem ι_glueCompatibleMorphisms
    (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (g : ∀ i, D.U i ⟶ S)
    (compatible : ∀ i j,
      D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j)
    (i : D.J) :
    D.ι i ≫ glueCompatibleMorphisms D g compatible = g i :=
  Multicoequalizer.π_desc _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from a glued scheme is smooth when its restrictions to every
chart in the canonical open cover are smooth. -/
theorem smooth_of_smooth_chart_restrictions
    (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (f : D.glued ⟶ S)
    (smoothOnCharts : ∀ i, Smooth (D.ι i ≫ f)) :
    Smooth f := by
  exact IsZariskiLocalAtSource.of_openCover
    (P := @Smooth.{u}) D.openCover smoothOnCharts

/-- Compatible smooth chart morphisms glue to a smooth global morphism. -/
theorem smooth_glueCompatibleMorphisms
    (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (g : ∀ i, D.U i ⟶ S)
    (compatible : ∀ i j,
      D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j)
    (smoothOnCharts : ∀ i, Smooth (g i)) :
    Smooth (glueCompatibleMorphisms D g compatible) := by
  apply smooth_of_smooth_chart_restrictions D
  intro i
  rw [ι_glueCompatibleMorphisms D g compatible i]
  exact smoothOnCharts i

end E11Paper1

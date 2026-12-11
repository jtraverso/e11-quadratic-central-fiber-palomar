module

public import E11Paper1.AffinePrincipalZeroFiber
public import E11Paper1.E11ToricSNCBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u v

/-!
# Local toroidal models over an actual base parameter

These statements apply to a scheme equipped with a map to the affine line.
They require chart maps over that parameter, not merely compatibility of
the principal boundary ideals. An instance for the manuscript's normalized
quadratic family is still a separate construction.
-/

/-- The affine-line zero locus, with its scheme structure. -/
def polynomialZeroLocusι (R : Type u) [CommRing R] :
    Spec (CommRingCat.of (Polynomial R ⧸
      Ideal.span {(Polynomial.X : Polynomial R)})) ⟶
    Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (Ideal.span {(Polynomial.X : Polynomial R)})))

/-- The local base parameter on a certified E11 chart. -/
def e11AffineChartParameterMap (R : Type u) [CommRing R]
    (i : E11AffineChartIndex) :
    e11AffineChart R i ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
    (unimodularAffineToricBoundaryElement R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))))

/-- Forgetting the parameter recovers the chart's coefficient-ring map. -/
theorem e11AffineChartParameterMap_structureMap
    (R : Type u) [CommRing R] (i : E11AffineChartIndex) :
    e11AffineChartParameterMap R i ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
      e11AffineChartStructureMap R i := by
  unfold e11AffineChartParameterMap e11AffineChartStructureMap
    unimodularAffineToricChartStructureMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp [principalParameterHom]

/-- Pulling a chart boundary back along any map is the zero fibre of the
composite local parameter. The scheme isomorphism retains multiplicities. -/
def e11LocalZeroFiberIso {R : Type u} [CommRing R]
    (i : E11AffineChartIndex) {U : Scheme.{u}} (q : U ⟶ e11AffineChart R i) :
    pullback q (e11AffineChartBoundaryι R i) ≅
      pullback (q ≫ e11AffineChartParameterMap R i) (polynomialZeroLocusι R) := by
  have hchart := unimodularAffineToricBoundary_isZeroFiber R
    (e11AffineChartMatrix i) (e11AffineChartMatrix_det_isUnit i)
  have h := ((IsPullback.of_hasPullback q
    (e11AffineChartBoundaryι R i)).flip.paste_horiz hchart.flip).flip
  exact h.isoPullback

@[reassoc (attr := simp)]
theorem e11LocalZeroFiberIso_hom_fst {R : Type u} [CommRing R]
    (i : E11AffineChartIndex) {U : Scheme.{u}} (q : U ⟶ e11AffineChart R i) :
    (e11LocalZeroFiberIso i q).hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  dsimp only [e11LocalZeroFiberIso]
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of an actual total space follows from an open cover with
etale maps to the certified charts commuting with the actual base parameter.
No smoothness conclusion or identification with the ambient glued fan is
assumed. -/
theorem e11_totalSpace_smooth_of_etale_parameter_charts
    (R : Type u) [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial R)))
    (cover : Scheme.OpenCover.{v, u} X)
    (index : cover.I₀ → E11AffineChartIndex)
    (q : ∀ j, cover.X j ⟶ e11AffineChart R (index j))
    (etaleOnCharts : ∀ j, Etale (q j))
    (overParameter : ∀ j, cover.f j ≫ f =
      q j ≫ e11AffineChartParameterMap R (index j)) :
    Smooth (f ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.C : R →+* Polynomial R))) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) cover
  intro j
  rw [← Category.assoc, overParameter, Category.assoc,
    e11AffineChartParameterMap_structureMap]
  letI : Etale (q j) := etaleOnCharts j
  letI : Smooth (e11AffineChartStructureMap R (index j)) :=
    e11AffineChart_structureMap_smooth R (index j)
  infer_instance

/-- The actual global central fibre, restricted to a neighbourhood with
a chart map over the parameter, is the pullback of that chart's boundary.
The comparison is derived from the fibre square, not assumed separately. -/
def e11CentralFiberRestrictionIso {R : Type u} [CommRing R]
    {X U : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial R))) (u : U ⟶ X)
    (i : E11AffineChartIndex) (q : U ⟶ e11AffineChart R i)
    (overParameter : u ≫ f = q ≫ e11AffineChartParameterMap R i) :
    pullback u (pullback.fst f (polynomialZeroLocusι R)) ≅
      pullback q (e11AffineChartBoundaryι R i) :=
  pullbackRightPullbackFstIso f (polynomialZeroLocusι R) u ≪≫
    pullback.congrHom overParameter rfl ≪≫ (e11LocalZeroFiberIso i q).symm

@[reassoc (attr := simp)]
theorem e11CentralFiberRestrictionIso_hom_fst {R : Type u} [CommRing R]
    {X U : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial R))) (u : U ⟶ X)
    (i : E11AffineChartIndex) (q : U ⟶ e11AffineChart R i)
    (overParameter : u ≫ f = q ≫ e11AffineChartParameterMap R i) :
    (e11CentralFiberRestrictionIso f u i q overParameter).hom ≫
      pullback.fst q (e11AffineChartBoundaryι R i) =
      pullback.fst u (pullback.fst f (polynomialZeroLocusι R)) := by
  have hinv : (e11LocalZeroFiberIso i q).inv ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact (e11LocalZeroFiberIso_hom_fst i q).symm
  simp [e11CentralFiberRestrictionIso, hinv]

end

end E11Paper1

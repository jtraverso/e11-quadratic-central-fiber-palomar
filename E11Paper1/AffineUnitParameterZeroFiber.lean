module

public import E11Paper1.E11ToricLocalFamily

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

/-- Unit multiples define the same closed subscheme as an arrow into
the ambient affine scheme. This retains the scheme structure. -/
def principalUnitZeroLocusArrowIso {A : Type u} [CommRing A] (v : Aˣ) (b : A) :
    Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {(v : A) * b})))) ≅
    Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) :=
  eqToIso (congrArg (fun I : Ideal A =>
    Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
      (Ideal.span_singleton_mul_left_unit v.isUnit b))

/-- The actual zero fibre of a unit-multiplied parameter is isomorphic
to the original principal boundary, with its ambient projection preserved. -/
def principalUnitZeroFiberArrowIso {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (v : Aˣ) (b : A) :
    Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) ((v : A) * b))))
      (polynomialZeroLocusι R)) ≅
    Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) := by
  let h := principalZeroFiber_isPullback (R := R) ((v : A) * b)
  have e : Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) ((v : A) * b))))
      (polynomialZeroLocusι R)) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(v : A) * b})))) := by
    refine Arrow.isoMk h.isoPullback.symm (Iso.refl _) ?_
    change h.isoPullback.inv ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(v : A) * b}))) =
        pullback.fst _ _ ≫ 𝟙 _
    rw [Category.comp_id, Iso.inv_comp_eq]
    exact h.isoPullback_hom_fst.symm
  exact e ≪≫ principalUnitZeroLocusArrowIso v b

/-- A genuine chart parameter may be a unit times the coordinate product.
Its scheme-theoretic central fibre is still the certified chart boundary;
literal equality of the parameters is not asserted. -/
def e11AffineChartUnitZeroFiberArrowIso (R : Type u) [CommRing R]
    (i : E11AffineChartIndex)
    (v : (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))ˣ) :
    Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        ((v : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
            (e11AffineChartMatrix_det_isUnit i)) *
          unimodularAffineToricBoundaryElement R (e11AffineChartMatrix i)
            (e11AffineChartMatrix_det_isUnit i))))) (polynomialZeroLocusι R)) ≅
    Arrow.mk (e11AffineChartBoundaryι R i) :=
  principalUnitZeroFiberArrowIso v _

def e11AffineChartUnitParameterMap (R : Type u) [CommRing R] (i : E11AffineChartIndex)
    (v : (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))ˣ) :
    e11AffineChart R i ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
    ((v : UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i)) *
      unimodularAffineToricBoundaryElement R (e11AffineChartMatrix i)
        (e11AffineChartMatrix_det_isUnit i))))

theorem e11AffineChartUnitParameterMap_structureMap (R : Type u) [CommRing R]
    (i : E11AffineChartIndex)
    (v : (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i))ˣ) :
    e11AffineChartUnitParameterMap R i v ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
      e11AffineChartStructureMap R i := by
  unfold e11AffineChartUnitParameterMap e11AffineChartStructureMap
    unimodularAffineToricChartStructureMap
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  simp [principalParameterHom]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness follows from genuine etale charts even when their actual
parameters are unit multiples. This does not assume the smoothness outcome. -/
theorem e11_totalSpace_smooth_of_etale_unit_parameter_charts
    (R : Type u) [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial R)))
    (cover : Scheme.OpenCover X)
    (index : cover.I₀ → E11AffineChartIndex)
    (v : ∀ j, (UnimodularAffineToricCoordinateRing R (e11AffineChartMatrix (index j))
      (e11AffineChartMatrix_det_isUnit (index j)))ˣ)
    (q : ∀ j, cover.X j ⟶ e11AffineChart R (index j))
    (etaleOnCharts : ∀ j, Etale (q j))
    (overParameter : ∀ j, cover.f j ≫ f =
      q j ≫ e11AffineChartUnitParameterMap R (index j) (v j)) :
    Smooth (f ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) cover
  intro j
  rw [← Category.assoc, overParameter, Category.assoc,
    e11AffineChartUnitParameterMap_structureMap]
  letI : Etale (q j) := etaleOnCharts j
  letI : Smooth (e11AffineChartStructureMap R (index j)) :=
    e11AffineChart_structureMap_smooth R (index j)
  infer_instance

end
end E11Paper1

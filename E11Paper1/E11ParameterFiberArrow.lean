module

public import E11Paper1.E11ToricLocalFamily

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- For an actual chart of a family over the parameter, the central fibre
restriction is the coordinate boundary as an arrow, not merely as a scheme. -/
def e11CentralFiberIdentityChartArrowIso
    {R : Type} [CommRing R] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of (Polynomial R))) (i : E11AffineChartIndex)
    (u : e11AffineChart R i ⟶ X)
    (overParameter : u ≫ f = e11AffineChartParameterMap R i) :
    Arrow.mk (pullback.snd (pullback.fst f (polynomialZeroLocusι R)) u) ≅
      Arrow.mk (e11AffineChartBoundaryι R i) := by
  let e := e11CentralFiberRestrictionIso f u i (𝟙 _)
    (by simpa only [Category.id_comp] using overParameter)
  let b := e11AffineChartBoundaryι R i
  have hid : pullback.snd (𝟙 _) b ≫ b = pullback.fst (𝟙 _) b := by
    simpa using (pullback.condition (f := 𝟙 _) (g := b)).symm
  have he : e.hom ≫ pullback.fst (𝟙 _) b =
      pullback.fst u (pullback.fst f (polynomialZeroLocusι R)) :=
    e11CentralFiberRestrictionIso_hom_fst _ _ _ _ _
  exact Arrow.isoMk (pullbackSymmetry _ _ ≪≫ e ≪≫ asIso (pullback.snd (𝟙 _) b))
    (Iso.refl _) (by
      simp only [Arrow.mk_hom, Arrow.mk_right, Iso.trans_hom, asIso_hom,
        Iso.refl_hom, Category.assoc, Category.comp_id]
      change (pullbackSymmetry (pullback.fst f (polynomialZeroLocusι R)) u).hom ≫
        e.hom ≫ pullback.snd (𝟙 _) b ≫ b =
          pullback.snd (pullback.fst f (polynomialZeroLocusι R)) u
      rw [hid, he, pullbackSymmetry_hom_comp_fst])

end

end E11Paper1

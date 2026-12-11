module

public import E11Paper1.E11ExceptionalSubdivisionCoordinates
public import E11Paper1.E11LocalConeQuadraticIdentification

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 800000

theorem e11ExceptionalSubdivision_overlap_single
    (R : Type) [CommRing R] (i j : Fin 16)
    (m : E11OriginalLocalDualSemigroup) (r : R) :
    e11AffineChartOverlapRingEquiv R (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)
      (algebraMap _ _ (e11ExceptionalSubdivisionCoordinateHom R i
        (AddMonoidAlgebra.single m r))) =
      algebraMap _ _ (e11ExceptionalSubdivisionCoordinateHom R j
        (AddMonoidAlgebra.single m r)) := by
  apply (e11AffineChartFaceLocalizationIntrinsicSemigroupEquiv R
    (e11ExceptionalChartIndex j)
    (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex i))).injective
  simp only [e11AffineChartOverlapRingEquiv, RingEquiv.trans_apply]
  rw [RingEquiv.apply_symm_apply,
    e11ExceptionalSubdivisionCoordinateHom_face_normalForm,
    e11ExceptionalSubdivisionCoordinateHom_face_normalForm]
  change AddMonoidAlgebra.mapDomain
    (e11AffineChartOverlapDualSemigroupEquiv (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex j)) (AddMonoidAlgebra.single _ r) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1

theorem e11ExceptionalSubdivision_overlap_ringHom
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11AffineChartOverlapRingEquiv R (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex j)).toRingHom.comp
        ((algebraMap _ _).comp (e11ExceptionalSubdivisionCoordinateHom R i)) =
      (algebraMap _ _).comp (e11ExceptionalSubdivisionCoordinateHom R j) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    exact e11ExceptionalSubdivision_overlap_single R i j 0 r
  · intro m
    exact e11ExceptionalSubdivision_overlap_single R i j m 1

def e11ExceptionalSubdivisionChartMap (R : Type) [CommRing R] (i : Fin 16) :
    e11AffineChart R (e11ExceptionalChartIndex i) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) :=
  Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom R i))

theorem e11ExceptionalSubdivision_overlap_scheme
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11AffineChartOverlapSchemeIso R (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex j)).hom ≫
        e11AffineChartFaceOpenι R (e11ExceptionalChartIndex j)
          (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex i)) ≫
        e11ExceptionalSubdivisionChartMap R j =
      e11AffineChartFaceOpenι R (e11ExceptionalChartIndex i)
        (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)) ≫
        e11ExceptionalSubdivisionChartMap R i := by
  unfold e11AffineChartOverlapSchemeIso specIsoOfRingEquiv
    e11AffineChartFaceOpenι localizationAwaySpecι e11ExceptionalSubdivisionChartMap
  change Spec.map (CommRingCat.ofHom (e11AffineChartOverlapRingEquiv R
    (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom R j)) =
    Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
      Spec.map (CommRingCat.ofHom (e11ExceptionalSubdivisionCoordinateHom R i))
  simp only [← Spec.map_comp]
  rw [Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (e11AffineChartOverlapRingEquiv R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j)).symm
      (algebraMap _ _ (e11ExceptionalSubdivisionCoordinateHom R j a)) = _
  apply (e11AffineChartOverlapRingEquiv R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j)).injective
  rw [RingEquiv.apply_symm_apply]
  exact (RingHom.congr_fun (e11ExceptionalSubdivision_overlap_ringHom R i j) a).symm

theorem e11ExceptionalSubdivision_faceTransition
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11ToricFaceTransition R (e11ExceptionalChartIndex i)
      (e11ExceptionalChartIndex j)).hom ≫
        e11AffineChartFaceOpenι R (e11ExceptionalChartIndex j)
          (e11AffineChartOverlapFace (e11ExceptionalChartIndex j) (e11ExceptionalChartIndex i)) ≫
        e11ExceptionalSubdivisionChartMap R j =
      e11AffineChartFaceOpenι R (e11ExceptionalChartIndex i)
        (e11AffineChartOverlapFace (e11ExceptionalChartIndex i) (e11ExceptionalChartIndex j)) ≫
        e11ExceptionalSubdivisionChartMap R i := by
  classical
  by_cases hij : e11ExceptionalChartIndex i = e11ExceptionalChartIndex j
  · have h : i = j := by
      apply Fin.ext
      have hv := congrArg Fin.val hij
      simp only [e11ExceptionalChartIndex] at hv
      omega
    subst j
    simp [e11ToricFaceTransition]
  · simpa [e11ToricFaceTransition, hij] using e11ExceptionalSubdivision_overlap_scheme R i j

set_option maxHeartbeats 800000 in
theorem e11ExceptionalSubdivision_chartMapsCompatible
    (R : Type) [CommRing R] (i j : Fin 16) :
    (e11ExceptionalSchemeGlueData R).f i j ≫ e11ExceptionalSubdivisionChartMap R i =
      ((e11ExceptionalSchemeGlueData R).t i j ≫
        (e11ExceptionalSchemeGlueData R).f j i) ≫ e11ExceptionalSubdivisionChartMap R j := by
  change (e11ToricSchemeGlueData R).f _ _ ≫ _ =
    ((e11ToricSchemeGlueData R).t _ _ ≫ (e11ToricSchemeGlueData R).f _ _) ≫ _
  rw [← e11ToricOverlapIso_hom_faceOpenι R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j),
    ← e11ToricOverlapIso_hom_faceOpenι R (e11ExceptionalChartIndex j)
    (e11ExceptionalChartIndex i)]
  erw [Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((e11ToricSchemeGlueData R).t _ _),
    e11ToricFaceTransition_compatible, Category.assoc]
  exact congrArg (fun f => (e11ToricOverlapIso R (e11ExceptionalChartIndex i)
    (e11ExceptionalChartIndex j)).hom ≫ f)
      (e11ExceptionalSubdivision_faceTransition R i j).symm

/-- The actual glued sixteen-chart morphism to the original singular cone.
Properness, projectivity and realization in the pencil are not asserted. -/
def e11ExceptionalSubdivisionMap (R : Type) [CommRing R] :
    (e11ExceptionalSchemeGlueData R).glued ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R E11OriginalLocalDualSemigroup)) :=
  glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R)
    (e11ExceptionalSubdivisionChartMap R) (e11ExceptionalSubdivision_chartMapsCompatible R)

@[reassoc (attr := simp)]
theorem e11ExceptionalSubdivisionMap_chart (R : Type) [CommRing R] (i : Fin 16) :
    (e11ExceptionalSchemeGlueData R).ι i ≫ e11ExceptionalSubdivisionMap R =
      e11ExceptionalSubdivisionChartMap R i := by
  unfold e11ExceptionalSubdivisionMap
  exact ι_glueCompatibleMorphisms (e11ExceptionalSchemeGlueData R)
    (e11ExceptionalSubdivisionChartMap R) (e11ExceptionalSubdivision_chartMapsCompatible R) i

theorem e11ExceptionalSubdivisionChartMap_overParameter
    (R : Type) [CommRing R] (i : Fin 16) :
    e11ExceptionalSubdivisionChartMap R i ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (e11OriginalLocalBaseMonomial R))) =
      e11AffineChartParameterMap R (e11ExceptionalChartIndex i) := by
  unfold e11ExceptionalSubdivisionChartMap e11AffineChartParameterMap
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    change (unimodularAffineToricCoordinateRingEquiv R _ _).symm
      (AddMonoidAlgebra.mapDomain (e11ExceptionalCharacterExponentHom i)
        (AddMonoidAlgebra.single 0 r)) = algebraMap R _ r
    rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    exact (unimodularAffineToricCoordinateRingEquiv R _ _).symm.commutes r
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact e11ExceptionalSubdivisionCoordinateHom_baseMonomial R i

/-- Generic descent of a commuting diagram, avoiding reduction of a large
concrete atlas while comparing its two glued morphisms. -/
theorem glueCompatibleMorphisms_comp_eq
    (D : Scheme.GlueData) {S T : Scheme} (g : ∀ i, D.U i ⟶ S)
    (hg : ∀ i j, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j)
    (h : ∀ i, D.U i ⟶ T)
    (hh : ∀ i j, D.f i j ≫ h i = (D.t i j ≫ D.f j i) ≫ h j)
    (f : S ⟶ T) (chartOver : ∀ i, g i ≫ f = h i) :
    glueCompatibleMorphisms D g hg ≫ f = glueCompatibleMorphisms D h hh := by
  apply CategoryTheory.Limits.Multicoequalizer.hom_ext
  intro i
  change D.ι i ≫ (glueCompatibleMorphisms D g hg ≫ f) =
    D.ι i ≫ glueCompatibleMorphisms D h hh
  rw [← Category.assoc]
  exact (congrArg (fun a => a ≫ f) (ι_glueCompatibleMorphisms D g hg i)).trans
    ((chartOver i).trans (ι_glueCompatibleMorphisms D h hh i).symm)

theorem e11ExceptionalSubdivisionMap_overParameter (R : Type) [CommRing R] :
    e11ExceptionalSubdivisionMap R ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (e11OriginalLocalBaseMonomial R))) = e11ExceptionalFamilyParameterMap R :=
  glueCompatibleMorphisms_comp_eq (e11ExceptionalSchemeGlueData R)
    (e11ExceptionalSubdivisionChartMap R) (e11ExceptionalSubdivision_chartMapsCompatible R)
    (fun i => e11AffineChartParameterMap R (e11ExceptionalChartIndex i))
    (e11ExceptionalSchemeGlueData_parametersCompatible R) _
    (e11ExceptionalSubdivisionChartMap_overParameter R)

/-- The glued morphism with the literal quadratic binomial spectrum as
target, obtained using the proved original-cone algebra equivalence. -/
def e11ExceptionalQuadraticSubdivisionMap (R : Type) [CommRing R] :
    (e11ExceptionalSchemeGlueData R).glued ⟶
      Spec (CommRingCat.of ((AddMonoidAlgebra R E11QuadraticFreeMonoid) ⧸
        e11QuadraticBinomialIdeal R)) :=
  e11ExceptionalSubdivisionMap R ≫
    Spec.map (CommRingCat.ofHom
      (e11OriginalLocalConeBinomialAlgebraEquiv R).symm.toRingEquiv.toRingHom)

theorem e11ExceptionalQuadraticSubdivisionMap_overParameter
    (R : Type) [CommRing R] :
    e11ExceptionalQuadraticSubdivisionMap R ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R) (e11QuadraticBaseVariable R)))) =
      e11ExceptionalFamilyParameterMap R := by
  have h : Spec.map (CommRingCat.ofHom
      (e11OriginalLocalConeBinomialAlgebraEquiv R).symm.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
          (Ideal.Quotient.mk (e11QuadraticBinomialIdeal R) (e11QuadraticBaseVariable R)))) =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (e11OriginalLocalBaseMonomial R))) := by
    rw [← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (e11OriginalLocalConeBinomialAlgebraEquiv R).symm.commutes r
    · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        principalParameterHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change (e11OriginalLocalConeBinomialAlgebraEquiv R).symm _ = _
      rw [← e11OriginalLocalConeBinomialAlgebraEquiv_baseMonomial, AlgEquiv.symm_apply_apply]
  unfold e11ExceptionalQuadraticSubdivisionMap
  rw [Category.assoc, h, e11ExceptionalSubdivisionMap_overParameter]

end
end E11Paper1

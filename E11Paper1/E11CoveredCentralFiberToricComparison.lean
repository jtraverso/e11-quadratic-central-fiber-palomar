module

public import E11Paper1.QuadraticUnitGroundZeroFiber
public import E11Paper1.E11DescendedExceptionalCentralFiberCharts

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {K B : Type} [CommRing K] [CommRing B]

/-- The zero-fibre comparison remains over the same ambient scheme after
arbitrary base change to the normalized equation. -/
def quadraticUnitGroundZeroFiberBaseChangeIso (β : K →+* B) (u : Bˣ) (q : B)
    {X : Scheme} (h : X ⟶ Spec (CommRingCat.of
      (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q)))) :
    pullback (h ≫ Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom β u q)))
      (polynomialZeroLocusι K) ≅
    pullback (h ≫ Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
      ((algebraMap B (QuadraticUnitCover u)).comp β)
      (algebraMap B (QuadraticUnitCover u) q)))) (polynomialZeroLocusι K) :=
  (pullbackRightPullbackFstIso _ _ h).symm ≪≫
    asIso (pullback.map _ _ _ _ (𝟙 X) (quadraticUnitGroundZeroFiberArrowIso β u q).hom.left
      (𝟙 _) ((Category.comp_id h).trans (Category.id_comp h).symm) (by simp)) ≪≫
    pullbackRightPullbackFstIso _ _ h

@[reassoc (attr := simp)]
theorem quadraticUnitGroundZeroFiberBaseChangeIso_hom_fst
    (β : K →+* B) (u : Bˣ) (q : B)
    {X : Scheme} (h : X ⟶ Spec (CommRingCat.of
      (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q)))) :
    (quadraticUnitGroundZeroFiberBaseChangeIso β u q h).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
  have hi : (pullbackRightPullbackFstIso
      (Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom β u q)))
      (polynomialZeroLocusι K) h).inv ≫ pullback.fst _ _ = pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact (pullbackRightPullbackFstIso_hom_fst _ _ _).symm
  unfold quadraticUnitGroundZeroFiberBaseChangeIso
  erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    pullbackRightPullbackFstIso_hom_fst]
  change _ ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  erw [pullback.lift_fst, Category.comp_id]
  exact hi

variable (K) (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- The literal covered zero fibre of s agrees with the zero fibre of
sigma, including their projections to the constructed covered model. -/
def e11UnitCoveredExceptionalCentralFiberNormalizedIso :
    e11UnitCoveredExceptionalCentralFiber K u φ ≅
      pullback (e11UnitNormalizedExceptionalParameterMap K u φ) (polynomialZeroLocusι K) :=
  pullback.congrHom (e11UnitCoveredExceptionalParameterMap_scaled K u φ) rfl ≪≫
    quadraticUnitGroundZeroFiberBaseChangeIso
      (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K))
      (pullback.snd (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u)) ≪≫
    pullback.congrHom (e11UnitNormalizedExceptionalParameterMap_equation K u φ).symm rfl

theorem pullbackCongrHom_preserves_fst {X Y Z : Scheme}
    {f g : X ⟶ Z} (h : f = g) (a : Y ⟶ Z) :
    (pullback.congrHom h (rfl : a = a)).hom ≫ pullback.fst g a = pullback.fst f a := by
  subst g
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalCentralFiberNormalizedIso_hom_fst :
    (e11UnitCoveredExceptionalCentralFiberNormalizedIso K u φ).hom ≫ pullback.fst _ _ =
      e11UnitCoveredExceptionalCentralFiberι K u φ := by
  unfold e11UnitCoveredExceptionalCentralFiberNormalizedIso
  have hp := quadraticUnitGroundZeroFiberBaseChangeIso_hom_fst
    (φ.comp (algebraMap K (E11EvenBaseAlgebra K))) u (φ (e11BaseQuarticMonomial K))
    (pullback.snd (e11ExceptionalEquationSubdivisionMap K) (e11UnitUntwistedCoverMap K φ u))
  erw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    pullbackCongrHom_preserves_fst (e11UnitNormalizedExceptionalParameterMap_equation K u φ).symm
      (polynomialZeroLocusι K), hp,
    pullbackCongrHom_preserves_fst (e11UnitCoveredExceptionalParameterMap_scaled K u φ)
      (polynomialZeroLocusι K)] <;> rfl

/-- The actual covered central fibre is the base change of the universal
sixteen-chart toric central fibre, not just a set-theoretic zero locus. -/
def e11UnitCoveredExceptionalCentralFiberToricIso :
    e11UnitCoveredExceptionalCentralFiber K u φ ≅
      pullback (e11UnitTwistedExceptionalProjection K φ u) (e11ExceptionalCentralFiberι K) :=
  e11UnitCoveredExceptionalCentralFiberNormalizedIso K u φ ≪≫
    (pullbackRightPullbackFstIso (e11ExceptionalFamilyParameterMap K) (polynomialZeroLocusι K)
      (e11UnitTwistedExceptionalProjection K φ u)).symm

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalCentralFiberToricIso_hom_fst :
    (e11UnitCoveredExceptionalCentralFiberToricIso K u φ).hom ≫ pullback.fst _ _ =
      e11UnitCoveredExceptionalCentralFiberι K u φ := by
  have hi : (pullbackRightPullbackFstIso (e11ExceptionalFamilyParameterMap K)
      (polynomialZeroLocusι K) (e11UnitTwistedExceptionalProjection K φ u)).inv ≫
      pullback.fst _ _ = pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact (pullbackRightPullbackFstIso_hom_fst _ _ _).symm
  unfold e11UnitCoveredExceptionalCentralFiberToricIso
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hi]
  exact e11UnitCoveredExceptionalCentralFiberNormalizedIso_hom_fst K u φ

end
end E11Paper1

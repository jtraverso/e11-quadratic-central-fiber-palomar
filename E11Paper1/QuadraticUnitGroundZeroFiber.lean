module

public import E11Paper1.QuadraticGroundParameter
public import E11Paper1.AffineUnitParameterZeroFiber

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {K B : Type} [CommRing K] [CommRing B]

@[simp] theorem principalUnitZeroLocusArrowIso_hom_right
    {A : Type} [CommRing A] (v : Aˣ) (b : A) :
    (principalUnitZeroLocusArrowIso v b).hom.right = 𝟙 (Spec (CommRingCat.of A)) := by
  unfold principalUnitZeroLocusArrowIso
  rw [eqToIso.hom, Arrow.eqToHom_right]
  rfl

@[simp] theorem principalUnitZeroFiberArrowIso_hom_right
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (v : Aˣ) (b : A) :
    (principalUnitZeroFiberArrowIso (R := R) v b).hom.right =
      𝟙 (Spec (CommRingCat.of A)) := by
  rw [principalUnitZeroFiberArrowIso, Iso.trans_hom, Arrow.comp_right,
    principalUnitZeroLocusArrowIso_hom_right]
  exact Category.comp_id _

/-- Scaling by the actual root-unit preserves the scheme-theoretic zero
fibre, as an arrow into the normalized equation scheme. No reduction or
smoothness claim is substituted for this isomorphism. -/
def quadraticUnitGroundZeroFiberArrowIso (β : K →+* B) (u : Bˣ) (q : B) :
    Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom β u q)))
      (polynomialZeroLocusι K)) ≅
    Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
        ((algebraMap B (QuadraticUnitCover u)).comp β)
        (algebraMap B (QuadraticUnitCover u) q)))) (polynomialZeroLocusι K)) := by
  let A := QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q)
  let κ : K →+* A := (AdjoinRoot.of _).comp ((algebraMap B (QuadraticUnitCover u)).comp β)
  letI : Algebra K A := κ.toAlgebra
  let v : Aˣ := Units.map (algebraMap (QuadraticUnitCover u) A) (quadraticUnitCoverRootUnit u)
  let b : A := AdjoinRoot.root _
  change Arrow.mk (pullback.fst
    (Spec.map (CommRingCat.ofHom (principalParameterHom (R := K) ((v : A) * b))))
    (polynomialZeroLocusι K)) ≅ Arrow.mk (pullback.fst
    (Spec.map (CommRingCat.ofHom (principalParameterHom (R := K) b)))
    (polynomialZeroLocusι K))
  have h : Arrow.mk (pullback.fst
      (Spec.map (CommRingCat.ofHom (principalParameterHom (R := K) b))) (polynomialZeroLocusι K)) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) := by
    let hp := principalZeroFiber_isPullback (R := K) b
    refine Arrow.isoMk hp.isoPullback.symm (Iso.refl _) ?_
    change hp.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {b}))) = pullback.fst _ _ ≫ 𝟙 _
    rw [Category.comp_id, Iso.inv_comp_eq]
    exact hp.isoPullback_hom_fst.symm
  exact principalUnitZeroFiberArrowIso (R := K) v b ≪≫ h.symm

@[simp] theorem quadraticUnitGroundZeroFiberArrowIso_hom_right
    (β : K →+* B) (u : Bˣ) (q : B) :
    (quadraticUnitGroundZeroFiberArrowIso β u q).hom.right =
      𝟙 (Spec (CommRingCat.of
        (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q)))) := by
  dsimp only [quadraticUnitGroundZeroFiberArrowIso, id]
  simp only [Iso.trans_hom, Arrow.comp_right, Iso.symm_hom,
    principalUnitZeroFiberArrowIso_hom_right]
  change 𝟙 (Spec (CommRingCat.of
    (QuadraticEquationAlgebra (algebraMap B (QuadraticUnitCover u) q)))) ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

@[reassoc (attr := simp)]
theorem quadraticUnitGroundZeroFiberArrowIso_hom_fst
    (β : K →+* B) (u : Bˣ) (q : B) :
    (quadraticUnitGroundZeroFiberArrowIso β u q).hom.left ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (quadraticGroundParameterHom
          ((algebraMap B (QuadraticUnitCover u)).comp β)
          (algebraMap B (QuadraticUnitCover u) q)))) (polynomialZeroLocusι K) =
      pullback.fst (Spec.map (CommRingCat.ofHom (quadraticUnitScaledGroundParameterHom β u q)))
        (polynomialZeroLocusι K) := by
  have h := (quadraticUnitGroundZeroFiberArrowIso β u q).hom.w
  simpa only [Arrow.mk_hom, Functor.id_map, quadraticUnitGroundZeroFiberArrowIso_hom_right,
    Category.comp_id] using! h

end
end E11Paper1

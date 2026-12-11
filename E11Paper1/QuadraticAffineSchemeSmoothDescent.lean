module

public import E11Paper1.QuadraticFixedRingSmoothDescent
public import E11Paper1.QuadraticAffineSchemeDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {K B : Type} [CommRing K] [CommRing B]
  [IsNoetherianRing K] [Invertible (2 : K)]
  (u : Bˣ) {X : Scheme} [IsAffine X]
  (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)
  (hsq : e.hom ≫ e.hom = 𝟙 X)
  (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) (β : K →+* B)

include hsq in
theorem quadraticAffineSchemeDescendedGroundMap_smooth
    (h : Smooth (p ≫ quadraticUnitCoverMap u ≫ Spec.map (CommRingCat.ofHom β))) :
    Smooth (Spec.map (CommRingCat.ofHom
      ((quadraticAffineSchemeDescendedBaseHom u p e hp).comp β))) := by
  let δ := quadraticSchemeSectionAction e
  let κ := (quadraticAffineSchemeDescendedBaseHom u p e hp).comp β
  have hf : (quadraticFixedSubring δ).subtype.comp κ =
      (quadraticSchemeBaseHom u p).comp β := rfl
  have whole : X.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom ((quadraticFixedSubring δ).subtype.comp κ)) =
      p ≫ quadraticUnitCoverMap u ≫ Spec.map (CommRingCat.ofHom β) := by
    rw [hf]
    unfold quadraticSchemeBaseHom
    change X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom β ≫
      CommRingCat.ofHom (algebraMap B (QuadraticUnitCover u)) ≫
        CommRingCat.ofHom (quadraticSchemeCoverHom u p)) = _
    rw [Spec.map_comp, Spec.map_comp, ← Category.assoc, ← Category.assoc,
      quadraticSchemeCoverHom_spec u p]
    rfl
  have hspec : Smooth (Spec.map (CommRingCat.ofHom ((quadraticFixedSubring δ).subtype.comp κ))) := by
    letI := h
    have heq : Spec.map (CommRingCat.ofHom ((quadraticFixedSubring δ).subtype.comp κ)) =
        X.isoSpec.inv ≫ (p ≫ quadraticUnitCoverMap u ≫ Spec.map (CommRingCat.ofHom β)) := by
      rw [← whole]
      simp
    rw [heq]
    infer_instance
  have hA : @Algebra.Smooth K _ Γ(X, ⊤) _ ((quadraticFixedSubring δ).subtype.comp κ).toAlgebra :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hspec
  have hfixed := quadraticFixedSubring_smooth δ (quadraticSchemeRootUnit u p)
    (quadraticSchemeRootUnit_neg u p e hp) (quadraticSchemeSectionAction_involutive e hsq) κ hA
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hfixed

end
end E11Paper1

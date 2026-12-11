module

public import E11Paper1.QuadraticInvariantIdealDescent
public import E11Paper1.QuadraticAffineSchemeDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- Effective ideal descent on actual scheme sections, with the original
coefficient cover and its actual anti-invariant unit retained. -/
theorem quadraticAffineSchemeStableIdeal_effectiveDescent
    {B : Type} [CommRing B] (u : Bˣ) [Invertible (2 : B)]
    {X : Scheme} (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)
    (hsq : e.hom ≫ e.hom = 𝟙 X) (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)
    (I : Ideal Γ(X, ⊤)) (hI : ∀ a ∈ I, quadraticSchemeSectionAction e a ∈ I) :
    Ideal.map (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype
      (Ideal.comap (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype I) = I := by
  have htwo := (isUnit_of_invertible (2 : B)).map (quadraticSchemeBaseHom u p)
  rw [map_ofNat] at htwo
  letI := htwo.invertible
  exact quadraticStableIdeal_effectiveDescent (quadraticSchemeSectionAction e)
    (quadraticSchemeSectionAction_involutive e hsq) (quadraticSchemeRootUnit u p)
    (quadraticSchemeRootUnit_neg u p e hp) I hI

end
end E11Paper1

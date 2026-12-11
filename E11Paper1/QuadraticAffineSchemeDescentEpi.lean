module

public import E11Paper1.QuadraticAffineDescentBaseChange

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)
  {X : Scheme} [IsAffine X]
  (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)

theorem quadraticAffineSchemeDescentMap_fpqc [Invertible (2 : B)]
    (hsq : e.hom ≫ e.hom = 𝟙 X)
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (quadraticAffineSchemeDescentMap e) := by
  have h := (quadraticAffineSchemeEffectiveDescent_isPullback u p e hsq hp).flip
  have hu := quadraticUnitCoverMap_fpqc u
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩

theorem quadraticAffineSchemeDescentMap_epi [Invertible (2 : B)]
    (hsq : e.hom ≫ e.hom = 𝟙 X)
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    Epi (quadraticAffineSchemeDescentMap e) := by
  have h := quadraticAffineSchemeDescentMap_fpqc u p e hsq hp
  letI : Surjective (quadraticAffineSchemeDescentMap e) := h.1.1
  letI : Flat (quadraticAffineSchemeDescentMap e) := h.1.2
  exact Flat.epi_of_flat_of_surjective _

end
end E11Paper1

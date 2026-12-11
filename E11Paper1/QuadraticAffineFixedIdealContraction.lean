module

public import E11Paper1.QuadraticAffineSchemeDescentEpi
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ) [Invertible (2 : B)]
  {X : Scheme} [IsAffine X]
  (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)
  (hsq : e.hom ≫ e.hom = 𝟙 X) (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)

include hsq hp in
theorem quadraticAffineSchemeFixedSubtype_faithfullyFlat :
    (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype.FaithfullyFlat := by
  have h := quadraticAffineSchemeDescentMap_fpqc u p e hsq hp
  letI : Flat (quadraticAffineSchemeDescentMap e) := h.1.2
  letI : Surjective (quadraticAffineSchemeDescentMap e) := h.1.1
  have hf : Flat (X.isoSpec.inv ≫ quadraticAffineSchemeDescentMap e) := inferInstance
  have hs : Surjective (X.isoSpec.inv ≫ quadraticAffineSchemeDescentMap e) := inferInstance
  have heq : X.isoSpec.inv ≫ quadraticAffineSchemeDescentMap e =
      Spec.map (CommRingCat.ofHom
        (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype) := by
    simp [quadraticAffineSchemeDescentMap]
  rw [heq] at hf hs
  exact (flat_and_surjective_SpecMap_iff _).mp ⟨hf, hs⟩

include hsq hp in
/-- No ideal downstairs is lost or enlarged by extension followed by
contraction. This uses the proved actual fpqc chart, not mere injectivity
of its coefficient map. -/
theorem quadraticAffineSchemeFixedIdeal_comap_map
    (J : Ideal (quadraticFixedSubring (quadraticSchemeSectionAction e))) :
    Ideal.comap (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype
      (Ideal.map (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype J) = J := by
  letI : Algebra (quadraticFixedSubring (quadraticSchemeSectionAction e)) Γ(X, ⊤) :=
    (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype.toAlgebra
  letI : Module.FaithfullyFlat (quadraticFixedSubring (quadraticSchemeSectionAction e)) Γ(X, ⊤) :=
    quadraticAffineSchemeFixedSubtype_faithfullyFlat u p e hsq hp
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := Γ(X, ⊤)) J

include hsq hp in
theorem quadraticAffineSchemeFixedIdeal_extension_injective :
    Function.Injective (Ideal.map (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype) := by
  intro I J h
  have hc := congrArg (Ideal.comap (quadraticFixedSubring (quadraticSchemeSectionAction e)).subtype) h
  simpa only [quadraticAffineSchemeFixedIdeal_comap_map u p e hsq hp] using hc

end
end E11Paper1

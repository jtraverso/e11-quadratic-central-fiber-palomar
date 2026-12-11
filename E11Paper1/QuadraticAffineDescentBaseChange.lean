module

public import E11Paper1.QuadraticEquivariantSchemeMaps
public import E11Paper1.QuadraticUnitCoverFaithfullyFlat

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {B : Type} [CommRing B] (u : Bˣ)
variable {X Y : Scheme} (d : X ≅ X) (e : Y ≅ Y) (f : X ⟶ Y)
  (hf : d.hom ≫ f = f ≫ e.hom)
  (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)))
  (q : Y ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)))
  (hpf : f ≫ q = p)
  (hp : d.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom)
  (hq : e.hom ≫ q = q ≫ (quadraticUnitDeckIso u).hom)

include hpf in
theorem quadraticSchemeBaseHom_natural (b : B) :
    f.appTop.hom (quadraticSchemeBaseHom u q b) = quadraticSchemeBaseHom u p b := by
  rw [← hpf]
  simp only [quadraticSchemeBaseHom, quadraticSchemeCoverHom,
    Scheme.Hom.comp_appTop, RingHom.comp_apply]
  rfl

include hf hpf in
theorem quadraticAffineSchemeDescendedBaseHom_natural :
    (quadraticEquivariantSchemeFixedHom d e f hf).comp
      (quadraticAffineSchemeDescendedBaseHom u q e hq) =
        quadraticAffineSchemeDescendedBaseHom u p d hp := by
  apply RingHom.ext
  intro b
  apply Subtype.ext
  exact quadraticSchemeBaseHom_natural u f p q hpf b

include hf hpf in
theorem quadraticAffineSchemeDescendedMap_over_base :
    quadraticEquivariantSchemeDescendedMap d e f hf ≫
        Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u q e hq)) =
      Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u p d hp)) := by
  unfold quadraticEquivariantSchemeDescendedMap
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (quadraticAffineSchemeDescendedBaseHom_natural
    u d e f hf p q hpf hp hq)

include hf hpf hp hq in
/-- An equivariant map between the actual affines is the base change of
its restriction to fixed rings, not merely a commuting diagram. -/
theorem quadraticEquivariantSchemeDescendedMap_isPullback
    [IsAffine X] [IsAffine Y] [Invertible (2 : B)]
    (hd : d.hom ≫ d.hom = 𝟙 X) (he : e.hom ≫ e.hom = 𝟙 Y) :
    IsPullback f (quadraticAffineSchemeDescentMap d) (quadraticAffineSchemeDescentMap e)
      (quadraticEquivariantSchemeDescendedMap d e f hf) := by
  have whole : IsPullback (f ≫ q) (quadraticAffineSchemeDescentMap d)
      (quadraticUnitCoverMap u)
      (quadraticEquivariantSchemeDescendedMap d e f hf ≫
        Spec.map (CommRingCat.ofHom (quadraticAffineSchemeDescendedBaseHom u q e hq))) := by
    rw [hpf, quadraticAffineSchemeDescendedMap_over_base u d e f hf p q hpf hp hq]
    exact (quadraticAffineSchemeEffectiveDescent_isPullback u p d hd hp).flip
  exact whole.of_right (quadraticEquivariantSchemeDescendedMap_factor d e f hf).symm
    (quadraticAffineSchemeEffectiveDescent_isPullback u q e he hq).flip

include hf hpf hp hq in
/-- Openness of an actual equivariant map descends along the quadratic fpqc cover. -/
theorem quadraticEquivariantSchemeDescendedMap_isOpenImmersion
    [IsAffine X] [IsAffine Y] [Invertible (2 : B)] [IsOpenImmersion f]
    (hd : d.hom ≫ d.hom = 𝟙 X) (he : e.hom ≫ e.hom = 𝟙 Y) :
    IsOpenImmersion (quadraticEquivariantSchemeDescendedMap d e f hf) := by
  have hcover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (quadraticAffineSchemeDescentMap e) := by
    have h := (quadraticAffineSchemeEffectiveDescent_isPullback u q e he hq).flip
    have hu := quadraticUnitCoverMap_fpqc u
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
      MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (quadraticEquivariantSchemeDescendedMap_isPullback u d e f hf p q hpf hp hq hd he)
    hcover inferInstance

end
end E11Paper1

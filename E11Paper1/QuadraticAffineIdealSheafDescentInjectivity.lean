module

public import E11Paper1.AffineIdealSheafBaseChange
public import E11Paper1.QuadraticAffineFixedIdealContraction

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem specIdealSheafOfIdeal_injective (A : Type) [CommRing A] :
    Function.Injective (specIdealSheafOfIdeal (A := A)) := by
  intro I J h
  have ht := congrArg (fun H : (Spec (CommRingCat.of A)).IdealSheafData =>
    H.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal] at ht
  have hc := congrArg (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) ht
  have hb : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.bijective
  simpa only [Ideal.comap_map_of_bijective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom hb] using hc

theorem specIdealSheafOfIdeal_surjective (A : Type) [CommRing A] :
    Function.Surjective (specIdealSheafOfIdeal (A := A)) := by
  intro I
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp only [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
  have hc : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of A)).hom_inv_id
  rw [hc]
  simp

/-- Extension injectivity on ideals gives faithful pullback on affine ideal
sheaves. No mere injectivity of the coefficient ring map is substituted. -/
theorem specMapIdealSheaf_comap_injective {R A : Type} [CommRing R] [CommRing A]
    (ρ : R →+* A) (hρ : Function.Injective (Ideal.map ρ)) :
    Function.Injective (fun I : (Spec (CommRingCat.of R)).IdealSheafData =>
      I.comap (Spec.map (CommRingCat.ofHom ρ))) := by
  intro I J h
  obtain ⟨I₀, rfl⟩ := specIdealSheafOfIdeal_surjective R I
  obtain ⟨J₀, rfl⟩ := specIdealSheafOfIdeal_surjective R J
  dsimp only at h
  rw [specIdealSheafOfIdeal_comap_specMap_any, specIdealSheafOfIdeal_comap_specMap_any] at h
  exact congrArg specIdealSheafOfIdeal (hρ (specIdealSheafOfIdeal_injective A h))

theorem quadraticAffineSchemeIdealSheafDescent_comap_injective {B : Type} [CommRing B]
    (u : Bˣ) [Invertible (2 : B)] {X : Scheme} [IsAffine X]
    (p : X ⟶ Spec (CommRingCat.of (QuadraticUnitCover u))) (e : X ≅ X)
    (hsq : e.hom ≫ e.hom = 𝟙 X)
    (hp : e.hom ≫ p = p ≫ (quadraticUnitDeckIso u).hom) :
    Function.Injective (fun I : (Spec (CommRingCat.of
      (quadraticFixedSubring (quadraticSchemeSectionAction e)))).IdealSheafData =>
        I.comap (quadraticAffineSchemeDescentMap e)) := by
  intro I J h
  apply specMapIdealSheaf_comap_injective _
    (quadraticAffineSchemeFixedIdeal_extension_injective u p e hsq hp)
  have hc := congrArg (fun H : X.IdealSheafData => H.comap X.isoSpec.inv) h
  simpa only [← Scheme.IdealSheafData.comap_comp, quadraticAffineSchemeDescentMap,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hc

end
end E11Paper1

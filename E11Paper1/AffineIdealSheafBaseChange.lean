module

public import E11Paper1.AffineIdealBaseChange
public import E11Paper1.E11ToricBoundaryTransition

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- Arbitrary affine base change extends an ideal. Unlike the existing open-
immersion specialization, this applies to the actual etale coefficient maps
and to the faithfully flat fixed-ring inclusions used for descent. -/
theorem specIdealSheafOfIdeal_comap_specMap_any {R A : Type} [CommRing R] [CommRing A]
    (ρ : R →+* A) (J : Ideal R) :
    (specIdealSheafOfIdeal J).comap (Spec.map (CommRingCat.ofHom ρ)) =
      specIdealSheafOfIdeal (Ideal.map ρ J) := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h := idealQuotientBaseChange_isPullback ρ J (Ideal.map ρ J) Ideal.le_comap_map rfl
  rw [← specQuotientKer_eq_specIdealSheafOfIdeal,
    ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom,
    h.isoPullback_hom_fst, specQuotientKer_eq_specIdealSheafOfIdeal]

end
end E11Paper1

module

public import E11Paper1.E11GlobalRayStratumSmoothness

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem ideal_span_singleton_finset_prod {A α : Type} [CommRing A]
    (S : Finset α) (a : α → A) :
    Ideal.span {∏ r ∈ S, a r} = ∏ r ∈ S, Ideal.span {a r} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_one]
  | @insert r S hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr,
        ← Ideal.span_singleton_mul_span_singleton, ← ih]

theorem specIdealSheafOfIdeal_mul {A : Type} [CommRing A] (I J : Ideal A) :
    specIdealSheafOfIdeal (I * J) = specIdealSheafOfIdeal I * specIdealSheafOfIdeal J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_mul]

theorem specIdealSheafOfIdeal_finset_prod {A α : Type} [CommRing A]
    (S : Finset α) (I : α → Ideal A) :
    specIdealSheafOfIdeal (∏ r ∈ S, I r) = ∏ r ∈ S, specIdealSheafOfIdeal (I r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [specIdealSheafOfIdeal_top]
  | @insert r S hr ih =>
      simp only [Finset.prod_insert hr, specIdealSheafOfIdeal_mul, ih]

theorem idealSheaf_comap_mul_of_isOpenImmersion {X Y : Scheme}
    (f : X ⟶ Y) [IsOpenImmersion f] (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  let e := (f.appIso U).commRingCatIsoToRingEquiv
  let V : Y.affineOpens := ⟨f ''ᵁ U, U.2.image_of_isOpenImmersion f⟩
  change Ideal.comap e.symm (I.ideal V * J.ideal V) =
    Ideal.comap e.symm (I.ideal V) * Ideal.comap e.symm (J.ideal V)
  rw [Ideal.comap_symm, Ideal.comap_symm, Ideal.comap_symm, Ideal.map_mul]

theorem idealSheaf_comap_finset_prod_of_isOpenImmersion {X Y : Scheme} {α : Type}
    (f : X ⟶ Y) [IsOpenImmersion f] (S : Finset α) (I : α → Y.IdealSheafData) :
    (∏ r ∈ S, I r).comap f = ∏ r ∈ S, (I r).comap f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
      simp only [Finset.prod_insert hr, idealSheaf_comap_mul_of_isOpenImmersion, ih]

theorem specIdealSheafOfIdeal_finset_prod_comap_specMap {R A α : Type}
    [CommRing R] [CommRing A] (ρ : R →+* A) (S : Finset α) (I : α → Ideal R) :
    (∏ r ∈ S, specIdealSheafOfIdeal (I r)).comap (Spec.map (CommRingCat.ofHom ρ)) =
      ∏ r ∈ S, (specIdealSheafOfIdeal (I r)).comap (Spec.map (CommRingCat.ofHom ρ)) := by
  rw [← specIdealSheafOfIdeal_finset_prod, specIdealSheafOfIdeal_comap_specMap_any]
  change specIdealSheafOfIdeal ((Ideal.mapHom ρ) (∏ r ∈ S, I r)) = _
  rw [map_prod, specIdealSheafOfIdeal_finset_prod]
  simp only [specIdealSheafOfIdeal_comap_specMap_any, Ideal.mapHom_apply]

/-- Multiplicative pullback to an actual affine source over Spec R. -/
theorem specIdealSheafOfIdeal_finset_prod_comap_affine {R α : Type} [CommRing R]
    {X : Scheme} [IsAffine X] (p : X ⟶ Spec (CommRingCat.of R))
    (S : Finset α) (I : α → Ideal R) :
    (∏ r ∈ S, specIdealSheafOfIdeal (I r)).comap p =
      ∏ r ∈ S, (specIdealSheafOfIdeal (I r)).comap p := by
  rw [← affineSchemePullbackSectionHom_spec p, Scheme.IdealSheafData.comap_comp,
    specIdealSheafOfIdeal_finset_prod_comap_specMap,
    idealSheaf_comap_finset_prod_of_isOpenImmersion]
  simp only [Scheme.IdealSheafData.comap_comp]

end
end E11Paper1

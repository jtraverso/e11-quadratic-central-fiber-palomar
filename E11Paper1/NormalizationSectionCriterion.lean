module

public import E11Paper1.SmoothIntegrallyClosed
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Properties

@[expose] public section

/-!
# A section criterion identifying relative normalization sections

Generic scheme theory used for the actual SPQR family.

Let `f : X ⟶ Y`, `U ⊆ Y` affine with `Γ(Y, U) ≅ R`, `R` integrally closed in all localizations
at non-zero-divisors, `τ ∈ R` a non-zero-divisor with image `t`, and `σ : D(t) ⟶ X` a section of
`f` over the basic open `D(t) ⊆ U` whose restriction map on `f⁻¹ U` is injective.  Then every
section over `f⁻¹ U` that is integral over `Γ(Y, U)` comes from `Γ(Y, U)`, and `Γ(Y, U)` embeds;
i.e. `Γ(Y, U) → integralClosure Γ(Y, U) Γ(X, f⁻¹ U)` is bijective.

The injectivity hypothesis is discharged by `app_injective_of_dense`: on a reduced scheme a section
vanishing on the image of `σ` vanishes as soon as every open subset of `W` missing that image is
empty.  Nothing here assumes that a smooth scheme is normal.
-/

namespace E11Paper1
noncomputable section
open CategoryTheory AlgebraicGeometry

/-- On a reduced scheme, `σ.app W` is injective as soon as every open subset of `W` missing the
image of `σ` is empty. -/
theorem app_injective_of_dense {X Z : Scheme} [IsReduced X] (σ : Z ⟶ X) (W : X.Opens)
    (h : ∀ O : X.Opens, O ≤ W → (∀ z, σ z ∉ O) → O = ⊥) :
    Function.Injective (σ.app W) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply eq_zero_of_basicOpen_eq_bot
  apply h _ (X.basicOpen_le s)
  intro z hz
  have hz' : z ∈ σ ⁻¹ᵁ X.basicOpen s := hz
  rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero] at hz'
  exact hz'

/-- Transport of a monic integrality relation along a ring isomorphism of the base. -/
theorem isIntegralElem_of_base_ringEquiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ψ : A ≃+* B) (φ : B →+* C) {z : C} (hz : φ.IsIntegralElem z) :
    (φ.comp ψ.toRingHom).IsIntegralElem z := by
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p.map ψ.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hpz
  ext b
  simp

variable {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U)
  {R : Type} [CommRing R] (ψ : R ≃+* Γ(Y, U)) (hR : AwayIntegrallyClosed R)
  {τ : R} (hτ : τ ∈ nonZeroDivisors R)
  (σ : (Y.basicOpen (ψ τ)).toScheme ⟶ X) (hσ : σ ≫ f = (Y.basicOpen (ψ τ)).ι)

include hσ in
theorem section_image_preimage_eq :
    (Y.basicOpen (ψ τ)).ι ''ᵁ ((σ ≫ f) ⁻¹ᵁ U) = Y.basicOpen (ψ τ) := by
  apply le_antisymm
  · rintro x ⟨y, -, rfl⟩
    exact y.2
  · intro x hx
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change (σ ≫ f) ⟨x, hx⟩ ∈ U
    rw [hσ]
    exact Y.basicOpen_le (ψ τ) hx

include hσ in
/-- The composite `σ ≫ f` on sections is the restriction `U → D(t)`. -/
theorem section_comp_app_eq :
    (σ ≫ f).app U = Y.presheaf.map (homOfLE (Y.basicOpen_le (ψ τ))).op ≫
      Y.presheaf.map (eqToHom (section_image_preimage_eq f ψ σ hσ)).op := by
  rw [Scheme.Hom.congr_app hσ, Scheme.Opens.ι_app, Scheme.Opens.toScheme_presheaf_map]
  refine (Y.presheaf.map_comp _ _).symm.trans ?_
  refine Eq.trans ?_ (Y.presheaf.map_comp _ _)
  exact congrArg (fun a => Y.presheaf.map a) (Subsingleton.elim _ _)

theorem isLocalization_base_away (hU : IsAffineOpen U) :
    letI : Algebra R Γ(Y, Y.basicOpen (ψ τ)) :=
      ((algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))).comp ψ.toRingHom).toAlgebra
    IsLocalization (Submonoid.powers τ) Γ(Y, Y.basicOpen (ψ τ)) := by
  haveI := hU.isLocalization_basicOpen (ψ τ)
  have h := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers (ψ τ))
    Γ(Y, Y.basicOpen (ψ τ)) ψ.symm
  have hmap : (Submonoid.powers (ψ τ)).map (ψ.symm : Γ(Y, U) ≃* R).toMonoidHom =
      Submonoid.powers τ := by
    rw [Submonoid.map_powers]
    simp
  convert h using 2
  · exact hmap.symm
  · simp

include hU hR hτ hσ in
/-- Integral elements of the test sections over `D(t)` come from `Γ(Y, U)`. -/
theorem section_comp_integral_mem_range (z : Γ((Y.basicOpen (ψ τ)).toScheme, (σ ≫ f) ⁻¹ᵁ U))
    (hz : ((σ ≫ f).app U).hom.IsIntegralElem z) : ∃ r, (σ ≫ f).app U r = z := by
  have hφ := section_comp_app_eq f ψ σ hσ
  let e := Y.presheaf.map (eqToHom (section_image_preimage_eq f ψ σ hσ)).op
  haveI : IsIso e := inferInstance
  haveI := hU.isLocalization_basicOpen (ψ τ)
  have hres : (Y.presheaf.map (homOfLE (Y.basicOpen_le (ψ τ))).op).hom =
      algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ)) := rfl
  letI : Algebra R Γ(Y, Y.basicOpen (ψ τ)) :=
    ((algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))).comp ψ.toRingHom).toAlgebra
  haveI hloc : IsLocalization (Submonoid.powers τ) Γ(Y, Y.basicOpen (ψ τ)) :=
    isLocalization_base_away ψ hU
  have hclosed : IsIntegrallyClosedIn R Γ(Y, Y.basicOpen (ψ τ)) :=
    hR.isIntegrallyClosedIn _ (Submonoid.powers τ) ((Submonoid.powers_le).mpr hτ)
  have he : ∀ y, (inv e) (e y) = y := fun y => by
    rw [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]
  have he' : ∀ y, e ((inv e) y) = y := fun y => by
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  have hwint : (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))).IsIntegralElem ((inv e) z) := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p, hp, ?_⟩
    have h2 := (Polynomial.hom_eval₂ p ((σ ≫ f).app U).hom (inv e).hom z).symm.trans
      ((congrArg (inv e).hom hpz).trans (inv e).hom.map_zero)
    convert h2 using 2
    rw [hφ, ← hres]
    ext r
    change _ = (inv e) (e ((algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))) r))
    exact (he _).symm
  have hwR : (algebraMap R Γ(Y, Y.basicOpen (ψ τ))).IsIntegralElem ((inv e) z) :=
    isIntegralElem_of_base_ringEquiv ψ _ hwint
  obtain ⟨a, ha⟩ := (isIntegrallyClosedIn_iff.mp hclosed).2 hwR
  refine ⟨ψ a, ?_⟩
  rw [hφ]
  change e ((algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))) (ψ a)) = z
  change (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen (ψ τ))) (ψ a) = (inv e) z at ha
  rw [ha]
  exact he' z

include hU hR hτ hσ in
/-- **The section criterion**: under an injective test section over `D(t)`, the canonical map
`Γ(Y, U) → integralClosure Γ(Y, U) Γ(X, f⁻¹ U)` is bijective. -/
theorem integralClosure_algebraMap_bijective_of_section
    (hinj : Function.Injective (σ.app (f ⁻¹ᵁ U))) :
    letI := (f.app U).hom.toAlgebra
    Function.Bijective (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) := by
  letI := (f.app U).hom.toAlgebra
  have hcomp : (σ ≫ f).app U = f.app U ≫ σ.app (f ⁻¹ᵁ U) := Scheme.Hom.comp_app _ _ _
  constructor
  · -- injectivity: `(σ ≫ f).app U` is a localization map at a non-zero-divisor followed by an iso
    intro a b hab
    have hab' : f.app U a = f.app U b := congrArg Subtype.val hab
    have h1 : (σ ≫ f).app U a = (σ ≫ f).app U b := by
      rw [hcomp]
      exact congrArg (σ.app (f ⁻¹ᵁ U)).hom hab'
    rw [section_comp_app_eq f ψ σ hσ] at h1
    let e := Y.presheaf.map (eqToHom (section_image_preimage_eq f ψ σ hσ)).op
    let res := Y.presheaf.map (homOfLE (Y.basicOpen_le (ψ τ))).op
    haveI : IsIso e := inferInstance
    change e (res a) = e (res b) at h1
    have h2 := (ConcreteCategory.bijective_of_isIso e).injective h1
    haveI := hU.isLocalization_basicOpen (ψ τ)
    have hreg : ψ τ ∈ nonZeroDivisors Γ(Y, U) := by
      rw [mem_nonZeroDivisors_iff_right] at hτ ⊢
      intro x hx
      have := hτ (ψ.symm x) (by
        apply ψ.injective
        rw [map_mul, RingEquiv.apply_symm_apply, map_zero]; exact hx)
      simpa using congrArg ψ this
    exact IsLocalization.injective (M := Submonoid.powers (ψ τ)) Γ(Y, Y.basicOpen (ψ τ))
      ((Submonoid.powers_le).mpr hreg) h2
  · rintro ⟨x, hx⟩
    have hxσ : ((σ ≫ f).app U).hom.IsIntegralElem (σ.app (f ⁻¹ᵁ U) x) := by
      obtain ⟨p, hp, hpx⟩ := hx
      refine ⟨p, hp, ?_⟩
      have h2 := congrArg (σ.app (f ⁻¹ᵁ U)).hom hpx
      rw [map_zero, Polynomial.hom_eval₂] at h2
      rw [hcomp]
      exact h2
    obtain ⟨r, hr⟩ := section_comp_integral_mem_range f hU ψ hR hτ σ hσ _ hxσ
    refine ⟨r, Subtype.ext (hinj ?_)⟩
    rw [← hr, hcomp]
    rfl

end
end E11Paper1

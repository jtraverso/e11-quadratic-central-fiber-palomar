module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section

namespace E11Paper1

open scoped TensorProduct

noncomputable section

/-- Flatness embeds an etale algebra over a domain into its generic fibre;
the unramified generic fibre is reduced. No reducedness premise on A is used. -/
theorem algebraEtale_reduced_over_domain (R A : Type) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] : IsReduced A := by
  let C := FractionRing R ⊗[R] A
  letI : IsReduced C :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) C
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[R] C)
    (Algebra.TensorProduct.includeRight_injective
      (IsFractionRing.injective R (FractionRing R)))

theorem ringHomEtale_reduced_over_domain {R A : Type} [CommRing R] [IsDomain R]
    [CommRing A] (ρ : R →+* A) (hρ : ρ.Etale) : IsReduced A := by
  letI : Algebra R A := ρ.toAlgebra
  letI : Algebra.Etale R A := hρ.toAlgebra
  exact algebraEtale_reduced_over_domain R A

end
end E11Paper1

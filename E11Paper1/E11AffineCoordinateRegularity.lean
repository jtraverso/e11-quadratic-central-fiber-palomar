module

public import E11Paper1.QuadraticEigenPrincipalGenerators
public import E11Paper1.E11CoveredCoordinateComponentAction
public import E11Paper1.E11CoveredCoordinateStratumSmoothness
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem ringHom_regular_of_flat {R A : Type} [CommRing R] [CommRing A]
    (ρ : R →+* A) (hρ : ρ.Flat) (r : R) (hr : IsRegular r) : IsRegular (ρ r) := by
  letI : Algebra R A := ρ.toAlgebra
  letI : Module.Flat R A := hρ
  have hl := Module.Flat.isSMulRegular_of_isRegular (M := A) hr
  change IsLeftRegular (ρ r) at hl
  exact ⟨hl, hl.right_of_commute (Commute.all _)⟩

theorem affineSchemePullbackSectionHom_flat {R : Type} [CommRing R]
    {X : Scheme} [IsAffine X] (p : X ⟶ Spec (CommRingCat.of R)) [Flat p] :
    (affineSchemePullbackSectionHom p).Flat := by
  have h : Flat (X.isoSpec.inv ≫ p) := inferInstance
  rw [← affineSchemePullbackSectionHom_spec p, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp] at h
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp h

theorem e11AffineChartCoordinate_regular (R : Type) [CommRing R]
    (i : E11AffineChartIndex) (k : Fin 4) : IsRegular (e11AffineChartCoordinate R i k) := by
  let e := unimodularAffineToricCoordinateRingEquiv R (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)
  apply isRegular_of_injective_ringHom e.toRingHom e.injective
  change IsRegular (e (e.symm (MvPolynomial.X k)))
  rw [AlgEquiv.apply_symm_apply]
  exact MvPolynomial.isRegular_X

theorem e11UnitCoveredExceptionalChartCoordinate_regular
    (K : Type) [CommRing K] {B : Type} [CommRing B] (u : Bˣ)
    (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))] (i : Fin 16) (k : Fin 4) :
    IsRegular (e11UnitCoveredExceptionalChartCoordinate K u φ i k) := by
  letI := e11UnitCoveredExceptionalChartToricMap_etale K u φ i
  exact ringHom_regular_of_flat _ (affineSchemePullbackSectionHom_flat _) _
    (e11AffineChartCoordinate_regular K (e11ExceptionalChartIndex i) k)

end
end E11Paper1

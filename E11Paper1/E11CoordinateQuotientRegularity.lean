module

public import E11Paper1.E11AffineCoordinateRegularity

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem coordinateStratumQuotient_coordinate_regular (R : Type) [CommRing R]
    {A : Type} [CommRing A] [Algebra R A]
    (e : A ≃ₐ[R] MvPolynomial (Fin 4) R) (T : Finset (Fin 4))
    (k : Fin 4) (hk : k ∉ T) :
    IsRegular (Ideal.Quotient.mk (coordinateStratumIdeal R e T) (e.symm (MvPolynomial.X k))) := by
  apply isRegular_of_injective_ringHom (coordinateStratumQuotientEquiv R e T).toRingHom
    (coordinateStratumQuotientEquiv R e T).injective
  change IsRegular (coordinateStratumQuotientEvaluation R e T
    (Ideal.Quotient.mk (coordinateStratumIdeal R e T) (e.symm (MvPolynomial.X k))))
  change IsRegular (coordinateStratumEvaluation R e T (e.symm (MvPolynomial.X k)))
  simp [coordinateStratumEvaluation, hk]

theorem e11AffineChartCoordinateStratumQuotient_coordinate_regular
    (K : Type) [CommRing K] (i : E11AffineChartIndex) (T : Finset (Fin 4))
    (k : Fin 4) (hk : k ∉ T) :
    IsRegular (Ideal.Quotient.mk (e11AffineChartCoordinateStratumIdeal K i T)
      (e11AffineChartCoordinate K i k)) :=
  coordinateStratumQuotient_coordinate_regular K
    (unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) T k hk

/-- Regularity of a remaining coordinate is retained by the ACTUAL etale
quotient base change. The coordinate ideal being quotiented is not assumed prime. -/
theorem e11UnitCoveredExceptionalCoordinateStratumQuotient_coordinate_regular
    (K : Type) [CommRing K] {B : Type} [CommRing B] (u : Bˣ)
    (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))]
    (i : Fin 16) (T : Finset (Fin 4)) (k : Fin 4) (hk : k ∉ T) :
    IsRegular (Ideal.Quotient.mk (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)
      (e11UnitCoveredExceptionalChartCoordinate K u φ i k)) := by
  let ρ := idealQuotientBaseChangeHom
    (affineSchemePullbackSectionHom (e11UnitCoveredExceptionalChartToricMap K u φ i))
    (e11AffineChartCoordinateStratumIdeal K (e11ExceptionalChartIndex i) T)
    (e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      (e11UnitCoveredExceptionalCoordinateStratumIdeal_map K u φ i T)))
  have hρ : ρ.Flat := by
    have hf : Flat (Spec.map (CommRingCat.ofHom ρ)) := by
      change Flat (e11UnitCoveredExceptionalCoordinateStratumToricMap K u φ i T)
      letI := e11UnitCoveredExceptionalCoordinateStratumToricMap_etale K u φ i T
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp hf
  have h := ringHom_regular_of_flat ρ hρ _
    (e11AffineChartCoordinateStratumQuotient_coordinate_regular K
      (e11ExceptionalChartIndex i) T k hk)
  simpa only [ρ, idealQuotientBaseChangeHom_mk] using! h

theorem e11UnitCoveredExceptionalCoordinate_regular_mod_other
    (K : Type) [CommRing K] {B : Type} [CommRing B] (u : Bˣ)
    (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]
    [Etale (Spec.map (CommRingCat.ofHom φ))]
    (i : Fin 16) (k l : Fin 4) (hkl : k ≠ l) :
    IsRegular (Ideal.Quotient.mk
      (Ideal.span {e11UnitCoveredExceptionalChartCoordinate K u φ i k})
      (e11UnitCoveredExceptionalChartCoordinate K u φ i l)) := by
  have h := e11UnitCoveredExceptionalCoordinateStratumQuotient_coordinate_regular
    K u φ i {k} l (by simpa using Ne.symm hkl)
  have hI : e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i {k} =
      Ideal.span {e11UnitCoveredExceptionalChartCoordinate K u φ i k} := by
    simp only [e11UnitCoveredExceptionalCoordinateStratumIdeal, Finset.mem_singleton,
      iSup_iSup_eq_left, e11UnitCoveredExceptionalCoordinateComponentIdeal]
  rw [hI] at h
  exact h

end
end E11Paper1

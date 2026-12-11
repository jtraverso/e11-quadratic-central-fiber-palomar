module

public import E11Paper1.E11ExceptionalGroundParameter

@[expose] public section

namespace E11Paper1

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

/-- Scheme-theoretic zero fibre of the original descended parameter. -/
def e11UnitDescendedExceptionalCentralFiber : Scheme :=
  pullback (e11UnitDescendedExceptionalParameterMap K u φ) (polynomialZeroLocusι K)

def e11UnitDescendedExceptionalCentralFiberι :
    e11UnitDescendedExceptionalCentralFiber K u φ ⟶ e11UnitDescendedExceptionalModel K u φ :=
  pullback.fst _ _

/-- Upstairs zero fibre of s, not an unproved substitution of sigma for s. -/
def e11UnitCoveredExceptionalCentralFiber : Scheme :=
  pullback (e11UnitCoveredExceptionalParameterMap K u φ) (polynomialZeroLocusι K)

def e11UnitCoveredExceptionalCentralFiberι :
    e11UnitCoveredExceptionalCentralFiber K u φ ⟶ e11UnitTwistedExceptionalModel K φ u :=
  pullback.fst _ _

/-- The actual descent map restricted to the scheme-theoretic central fibres. -/
def e11UnitExceptionalCentralFiberDescentMap :
    e11UnitCoveredExceptionalCentralFiber K u φ ⟶ e11UnitDescendedExceptionalCentralFiber K u φ :=
  pullback.map (e11UnitCoveredExceptionalParameterMap K u φ) (polynomialZeroLocusι K)
    (e11UnitDescendedExceptionalParameterMap K u φ) (polynomialZeroLocusι K)
    (e11UnitExceptionalGlobalDescentMap K u φ) (𝟙 _) (𝟙 _)
    (by simp)
    (by simp)

@[reassoc (attr := simp)]
theorem e11UnitExceptionalCentralFiberDescentMap_fst :
    e11UnitExceptionalCentralFiberDescentMap K u φ ≫
        e11UnitDescendedExceptionalCentralFiberι K u φ =
      e11UnitCoveredExceptionalCentralFiberι K u φ ≫ e11UnitExceptionalGlobalDescentMap K u φ := by
  simp [e11UnitExceptionalCentralFiberDescentMap, e11UnitDescendedExceptionalCentralFiberι,
    e11UnitCoveredExceptionalCentralFiberι, pullback.map]
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitExceptionalCentralFiberDescentMap_snd :
    e11UnitExceptionalCentralFiberDescentMap K u φ ≫
        pullback.snd (e11UnitDescendedExceptionalParameterMap K u φ) (polynomialZeroLocusι K) =
      pullback.snd (e11UnitCoveredExceptionalParameterMap K u φ) (polynomialZeroLocusι K) := by
  simp [e11UnitExceptionalCentralFiberDescentMap, pullback.map]
  exact pullback.lift_snd _ _ _

/-- No reduction is taken: the literal central fibre square is cartesian. -/
theorem e11UnitExceptionalCentralFiberDescent_isPullback :
    IsPullback (e11UnitExceptionalCentralFiberDescentMap K u φ)
      (e11UnitCoveredExceptionalCentralFiberι K u φ)
      (e11UnitDescendedExceptionalCentralFiberι K u φ)
      (e11UnitExceptionalGlobalDescentMap K u φ) := by
  have hz : IsPullback (polynomialZeroLocusι K) (𝟙 _) (𝟙 _) (polynomialZeroLocusι K) :=
    (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  exact pullbackMap_isPullback_fst _ _ _ _ _ _ _ (by simp) (by simp) hz

theorem e11UnitExceptionalCentralFiberDescentMap_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (e11UnitExceptionalCentralFiberDescentMap K u φ) := by
  have h := (e11UnitExceptionalCentralFiberDescent_isPullback K u φ).flip
  have hu := e11UnitExceptionalGlobalDescentMap_fpqc K u φ
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩

theorem e11UnitExceptionalCentralFiberDescentMap_etale :
    Etale (e11UnitExceptionalCentralFiberDescentMap K u φ) :=
  MorphismProperty.of_isPullback (e11UnitExceptionalCentralFiberDescent_isPullback K u φ).flip
    (e11UnitExceptionalGlobalDescentMap_etale K u φ)

instance e11UnitExceptionalCentralFiberDescentMap_epi :
    Epi (e11UnitExceptionalCentralFiberDescentMap K u φ) := by
  have h := e11UnitExceptionalCentralFiberDescentMap_fpqc K u φ
  letI : Surjective (e11UnitExceptionalCentralFiberDescentMap K u φ) := h.1.1
  letI : Flat (e11UnitExceptionalCentralFiberDescentMap K u φ) := h.1.2
  exact Flat.epi_of_flat_of_surjective _

theorem e11UnitDescendedExceptionalCentralFiber_isClosedImmersion :
    IsClosedImmersion (e11UnitDescendedExceptionalCentralFiberι K u φ) := by
  letI : IsClosedImmersion (polynomialZeroLocusι K) := by
    dsimp [polynomialZeroLocusι]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact inferInstanceAs (IsClosedImmersion
    (pullback.fst (e11UnitDescendedExceptionalParameterMap K u φ) (polynomialZeroLocusι K)))

omit [Invertible (2 : B)] in
theorem e11UnitCoveredExceptionalCentralFiber_isClosedImmersion :
    IsClosedImmersion (e11UnitCoveredExceptionalCentralFiberι K u φ) := by
  letI : IsClosedImmersion (polynomialZeroLocusι K) := by
    dsimp [polynomialZeroLocusι]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact inferInstanceAs (IsClosedImmersion
    (pullback.fst (e11UnitCoveredExceptionalParameterMap K u φ) (polynomialZeroLocusι K)))

end
end E11Paper1

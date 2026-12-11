module

public import E11Paper1.SmoothTwoActiveGluedConsumer

@[expose] public section

namespace E11Paper1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

/-- Pasting the ACTUAL parameter fibre with the principal closed-subscheme square. -/
theorem principalGluedFiber_isPullback
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {Y : Scheme} (b : A) (f : Y ⟶ Spec (CommRingCat.of A))
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b)) = g) :
    ∃ f₀ : pullback g (polynomialZeroLocusι R) ⟶
        Spec (CommRingCat.of (A ⧸ Ideal.span {b})),
      IsPullback (pullback.fst g (polynomialZeroLocusι R)) f₀ f
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) ∧
      f₀ ≫ Spec.map (CommRingCat.ofHom (principalZeroFiberHom (R := R) b)) =
        pullback.snd g (polynomialZeroLocusι R) := by
  have t := principalZeroFiber_isPullback (R := R) b
  have hc : (pullback.fst g (polynomialZeroLocusι R) ≫ f) ≫
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R) b)) =
      pullback.snd g (polynomialZeroLocusι R) ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R)}))) := by
    rw [Category.assoc, hf]
    exact pullback.condition
  refine ⟨t.lift _ _ hc, ?_, t.lift_snd _ _ hc⟩
  refine IsPullback.of_bot ?_ (t.lift_fst _ _ hc).symm t
  rw [t.lift_snd, hf]
  exact IsPullback.of_hasPullback _ _

/-- The SAME glued original-s fibre is Cartesian over the ORIGINAL quotient, not
just covered by isomorphic chart quotients or equal as a support. -/
theorem smoothTwoOriginalGlued_fiberSquare (R : Type) [CommRing R]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    ∃ f₀ : SmoothTwoOriginalGluedZeroFiber R e ⟶
        Spec (CommRingCat.of
          (SmoothFourEquationRing R ⧸ Ideal.span {smoothFourEquationS R})),
      IsPullback
        (pullback.fst (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R))
        f₀ (smoothTwoOriginalGluedToOriginal R e)
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span {smoothFourEquationS R})))) ∧
      f₀ ≫ Spec.map (CommRingCat.ofHom
          (principalZeroFiberHom (R := R) (smoothFourEquationS R))) =
        pullback.snd (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R) :=
  principalGluedFiber_isPullback (smoothFourEquationS R)
    (smoothTwoOriginalGluedToOriginal R e) (smoothTwoOriginalGluedParameter R e) rfl

/-- Cartesian original fibre, reducedness, and ALL strata at EVERY point on the
single actual glued r=2 sector. No global manuscript-family identification is assumed. -/
theorem smoothTwoOriginalGlued_fiberSquare_strata_complete (K : Type) [Field K]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    (∃ f₀ : SmoothTwoOriginalGluedZeroFiber K e ⟶
        Spec (CommRingCat.of
          (SmoothFourEquationRing K ⧸ Ideal.span {smoothFourEquationS K})),
      IsPullback
        (pullback.fst (smoothTwoOriginalGluedParameter K e) (polynomialZeroLocusι K))
        f₀ (smoothTwoOriginalGluedToOriginal K e)
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span {smoothFourEquationS K})))) ∧
      f₀ ≫ Spec.map (CommRingCat.ofHom
          (principalZeroFiberHom (R := K) (smoothFourEquationS K))) =
        pullback.snd (smoothTwoOriginalGluedParameter K e) (polynomialZeroLocusι K)) ∧
    AlgebraicGeometry.IsReduced (SmoothTwoOriginalGluedZeroFiber K e) ∧
    (∀ x : ↥(SmoothTwoOriginalGlued K),
      ∃ (i : Fin 2) (p : PrimeSpectrum (SmoothTwoActualChartRing K)),
        (smoothTwoOriginalGlueData K).ι i p = x ∧
        IsStrictNormalCrossingsAt smoothTwoActualBoundaryLabels
          (smoothTwoActualBoundaryGenerator K) p.asIdeal ∧
        ∀ T ⊆ smoothTwoActualBoundaryLabels,
          smoothTwoActualChartStratumIdeal K T ≤ p.asIdeal →
          SmoothTwoActualLocalStratumRegular (SmoothTwoActualChartRing K)
              (smoothTwoActualChartStratumIdeal K T) p.asIdeal ∧
            ringKrullDim (SmoothTwoActualChartStratumLocalRing K T p.asIdeal) + T.card =
              ringKrullDim (Localization.AtPrime p.asIdeal)) :=
  ⟨smoothTwoOriginalGlued_fiberSquare K e,
    smoothTwoOriginalGluedZeroFiber_isReduced K e,
    smoothTwoOriginalGlued_snc_everywhere K⟩

end
end E11Paper1


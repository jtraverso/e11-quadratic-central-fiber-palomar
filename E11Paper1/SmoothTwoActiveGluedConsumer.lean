module

public import E11Paper1.SmoothTwoActiveGluing

@[expose] public section

/-!
# The glued `r = 2` sector over the ORIGINAL quotient

Specialize the glued two-chart sector to the literal spectator coefficients
`B = R[x₂,x₃]_{x₂x₃}` with the literal unit `u = x₂x₃`.  Its refinement morphism is
composed with the existing identification of the spectator localization of the
ORIGINAL quotient `R[s,x₀,…,x₃]/(s² - x₀x₁x₂x₃)` and with the localization map into
that original quotient.  The resulting parameter is the ORIGINAL `t ↦ s`.

The consumer `smoothTwoActiveGluedSector_complete` records simultaneously, on the
SAME glued scheme: genuine glue data with two charts and the constructed transition,
chart formulas of the global morphism into the original quotient, smoothness of the
total space, the literal original-`s` zero fibre with chart restrictions
`Spec B[a,b]/(ab)` covering it, its global reducedness over a field, and strict normal
crossings with regular strata of exact codimension at every point.
-/

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (e : Fin 4 ≃ Fin 2 ⊕ Fin 2)

/-- The glued `r = 2` sector over the literal spectator coefficients. -/
abbrev SmoothTwoOriginalGlued : Scheme :=
  SmoothTwoGlued (SmoothSpectatorCoefficients R 2) (smoothSpectatorUnit R 2)

abbrev smoothTwoOriginalGlueData : Scheme.GlueData :=
  smoothTwoGlueData (SmoothSpectatorCoefficients R 2) (smoothSpectatorUnit R 2)

/-- The localization of the ORIGINAL quotient at the literal spectator element. -/
def smoothTwoOriginalSpectatorOpen :
    Spec (CommRingCat.of (SmoothOriginalSpectatorOpenRing R e)) ⟶
      Spec (CommRingCat.of (SmoothFourEquationRing R)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)))

theorem smoothTwoOriginalSpectatorOpen_isOpenImmersion :
    IsOpenImmersion (smoothTwoOriginalSpectatorOpen R e) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway
    (R := CommRingCat.of (SmoothFourEquationRing R)) (smoothOriginalSpectatorElement R e)

/-- The ORIGINAL parameter `t ↦ s` on the original quotient. -/
def smoothFourOriginalParameterSpecMap :
    Spec (CommRingCat.of (SmoothFourEquationRing R)) ⟶
      Spec (CommRingCat.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := R) (smoothFourEquationS R)).toRingHom)

/-- The glued morphism into the ORIGINAL quotient. -/
def smoothTwoOriginalGluedToOriginal :
    SmoothTwoOriginalGlued R ⟶ Spec (CommRingCat.of (SmoothFourEquationRing R)) :=
  smoothTwoGluedRefinement (SmoothSpectatorCoefficients R 2) (smoothSpectatorUnit R 2) ≫
    Spec.map (CommRingCat.ofHom (smoothOriginalSpectatorAlgEquiv R e).toRingHom) ≫
      smoothTwoOriginalSpectatorOpen R e

/-- On each chart the glued morphism into the original quotient is the existing
explicit chart refinement. -/
theorem ι_smoothTwoOriginalGluedToOriginal (i : Fin 2) :
    (smoothTwoOriginalGlueData R).ι i ≫ smoothTwoOriginalGluedToOriginal R e =
      Spec.map (CommRingCat.ofHom ((smoothTwoOriginalChartHom e i).comp
        (algebraMap (SmoothFourEquationRing R) (SmoothOriginalSpectatorOpenRing R e)))) := by
  erw [smoothTwoOriginalGluedToOriginal, ι_smoothTwoGluedRefinement_assoc,
    smoothTwoUnitRefinementSpecMap, smoothTwoOriginalSpectatorOpen, ← Spec.map_comp,
    ← Spec.map_comp]
  rfl

/-- The glued ORIGINAL parameter `t ↦ s`. -/
def smoothTwoOriginalGluedParameter :
    SmoothTwoOriginalGlued R ⟶ Spec (CommRingCat.of (Polynomial R)) :=
  smoothTwoOriginalGluedToOriginal R e ≫ smoothFourOriginalParameterSpecMap R

theorem ι_smoothTwoOriginalGluedParameter (i : Fin 2) :
    (smoothTwoOriginalGlueData R).ι i ≫ smoothTwoOriginalGluedParameter R e =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (MvPolynomial.X 0 * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (SmoothSpectatorCoefficients R 2)))) := by
  erw [smoothTwoOriginalGluedParameter, ← Category.assoc,
    ι_smoothTwoOriginalGluedToOriginal, smoothFourOriginalParameterSpecMap, ← Spec.map_comp]
  congr 1
  ext1
  have h := smoothTwoOriginalChartHom_comp_parameter (R := R) e i
  apply Polynomial.ringHom_ext
  · intro c
    have hc := RingHom.congr_fun h (Polynomial.C c)
    simpa [smoothOriginalLocalizedParameterHom, principalParameterHom,
      ← IsScalarTower.algebraMap_apply R (SmoothFourEquationRing R)
        (SmoothOriginalSpectatorOpenRing R e)] using! hc
  · have hX := RingHom.congr_fun h Polynomial.X
    simpa [smoothOriginalLocalizedParameterHom, principalParameterHom] using hX

/-- The literal ORIGINAL-`s` zero fibre of the glued sector. -/
abbrev SmoothTwoOriginalGluedZeroFiber : Scheme :=
  pullback (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R)

def smoothTwoOriginalZeroFiberChartIso (i : Fin 2) :
    pullback ((smoothTwoOriginalGlueData R).ι i)
        (pullback.fst (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R)) ≅
      Spec (CommRingCat.of
        (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients R 2))) :=
  principalChartZeroFiberIso _ _ _ (ι_smoothTwoOriginalGluedParameter R e i)

def smoothTwoOriginalZeroFiberChartι (i : Fin 2) :
    Spec (CommRingCat.of
        (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients R 2))) ⟶
      SmoothTwoOriginalGluedZeroFiber R e :=
  principalChartZeroFiberι _ _ _ (ι_smoothTwoOriginalGluedParameter R e i)

instance smoothTwoOriginalZeroFiberChartι_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (smoothTwoOriginalZeroFiberChartι R e i) := by
  exact @principalChartZeroFiberι_isOpenImmersion R (SmoothTwoActualChartRing R)
    _ _ _ (MvPolynomial.X 0 * MvPolynomial.X 1) _ (smoothTwoOriginalGluedParameter R e)
    ((smoothTwoOriginalGlueData R).ι i) ((smoothTwoOriginalGlueData R).ι_isOpenImmersion i)
    (ι_smoothTwoOriginalGluedParameter R e i)

theorem smoothTwoOriginalZeroFiber_chart_cover
    (z : ↥(SmoothTwoOriginalGluedZeroFiber R e)) :
    ∃ i y, smoothTwoOriginalZeroFiberChartι R e i y = z := by
  obtain ⟨i, x, hx⟩ := (smoothTwoOriginalGlueData R).ι_jointly_surjective
    (pullback.fst (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R) z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨i, (smoothTwoOriginalZeroFiberChartIso R e i).hom w, ?_⟩
  change Fin 2 at i
  let E := smoothTwoOriginalZeroFiberChartIso R e i
  let p := pullback.snd ((smoothTwoOriginalGlueData R).ι i)
    (pullback.fst (smoothTwoOriginalGluedParameter R e) (polynomialZeroLocusι R))
  change (E.hom ≫ E.inv ≫ p) w = z
  exact (congrArg (fun f => f w) (Iso.hom_inv_id_assoc E p)).trans hw

/-- Global reducedness of the literal ORIGINAL-`s` zero fibre over a field. -/
theorem smoothTwoOriginalGluedZeroFiber_isReduced (K : Type) [Field K]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    AlgebraicGeometry.IsReduced (SmoothTwoOriginalGluedZeroFiber K e) := by
  letI := smoothSpectatorCoefficients_domain K 2
  let 𝒰 := (smoothTwoOriginalGlueData K).openCover.pullback₂
    (pullback.fst (smoothTwoOriginalGluedParameter K e) (polynomialZeroLocusι K))
  haveI : _root_.IsReduced
      (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients K 2)) :=
    smoothTwoUnitChartCentralFiber_reduced _
  haveI : ∀ i, AlgebraicGeometry.IsReduced (𝒰.X i) := fun i => by
    let E := smoothTwoOriginalZeroFiberChartIso K e i
    letI : IsIso E.hom := E.isIso_hom
    letI hopen : IsOpenImmersion E.hom := inferInstance
    exact @isReduced_of_isOpenImmersion _ _ E.hom hopen inferInstance
  exact AlgebraicGeometry.IsReduced.of_openCover _ 𝒰

/-- Structure morphism of the glued sector to the ORIGINAL coefficient scheme. -/
def smoothTwoOriginalGluedStructure :
    SmoothTwoOriginalGlued R ⟶ Spec (CommRingCat.of R) :=
  smoothTwoGluedStructure (SmoothSpectatorCoefficients R 2) (smoothSpectatorUnit R 2) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (SmoothSpectatorCoefficients R 2)))

theorem smoothTwoOriginalGluedStructure_smooth :
    Smooth (smoothTwoOriginalGluedStructure R) := by
  haveI := smoothTwoGluedStructure_smooth (SmoothSpectatorCoefficients R 2)
    (smoothSpectatorUnit R 2)
  haveI : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap R (SmoothSpectatorCoefficients R 2)))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (smoothSpectatorCoefficients_smooth R 2))
  unfold smoothTwoOriginalGluedStructure
  infer_instance

/-- Strict normal crossings of the boundary at EVERY point of the glued sector, with
regular strata of exact codimension, measured in a chart containing the point. -/
theorem smoothTwoOriginalGlued_snc_everywhere (K : Type) [Field K]
    (x : ↥(SmoothTwoOriginalGlued K)) :
    ∃ (i : Fin 2) (p : PrimeSpectrum (SmoothTwoActualChartRing K)),
      (smoothTwoOriginalGlueData K).ι i p = x ∧
      IsStrictNormalCrossingsAt smoothTwoActualBoundaryLabels
        (smoothTwoActualBoundaryGenerator K) p.asIdeal ∧
      ∀ T ⊆ smoothTwoActualBoundaryLabels,
        smoothTwoActualChartStratumIdeal K T ≤ p.asIdeal →
        SmoothTwoActualLocalStratumRegular (SmoothTwoActualChartRing K)
            (smoothTwoActualChartStratumIdeal K T) p.asIdeal ∧
          ringKrullDim (SmoothTwoActualChartStratumLocalRing K T p.asIdeal) + T.card =
            ringKrullDim (Localization.AtPrime p.asIdeal) := by
  obtain ⟨i, y, hy⟩ := (smoothTwoOriginalGlueData K).ι_jointly_surjective x
  change Fin 2 at i
  change PrimeSpectrum (SmoothTwoActualChartRing K) at y
  exact ⟨i, y, hy, smoothTwoActualChart_isStrictNormalCrossingsAt K y.asIdeal,
    fun T hT hp => smoothTwoActualChart_actualStrata_regular K T hT y.asIdeal hp⟩

/-- SIMULTANEOUS consumer for the glued `r = 2` sector: everything below concerns the
SAME glued scheme `SmoothTwoOriginalGlued K` with the SAME original parameter. -/
theorem smoothTwoActiveGluedSector_complete (K : Type) [Field K]
    (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    -- two charts, glued along the actual overlap by the constructed transition
    (smoothTwoOriginalGlueData K).J = Fin 2 ∧
    (∀ i : Fin 2, IsOpenImmersion ((smoothTwoOriginalGlueData K).ι i)) ∧
    (∀ x : ↥(SmoothTwoOriginalGlued K), ∃ i y, (smoothTwoOriginalGlueData K).ι i y = x) ∧
    -- global morphism into the ORIGINAL quotient restricting to the explicit charts
    (∀ i : Fin 2, (smoothTwoOriginalGlueData K).ι i ≫ smoothTwoOriginalGluedToOriginal K e =
      Spec.map (CommRingCat.ofHom ((smoothTwoOriginalChartHom e i).comp
        (algebraMap (SmoothFourEquationRing K) (SmoothOriginalSpectatorOpenRing K e))))) ∧
    -- the global parameter is the ORIGINAL `s`, and is `ab` on charts
    smoothTwoOriginalGluedParameter K e =
      smoothTwoOriginalGluedToOriginal K e ≫ smoothFourOriginalParameterSpecMap K ∧
    (∀ i : Fin 2, (smoothTwoOriginalGlueData K).ι i ≫ smoothTwoOriginalGluedParameter K e =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := K)
        (∏ j ∈ smoothTwoActualBoundaryLabels, smoothTwoActualBoundaryGenerator K j)))) ∧
    -- smooth total space over the original coefficient field
    Smooth (smoothTwoOriginalGluedStructure K) ∧
    -- the literal original-`s` zero fibre: chart covering and global reducedness
    (∀ z : ↥(SmoothTwoOriginalGluedZeroFiber K e),
      ∃ i y, smoothTwoOriginalZeroFiberChartι K e i y = z) ∧
    AlgebraicGeometry.IsReduced (SmoothTwoOriginalGluedZeroFiber K e) ∧
    -- strict normal crossings at every point
    (∀ x : ↥(SmoothTwoOriginalGlued K),
      ∃ (i : Fin 2) (p : PrimeSpectrum (SmoothTwoActualChartRing K)),
        (smoothTwoOriginalGlueData K).ι i p = x ∧
        IsStrictNormalCrossingsAt smoothTwoActualBoundaryLabels
          (smoothTwoActualBoundaryGenerator K) p.asIdeal) := by
  refine ⟨rfl, (smoothTwoOriginalGlueData K).ι_isOpenImmersion,
    (smoothTwoOriginalGlueData K).ι_jointly_surjective,
    ι_smoothTwoOriginalGluedToOriginal K e, rfl, ?_, smoothTwoOriginalGluedStructure_smooth K,
    smoothTwoOriginalZeroFiber_chart_cover K e,
    smoothTwoOriginalGluedZeroFiber_isReduced K e, ?_⟩
  · intro i
    rw [ι_smoothTwoOriginalGluedParameter, smoothTwoActualBoundaryGenerator_product]
  · intro x
    obtain ⟨i, p, hp, hsnc, -⟩ := smoothTwoOriginalGlued_snc_everywhere K x
    exact ⟨i, p, hp, hsnc⟩

end

end E11Paper1

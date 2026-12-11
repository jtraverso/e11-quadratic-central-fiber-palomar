module

public import E11Paper1.CoordinateChartStrictSNC
public import E11Paper1.StrictNormalCrossingsLocalization
public import E11Paper1.SmoothTwoActiveCharts

@[expose] public section

namespace E11Paper1
noncomputable section
open IsLocalRing
attribute [local instance] MvPolynomial.algebraMvPolynomial

/- The ACTUAL two-active charts, not an assumed coordinate presentation.
   This closes their local boundary gate, not their gluing. -/

theorem isStrictNormalCrossingsAt_actualLocalization
    {A S : Type} {ι : Type*} [CommRing A] [CommRing S] [Algebra A S]
    [IsNoetherianRing A] (M : Submonoid A) [IsLocalization M S]
    {L : Finset ι} {g : ι → A}
    (hA : ∀ (q : Ideal A) [q.IsPrime], IsStrictNormalCrossingsAt L g q)
    (p : Ideal S) [p.IsPrime] :
    IsStrictNormalCrossingsAt L (fun r => algebraMap A S (g r)) p := by
  set q := p.comap (algebraMap A S)
  letI : Algebra A (Localization.AtPrime p) := inferInstance
  letI : IsScalarTower A S (Localization.AtPrime p) :=
    inferInstance
  letI : IsLocalization.AtPrime (Localization.AtPrime p) q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      M (Localization.AtPrime p) p
  have h := hA q
  let φ := IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q) (Localization.AtPrime p)
  have hφ : ∀ a : A, φ (algebraMap A (Localization.AtPrime q) a) =
      algebraMap S (Localization.AtPrime p) (algebraMap A S a) :=
    fun a => φ.commutes a
  have hdim : ringKrullDim (Localization.AtPrime p) =
      ringKrullDim (Localization.AtPrime q) :=
    (ringKrullDim_eq_of_ringEquiv φ.toRingEquiv).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hdim, ← h.regular, maximalIdeal_spanFinrank_eq_of_ringEquiv φ.toRingEquiv]
  · intro r hr hrp
    have hu := h.unit_of_notMem r hr hrp
    rw [← hφ]
    exact hu.map φ
  · obtain ⟨n, y, hd, hs⟩ := h.parameters
    refine ⟨n, fun j => φ (y j), ?_, ?_⟩
    · rw [hdim]; exact hd
    · have hrange : Set.range (Sum.elim
          (fun r : {r // r ∈ L ∧ algebraMap A S (g r) ∈ p} =>
            algebraMap S (Localization.AtPrime p) (algebraMap A S (g r)))
          (fun j => φ (y j))) =
          (φ.toRingEquiv : Localization.AtPrime q →+* Localization.AtPrime p) ''
            Set.range (Sum.elim
              (fun r : {r // r ∈ L ∧ g r ∈ q} =>
                algebraMap A (Localization.AtPrime q) (g r)) y) := by
        rw [← Set.range_comp]
        congr 1
        funext x
        rcases x with r | j
        · exact (hφ _).symm
        · rfl
      rw [hrange, ← Ideal.map_span, hs, map_maximalIdeal_of_ringEquiv]

abbrev SmoothTwoChartPolynomialRing (K : Type) [CommRing K] :=
  MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)

abbrev SmoothTwoActualChartRing (K : Type) [CommRing K] :=
  MvPolynomial (Fin 2) (SmoothSpectatorCoefficients K 2)

def smoothTwoChartPolynomialEquiv (K : Type) [CommRing K] :
    SmoothTwoChartPolynomialRing K ≃ₐ[K] MvPolynomial (Fin 4) K :=
  (MvPolynomial.sumAlgEquiv K (Fin 2) (Fin 2)).symm.trans
    (MvPolynomial.renameEquiv K (finSumFinEquiv (m := 2) (n := 2)))

local instance smoothTwoActualChart_isLocalization (K : Type) [CommRing K] :
    IsLocalization.Away
      (MvPolynomial.C (σ := Fin 2) (smoothSpectatorProduct K 2))
      (SmoothTwoActualChartRing K) := by
  simpa only [Submonoid.map_powers] using
    (inferInstance : IsLocalization
      ((Submonoid.powers (smoothSpectatorProduct K 2)).map
        (MvPolynomial.C (σ := Fin 2))) (SmoothTwoActualChartRing K))

def smoothTwoActualBoundaryLabels : Finset (Fin 4) := {0, 1}

def smoothTwoActualBoundaryGenerator (K : Type) [CommRing K]
    (j : Fin 4) : SmoothTwoActualChartRing K :=
  algebraMap (SmoothTwoChartPolynomialRing K) (SmoothTwoActualChartRing K)
    ((smoothTwoChartPolynomialEquiv K).symm (MvPolynomial.X j))

theorem smoothTwoChartPolynomialEquiv_symm_X_left (K : Type) [CommRing K]
    (j : Fin 2) :
    (smoothTwoChartPolynomialEquiv K).symm
      (MvPolynomial.X (finSumFinEquiv (m := 2) (n := 2) (Sum.inl j))) = MvPolynomial.X j := by
  change MvPolynomial.sumAlgEquiv K (Fin 2) (Fin 2)
    ((MvPolynomial.renameEquiv K (finSumFinEquiv (m := 2) (n := 2))).symm
      (MvPolynomial.X (finSumFinEquiv (m := 2) (n := 2) (Sum.inl j)))) = _
  rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.symm_apply_apply]
  exact MvPolynomial.sumAlgEquiv_X_inl K (Fin 2) (Fin 2) j

theorem smoothTwoActualBoundaryGenerator_left (K : Type) [CommRing K]
    (j : Fin 2) :
    smoothTwoActualBoundaryGenerator K (finSumFinEquiv (m := 2) (n := 2) (Sum.inl j)) =
      MvPolynomial.X j := by
  rw [smoothTwoActualBoundaryGenerator, smoothTwoChartPolynomialEquiv_symm_X_left]
  simp only [MvPolynomial.algebraMap_def, MvPolynomial.map_X]

theorem smoothTwoActualBoundaryGenerator_zero (K : Type) [CommRing K] :
    smoothTwoActualBoundaryGenerator K 0 = MvPolynomial.X 0 :=
  smoothTwoActualBoundaryGenerator_left K 0

theorem smoothTwoActualBoundaryGenerator_one (K : Type) [CommRing K] :
    smoothTwoActualBoundaryGenerator K 1 = MvPolynomial.X 1 :=
  smoothTwoActualBoundaryGenerator_left K 1

theorem smoothTwoActualBoundaryGenerator_product (K : Type) [CommRing K] :
    (∏ j ∈ smoothTwoActualBoundaryLabels, smoothTwoActualBoundaryGenerator K j) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [smoothTwoActualBoundaryLabels, smoothTwoActualBoundaryGenerator_zero,
    smoothTwoActualBoundaryGenerator_one]

def smoothTwoActualChartStratumIdeal (K : Type) [CommRing K] (T : Finset (Fin 4)) :
    Ideal (SmoothTwoActualChartRing K) :=
  T.sup (fun j => Ideal.span {smoothTwoActualBoundaryGenerator K j})

abbrev SmoothTwoActualLocalStratumQuotient (A : Type) [CommRing A]
    (I : Ideal A) (p : Ideal A) [p.IsPrime] :=
  Localization.AtPrime p ⧸ I.map (algebraMap A (Localization.AtPrime p))

abbrev SmoothTwoActualLocalStratumRegular (A : Type) [CommRing A]
    (I : Ideal A) (p : Ideal A) [p.IsPrime] :=
  IsRegularLocalDomainQuotient (I.map (algebraMap A (Localization.AtPrime p)))

abbrev SmoothTwoActualChartStratumLocalRing (K : Type) [CommRing K]
    (T : Finset (Fin 4)) (p : Ideal (SmoothTwoActualChartRing K)) [p.IsPrime] :=
  SmoothTwoActualLocalStratumQuotient (SmoothTwoActualChartRing K)
    (smoothTwoActualChartStratumIdeal K T) p

theorem smoothTwoActualChart_isStrictNormalCrossingsAt (K : Type) [Field K]
    (p : Ideal (SmoothTwoActualChartRing K)) [p.IsPrime] :
    IsStrictNormalCrossingsAt smoothTwoActualBoundaryLabels
      (smoothTwoActualBoundaryGenerator K) p := by
  simpa only [smoothTwoActualBoundaryGenerator] using!
    (isStrictNormalCrossingsAt_actualLocalization
    (A := SmoothTwoChartPolynomialRing K) (S := SmoothTwoActualChartRing K)
    (Submonoid.powers (MvPolynomial.C (σ := Fin 2) (smoothSpectatorProduct K 2)))
    (fun q _ => coordinateChart_isStrictNormalCrossingsAt K
      (smoothTwoChartPolynomialEquiv K) smoothTwoActualBoundaryLabels q) p)

theorem smoothTwoActualChart_actualStrata_regular (K : Type) [Field K]
    (T : Finset (Fin 4)) (hT : T ⊆ smoothTwoActualBoundaryLabels)
    (p : Ideal (SmoothTwoActualChartRing K)) [p.IsPrime]
    (hp : smoothTwoActualChartStratumIdeal K T ≤ p) :
    SmoothTwoActualLocalStratumRegular (SmoothTwoActualChartRing K)
      (smoothTwoActualChartStratumIdeal K T) p ∧
    ringKrullDim (SmoothTwoActualChartStratumLocalRing K T p) + T.card =
      ringKrullDim (Localization.AtPrime p) := by
  have hSNC := smoothTwoActualChart_isStrictNormalCrossingsAt K p
  have hmem : ∀ j ∈ T, smoothTwoActualBoundaryGenerator K j ∈ p := by
    intro j hj
    exact hp ((Finset.le_sup (f := fun j => Ideal.span {smoothTwoActualBoundaryGenerator K j}) hj)
      (Ideal.mem_span_singleton_self _))
  obtain ⟨hreg, hdim, _⟩ := hSNC.stratum_regular T hT hmem
  have hideal : (smoothTwoActualChartStratumIdeal K T).map
      (algebraMap (SmoothTwoActualChartRing K) (Localization.AtPrime p)) =
      Ideal.span ((algebraMap (SmoothTwoActualChartRing K) (Localization.AtPrime p) ∘
        smoothTwoActualBoundaryGenerator K) '' T) := by
    have hI : smoothTwoActualChartStratumIdeal K T =
        Ideal.span (smoothTwoActualBoundaryGenerator K '' (T : Set (Fin 4))) :=
      finset_sup_span_singleton T (smoothTwoActualBoundaryGenerator K)
    rw [hI, Ideal.map_span, Set.image_comp]
  dsimp only [SmoothTwoActualLocalStratumRegular, SmoothTwoActualChartStratumLocalRing,
    SmoothTwoActualLocalStratumQuotient]
  rw [hideal]
  exact ⟨hreg, hdim⟩

structure SmoothTwoActiveChartBoundaryGate (K : Type) [Field K] where
  original_parameter : ∀ (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) (i : Fin 2),
    smoothTwoOriginalChartHom e i
      (algebraMap (SmoothFourEquationRing K) (SmoothOriginalSpectatorOpenRing K e)
        (smoothFourEquationS K)) =
      ∏ j ∈ smoothTwoActualBoundaryLabels, smoothTwoActualBoundaryGenerator K j
  fiber_reduced : _root_.IsReduced
    (SmoothTwoUnitChartCentralFiberRing (SmoothSpectatorCoefficients K 2))
  intrinsic_snc : ∀ (p : Ideal (SmoothTwoActualChartRing K)) [p.IsPrime],
    IsStrictNormalCrossingsAt smoothTwoActualBoundaryLabels
      (smoothTwoActualBoundaryGenerator K) p
  strata : ∀ (T : Finset (Fin 4)) (_hT : T ⊆ smoothTwoActualBoundaryLabels)
    (p : Ideal (SmoothTwoActualChartRing K)) [p.IsPrime],
    smoothTwoActualChartStratumIdeal K T ≤ p →
    SmoothTwoActualLocalStratumRegular (SmoothTwoActualChartRing K)
      (smoothTwoActualChartStratumIdeal K T) p ∧
    ringKrullDim (SmoothTwoActualChartStratumLocalRing K T p) + T.card =
      ringKrullDim (Localization.AtPrime p)

def smoothTwoActiveChartBoundaryGate (K : Type) [Field K] :
    SmoothTwoActiveChartBoundaryGate K where
  original_parameter e i := by
    rw [smoothTwoOriginalChartHom_s, smoothTwoActualBoundaryGenerator_product]
  fiber_reduced := smoothTwoOriginalChartCentralFiber_reduced K
  intrinsic_snc p _ := smoothTwoActualChart_isStrictNormalCrossingsAt K p
  strata T hT p _ hp := smoothTwoActualChart_actualStrata_regular K T hT p hp

theorem smoothTwoActiveChartBoundary_complete (K : Type) [Field K] :
    Nonempty (SmoothTwoActiveChartBoundaryGate K) :=
  ⟨smoothTwoActiveChartBoundaryGate K⟩

end
end E11Paper1

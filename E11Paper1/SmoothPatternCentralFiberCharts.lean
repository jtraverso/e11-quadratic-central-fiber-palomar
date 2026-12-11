module

public import E11Paper1.SmoothPatternGlobalRayIdeals
public import E11Paper1.AffinePrincipalZeroFiber
public import E11Paper1.SmoothPatternChartSNC
public import E11Paper1.ChartComponentSeparation
public import E11Paper1.SmoothTwoActiveGluing

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

noncomputable section

/-!
# The literal zero fibre over a smooth chart

Over any open piece mapping to the chart parameter `t ↦ X₀X₁X₂X₃`, the
restriction of the literal zero fibre is canonically the spectrum of
`R[X₀,…,X₃] ⧸ (X₀X₁X₂X₃)`; the comparison is derived from fibre squares. Over a
field this quotient is reduced, since the coordinate product is squarefree.
-/

/-- The chart parameter is evaluation at the coordinate product. -/
theorem smoothChartToParameterSpec_eq_principal (R : Type) [CommRing R] :
    smoothChartToParameterSpec R =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := R)
        (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)))) := by
  unfold smoothChartToParameterSpec
  congr 2

/-- The chart restriction of the literal zero fibre. -/
def chartZeroFiberIso (R : Type) [CommRing R] {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ Y)
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    pullback u (pullback.fst g (polynomialZeroLocusι R)) ≅
      Spec (CommRingCat.of (MvPolynomial (Fin 4) R ⧸
        Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)})) :=
  pullbackRightPullbackFstIso g (polynomialZeroLocusι R) u ≪≫
    pullback.congrHom (hu.trans (smoothChartToParameterSpec_eq_principal R)) rfl ≪≫
      (principalZeroFiber_isPullback (R := R)
        (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R))).isoPullback.symm

theorem chartZeroFiberIso_inv_fst (R : Type) [CommRing R] {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ Y)
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    (chartZeroFiberIso R g u hu).inv ≫ pullback.fst u _ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)}))) := by
  exact principalChartZeroFiberIso_inv_fst
    (∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)) g u
    (hu.trans (smoothChartToParameterSpec_eq_principal R))

/-- The open immersion of the chart quotient spectrum into the literal fibre. -/
def chartZeroFiberι (R : Type) [CommRing R] {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ Y)
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    Spec (CommRingCat.of (MvPolynomial (Fin 4) R ⧸
        Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)})) ⟶
      pullback g (polynomialZeroLocusι R) :=
  (chartZeroFiberIso R g u hu).inv ≫ pullback.snd u _

instance chartZeroFiberι_isOpenImmersion (R : Type) [CommRing R] {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ Y) [IsOpenImmersion u]
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    IsOpenImmersion (chartZeroFiberι R g u hu) := by
  unfold chartZeroFiberι
  infer_instance

theorem chartZeroFiberι_comp (R : Type) [CommRing R] {Y : Scheme}
    (g : Y ⟶ Spec (CommRingCat.of (Polynomial R)))
    (u : Spec (CommRingCat.of (MvPolynomial (Fin 4) R)) ⟶ Y)
    (hu : u ≫ g = smoothChartToParameterSpec R) :
    chartZeroFiberι R g u hu ≫ pullback.fst g (polynomialZeroLocusι R) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) R)}))) ≫ u := by
  rw [chartZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    chartZeroFiberIso_inv_fst]

/-! ## Reducedness of the chart quotient -/

theorem squarefree_prod_X (K : Type) [Field K] (s : Finset (Fin 4)) :
    Squarefree (∏ k ∈ s, (X k : MvPolynomial (Fin 4) K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine squarefree_mul_iff.mpr ⟨(X_prime (R := K)).irreducible.isRelPrime_iff_not_dvd.mpr ?_,
      (X_prime (R := K)).squarefree, ih⟩
    intro hd
    obtain ⟨k, hk, hdk⟩ := ((X_prime (R := K)).dvd_finset_prod_iff _).mp hd
    rw [X_dvd_X] at hdk
    exact ha (hdk ▸ hk)

theorem span_prod_X_isRadical (K : Type) [Field K] :
    (Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K)}).IsRadical := by
  rintro y ⟨n, hn⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  exact (squarefree_prod_X K Finset.univ).isRadical n y hn

instance chartZeroFiberQuotient_isReduced (K : Type) [Field K] :
    _root_.IsReduced (MvPolynomial (Fin 4) K ⧸
      Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K)}) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (span_prod_X_isRadical K)

/-! ## Supports of affine ideal sheaves -/

theorem mem_support_specIdealSheafOfIdeal {A : Type} [CommRing A] (J : Ideal A)
    (z : Spec (CommRingCat.of A)) :
    z ∈ (specIdealSheafOfIdeal J).support ↔ J ≤ (z : PrimeSpectrum A).asIdeal := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← specQuotientKer_eq_specIdealSheafOfIdeal]
  rw [← SetLike.mem_coe, Scheme.Hom.support_ker]
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) =
      PrimeSpectrum.zeroLocus (J : Set A) := by
    erw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    show PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk J) : Set A) = _
    rw [Ideal.mk_ker]
  rw [hrange]
  exact (congrArg (fun s => z ∈ s)
    (PrimeSpectrum.isClosed_zeroLocus (J : Set A)).closure_eq).to_iff.trans
    (PrimeSpectrum.mem_zeroLocus _ _)

/-! ## The minimal-prime structure of a chart ray -/

theorem span_X_mem_minimalPrimes_span_prod (K : Type) [Field K] (k : Fin 4) :
    Ideal.span {(X k : MvPolynomial (Fin 4) K)} ∈
      (Ideal.span {∏ l : Fin 4, (X l : MvPolynomial (Fin 4) K)}).minimalPrimes := by
  classical
  have hprime : (Ideal.span {(X k : MvPolynomial (Fin 4) K)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero k)).mpr X_prime
  refine ⟨⟨hprime, ?_⟩, fun q hq hle => ?_⟩
  · rw [Ideal.span_singleton_le_span_singleton]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  · obtain ⟨hqp, hgq⟩ := hq
    have hprod : ∏ l : Fin 4, (X l : MvPolynomial (Fin 4) K) ∈ q :=
      hgq (Ideal.mem_span_singleton_self _)
    haveI := hqp
    obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    have hkl : (X k : MvPolynomial (Fin 4) K) ∣ X l := Ideal.mem_span_singleton.mp (hle hl)
    rw [X_dvd_X] at hkl
    subst hkl
    exact (Ideal.span_singleton_le_iff_mem _).mpr hl

theorem smoothCellRayIdeal_top_or_minimalPrime (K : Type) [Field K] {c : SmoothCell}
    (hc : Function.Injective c) (r : SmoothRay) :
    Ideal.span {smoothCellRayGenerator K c r} = ⊤ ∨
      Ideal.span {smoothCellRayGenerator K c r} ∈
        (Ideal.span {∏ l : Fin 4, (X l : MvPolynomial (Fin 4) K)}).minimalPrimes := by
  by_cases h : ∃ k, c k = r
  · obtain ⟨k, hk⟩ := h
    right
    rw [smoothCellRayGen_eq_X hc hk]
    exact span_X_mem_minimalPrimes_span_prod K k
  · push_neg at h
    left
    rw [smoothCellRayGen_eq_one h, Ideal.span_singleton_one]

theorem smoothCellRayIdeal_localization_isDomain (K : Type) [Field K] {c : SmoothCell}
    (hc : Function.Injective c) (r : SmoothRay) (p : Ideal (MvPolynomial (Fin 4) K))
    [p.IsPrime] (hp : Ideal.span {smoothCellRayGenerator K c r} ≤ p) :
    IsDomain (Localization.AtPrime p ⧸ (Ideal.span {smoothCellRayGenerator K c r}).map
      (algebraMap _ (Localization.AtPrime p))) := by
  have hp' : smoothCellRayStratumIdeal K c {r} ≤ p := by
    rw [smoothCellRayStratumIdeal, Finset.sup_singleton]; exact hp
  have h := (smoothCellChart_actualStrata_regular K hc {r} p hp').1.2.2
  rw [smoothCellRayStratumIdeal, Finset.sup_singleton] at h
  exact h

/-! ## Reducedness and components of the literal fibre on the pattern scheme -/

section Pattern

variable (K : Type) [Field K] (P : List SmoothCell) (hP : P ∈ smoothDistinctPatternCellLists)
  (g : (smoothPatternGlueData K P hP).glued ⟶ Spec (CommRingCat.of (Polynomial K)))
  (hg : ∀ i, (smoothPatternGlueData K P hP).ι i ≫ g = smoothChartToParameterSpec K)

include hg in
/-- The literal zero fibre of a parameter restricting to `X₀X₁X₂X₃` on every chart
is reduced. -/
theorem smoothPatternZeroFiber_isReduced :
    AlgebraicGeometry.IsReduced (pullback g (polynomialZeroLocusι K)) := by
  let 𝒰 := (smoothPatternGlueData K P hP).openCover.pullback₂
    (pullback.fst g (polynomialZeroLocusι K))
  haveI : ∀ i, AlgebraicGeometry.IsReduced (𝒰.X i) := fun i => by
    let e := chartZeroFiberIso K g ((smoothPatternGlueData K P hP).ι i) (hg i)
    exact @isReduced_of_isOpenImmersion _ _ e.hom
      (@IsOpenImmersion.of_isIso _ _ e.hom e.isIso_hom) inferInstance
  exact AlgebraicGeometry.IsReduced.of_openCover _ 𝒰

include hg in
/-- Every point of the literal fibre lies in a chart quotient spectrum. -/
theorem smoothPatternZeroFiber_chart_cover (z : ↥(pullback g (polynomialZeroLocusι K))) :
    ∃ i y, chartZeroFiberι K g ((smoothPatternGlueData K P hP).ι i) (hg i) y = z := by
  obtain ⟨i, x, hx⟩ := (smoothPatternGlueData K P hP).ι_jointly_surjective
    (pullback.fst g (polynomialZeroLocusι K) z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  let e := chartZeroFiberIso K g ((smoothPatternGlueData K P hP).ι i) (hg i)
  let f := chartZeroFiberι K g ((smoothPatternGlueData K P hP).ι i) (hg i)
  refine ⟨i, e.hom w, ?_⟩
  have he : e.hom ≫ f = pullback.snd ((smoothPatternGlueData K P hP).ι i) _ := by
    change e.hom ≫ e.inv ≫ _ = _
    exact e.hom_inv_id_assoc _
  exact (Scheme.Hom.comp_apply e.hom f w).symm.trans <|
    (congrArg (fun m => m w) he).trans hw

include hg in
/-- The trace of a global ideal sheaf on a chart quotient spectrum. -/
theorem smoothPatternZeroFiber_chart_mem_support (I : (smoothPatternGlueData K P hP).glued.IdealSheafData)
    (i : Fin P.length) (J : Ideal (MvPolynomial (Fin 4) K))
    (hI : I.comap ((smoothPatternGlueData K P hP).ι i) = specIdealSheafOfIdeal J)
    (y : Spec (CommRingCat.of (MvPolynomial (Fin 4) K ⧸
      Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K)}))) :
    pullback.fst g (polynomialZeroLocusι K)
        (chartZeroFiberι K g ((smoothPatternGlueData K P hP).ι i) (hg i) y) ∈ I.support ↔
      J ≤ (y : PrimeSpectrum _).asIdeal.comap (Ideal.Quotient.mk _) := by
  rw [← Scheme.Hom.comp_apply,
    chartZeroFiberι_comp K g ((smoothPatternGlueData K P hP).ι i) (hg i)]
  erw [Scheme.Hom.comp_apply]
  have h := mem_support_specIdealSheafOfIdeal J
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K)}))) y)
  erw [← hI, Scheme.IdealSheafData.support_comap] at h
  exact h

include hg in
/-- Same-label separation and support exhaustion by genuine irreducible components
of the literal fibre, for a global ideal restricting to the ray ideal on each chart. -/
theorem smoothPatternZeroFiber_components (r : SmoothRay)
    (I : (smoothPatternGlueData K P hP).glued.IdealSheafData)
    (hI : ∀ i, I.comap ((smoothPatternGlueData K P hP).ι i) =
      specIdealSheafOfIdeal (Ideal.span {smoothCellRayGenerator K (P.get i) r})) :
    (∀ C D : irreducibleComponents ↥(pullback g (polynomialZeroLocusι K)), C ≠ D →
      (C : Set ↥(pullback g (polynomialZeroLocusι K))) ⊆
        pullback.fst g (polynomialZeroLocusι K) ⁻¹' I.support →
      (D : Set ↥(pullback g (polynomialZeroLocusι K))) ⊆
        pullback.fst g (polynomialZeroLocusι K) ⁻¹' I.support →
      Disjoint (C : Set ↥(pullback g (polynomialZeroLocusι K)))
        (D : Set ↥(pullback g (polynomialZeroLocusι K)))) ∧
    (∀ x : ↥(pullback g (polynomialZeroLocusι K)),
      pullback.fst g (polynomialZeroLocusι K) x ∈ I.support ↔
        ∃ C : irreducibleComponents ↥(pullback g (polynomialZeroLocusι K)),
          x ∈ (C : Set ↥(pullback g (polynomialZeroLocusι K))) ∧
          (C : Set ↥(pullback g (polynomialZeroLocusι K))) ⊆
            pullback.fst g (polynomialZeroLocusι K) ⁻¹' I.support) :=
  chartCover_components_separation_exhaustion
    (A := fun _ : Fin P.length => MvPolynomial (Fin 4) K)
    (fun _ => ∏ k : Fin 4, (X k : MvPolynomial (Fin 4) K))
    (fun i => Ideal.span {smoothCellRayGenerator K (P.get i) r})
    (fun i => smoothCellRayIdeal_top_or_minimalPrime K
      (smoothDistinctPattern_cell_injective hP i) r)
    (fun i p _ hp => smoothCellRayIdeal_localization_isDomain K
      (smoothDistinctPattern_cell_injective hP i) r p hp)
    (fun i y => chartZeroFiberι K g ((smoothPatternGlueData K P hP).ι i) (hg i) y)
    (fun i => by
      let u := (smoothPatternGlueData K P hP).ι i
      let f := chartZeroFiberι K g u (hg i)
      letI : IsOpenImmersion f := @chartZeroFiberι_isOpenImmersion K _ _ g u
        ((smoothPatternGlueData K P hP).ι_isOpenImmersion i) (hg i)
      exact f.isOpenEmbedding)
    (smoothPatternZeroFiber_chart_cover K P hP g hg)
    _ (I.support.isClosed.preimage (pullback.fst g (polynomialZeroLocusι K)).continuous)
    (fun i y => smoothPatternZeroFiber_chart_mem_support K P hP g hg I i _ (hI i) y)

end Pattern

end

end E11Paper1

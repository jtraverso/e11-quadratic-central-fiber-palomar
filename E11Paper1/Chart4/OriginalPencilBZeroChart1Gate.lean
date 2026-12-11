module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1ModifiedFamily

@[expose] public section

/-!
# The bounded gate BZERO-CHART1-EFFECTIVE-MODIFICATION

On the ONE glued local scheme `BZeroChart1OrderedModifiedFamily` (module
`OriginalPencilBZeroChart1ModifiedFamily`) we prove:

* G3: its morphism to the R54 patch `BZeroIncidenceGluedFamily` is surjective on ALL scheme
  points (via residue-field-valued lifts, finished as a theorem about scheme carriers);
* G4: it is smooth over `Spec ℂ` (before any base change), the full ORIGINAL parameter `t` is
  coordinate 4 on every chart, and the literal `t = 0` fibre is covered by the chart fibres;
* G1/G2 pair intersections as pullback squares;
* G5: the consumer `bZeroChart1OrderedModifiedFamily_completeGate`.

Scope: a LOCAL construction over original chart 1 only.  It is not identified with the
manuscript's global ordered modification, does not cover `OriginalPencilGlobalFamily` or the
other ten original charts, claims no blow-up universal property for the raw quotient charts,
and performs no `t = s²` base change, normalization or refinement.  The chart maps to the old
singular patch are NOT open immersions (the modification is not an isomorphism over the centre).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## G3: surjectivity on all scheme points -/

/-- The second-centre point lift over an arbitrary field over `ℂ`. -/
theorem bZeroSecond_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (a : Fin 6 → K)
    (h : ∀ j, aeval a (bZeroIncidenceRelations .x0 j) = 0) :
    ∃ side b, (∀ j, aeval b (bZeroSecondRelations side j) = 0) ∧
      ∀ i, aeval b (bZeroSecondSubst side (X i)) = a i := by
  have h0 := h 0
  have h1 := h 1
  simp [bZeroIncidenceRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  by_cases ha1 : a 1 = 0
  · by_cases ha4 : a 4 = 0
    · refine ⟨.slope, ![a 0, 0, a 2, a 3, 0, a 5], ?_, ?_⟩
      · intro j; fin_cases j
        · simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit,
            BZeroSaturationTask.substVar, Function.update]
          simp [ha1] at h0; linear_combination h0
        · simp [bZeroSecondRelations]
      · intro i; fin_cases i <;>
          simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update, ha1, ha4]
    · have ha5 : a 5 = 0 := by
        have : a 4 * a 5 = 0 := by rw [ha1] at h1; linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left ha4
      refine ⟨.x1, ![a 0, 0, a 2, a 3, a 4, -(a 2 * a 3) / a 4], ?_, ?_⟩
      · intro j; fin_cases j <;>
          simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit]
        · simp [ha1, ha5] at h0; linear_combination h0
        · field_simp; ring
      · intro i; fin_cases i <;>
          simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update, ha1, ha5]
  · refine ⟨.x1, ![a 0, a 1, a 2, a 3, a 4, a 5 / a 1], ?_, ?_⟩
    · intro j; fin_cases j <;>
        simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit]
      · field_simp; linear_combination h0
      · field_simp; linear_combination h1
    · intro i; fin_cases i <;>
        simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]
      field_simp

/-- The third-centre point lift over an arbitrary field over `ℂ`. -/
theorem bZeroThird_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (c : Fin 6 → K)
    (h : ∀ j, aeval c (bZeroSecondRelations .x1 j) = 0) :
    ∃ side d, (∀ j, aeval d (bZeroThirdRelations side j) = 0) ∧
      ∀ i, aeval d (bZeroThirdSubst side (X i)) = c i := by
  have h0 := h 0
  have h1 := h 1
  simp [bZeroSecondRelations, BZeroSaturationTask.ambientSparse_explicit] at h0 h1
  by_cases hc2 : c 2 = 0
  · by_cases hc4 : c 4 = 0
    · refine ⟨.slope, ![c 0, c 1, 0, c 3, 0, c 5], ?_, ?_⟩
      · intro j; fin_cases j
        · simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit,
            BZeroSaturationTask.substVar, Function.update]
          simp [hc2] at h0; linear_combination h0
        · simp [bZeroThirdRelations]
      · intro i; fin_cases i <;>
          simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update, hc2, hc4]
    · have hc5 : c 5 = 0 := by
        have : c 4 * c 5 = 0 := by rw [hc2] at h1; linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hc4
      refine ⟨.x2, ![c 0, c 1, 0, c 3, c 4, -c 3 / c 4], ?_, ?_⟩
      · intro j; fin_cases j <;>
          simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit]
        · simp [hc2, hc5] at h0; linear_combination h0
        · field_simp; ring
      · intro i; fin_cases i <;>
          simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update, hc2, hc5]
  · refine ⟨.x2, ![c 0, c 1, c 2, c 3, c 4, c 5 / c 2], ?_, ?_⟩
    · intro j; fin_cases j <;>
        simp [bZeroThirdRelations, BZeroSaturationTask.ambientSparse_explicit]
      · field_simp; linear_combination h0
      · field_simp; linear_combination h1
    · intro i; fin_cases i <;>
        simp [bZeroThirdSubst, BZeroSaturationTask.substVar, Function.update]
      field_simp

theorem aeval_algHom_apply_field {K : Type} [CommRing K] [Algebra ℂ K]
    (φ : BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient) (d : Fin 6 → K)
    (p : BZeroIncidenceAmbient) :
    aeval d (φ p) = aeval (fun i => aeval d (φ (X i))) p := by
  have : (aeval d).comp φ = aeval (fun i => aeval d (φ (X i))) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  exact congrArg (fun f => f p) this

/-- **Field-valued point lift.**  Every `K`-point of the R54 x0-chart (`K` any field over `ℂ`,
e.g. a residue field) lifts, under the actual composite chart map, to a `K`-point of one of the
three final charts `P, Q, R`. -/
theorem bZeroFinal_point_lift_field {K : Type} [Field K] [Algebra ℂ K] (a : Fin 6 → K)
    (h : ∀ j, aeval a (bZeroIncidenceRelations .x0 j) = 0) :
    (∃ d, (∀ j, aeval d (bZeroSecondRelations .slope j) = 0) ∧
        ∀ i, aeval d (bZeroSecondSubst .slope (X i)) = a i) ∨
    (∃ d, (∀ j, aeval d (bZeroThirdRelations .x2 j) = 0) ∧
        ∀ i, aeval d (bZeroThirdSubst .x2 (bZeroSecondSubst .x1 (X i))) = a i) ∨
    (∃ d, (∀ j, aeval d (bZeroThirdRelations .slope j) = 0) ∧
        ∀ i, aeval d (bZeroThirdSubst .slope (bZeroSecondSubst .x1 (X i))) = a i) := by
  obtain ⟨side, b, hb, hba⟩ := bZeroSecond_point_lift_field a h
  cases side
  · obtain ⟨side', d, hd, hdb⟩ := bZeroThird_point_lift_field b hb
    have key : ∀ i, aeval d (bZeroThirdSubst side' (bZeroSecondSubst .x1 (X i))) = a i := by
      intro i
      rw [aeval_algHom_apply_field, show (fun j => aeval d (bZeroThirdSubst side' (X j))) = b
        from funext hdb, hba]
    cases side'
    · exact Or.inr (Or.inl ⟨d, hd, key⟩)
    · exact Or.inr (Or.inr ⟨d, hd, key⟩)
  · exact Or.inl ⟨b, hb, hba⟩

/-- A field-valued point of a final chart over a prime of the x0-chart gives a prime of the
final chart lying over it. -/
theorem bZeroChart_prime_of_point {rels : Fin 2 → BZeroIncidenceAmbient}
    (hom : BZeroIncidenceChartRing .x0 →ₐ[ℂ] (BZeroIncidenceAmbient ⧸ Ideal.span (Set.range rels)))
    (φ : BZeroIncidenceAmbient →ₐ[ℂ] BZeroIncidenceAmbient)
    (hhom : ∀ p, hom (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (φ p))
    {K : Type} [Field K] [Algebra ℂ K] (π : BZeroIncidenceChartRing .x0 →ₐ[ℂ] K)
    (d : Fin 6 → K) (hd : ∀ j, aeval d (rels j) = 0)
    (hdπ : ∀ i, aeval d (φ (X i)) = π (Ideal.Quotient.mk _ (X i))) :
    ∃ q : PrimeSpectrum (BZeroIncidenceAmbient ⧸ Ideal.span (Set.range rels)),
      (PrimeSpectrum.comap hom.toRingHom q).asIdeal = RingHom.ker π.toRingHom := by
  let ρ := chartQuotLift rels d hd
  have hρ : ρ.comp hom = π := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hhom, chartQuotLift_mk,
      hdπ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  refine ⟨⟨RingHom.ker ρ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  change Ideal.comap hom.toRingHom (RingHom.ker ρ.toRingHom) = _
  rw [RingHom.comap_ker, ← hρ]
  rfl

/-- **Prime lift.** Every prime of the R54 x0-chart is the contraction of a prime of one of the
three final charts under the actual composite chart map. -/
theorem bZeroFinal_prime_lift (p : PrimeSpectrum (BZeroIncidenceChartRing .x0)) :
    (∃ q : PrimeSpectrum (BZeroSecondChartRing .slope),
        PrimeSpectrum.comap bZeroHomP.toRingHom q = p) ∨
    (∃ q : PrimeSpectrum (BZeroThirdChartRing .x2),
        PrimeSpectrum.comap bZeroHomQ.toRingHom q = p) ∨
    (∃ q : PrimeSpectrum (BZeroThirdChartRing .slope),
        PrimeSpectrum.comap bZeroHomR.toRingHom q = p) := by
  let Q := BZeroIncidenceChartRing .x0 ⧸ p.asIdeal
  let K := FractionRing Q
  letI : Algebra Q K := inferInstanceAs (Algebra Q (FractionRing Q))
  let π : BZeroIncidenceChartRing .x0 →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ Q K).comp
      (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  have hker : RingHom.ker π.toRingHom = p.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    let xq : Q := Ideal.Quotient.mk p.asIdeal x
    exact (IsFractionRing.to_map_eq_zero_iff (R := Q) (K := K) (x := xq)).trans
      Ideal.Quotient.eq_zero_iff_mem
  let a : Fin 6 → K := fun k => π (Ideal.Quotient.mk _ (X k))
  have ha : ∀ j, aeval a (bZeroIncidenceRelations .x0 j) = 0 := by
    intro j
    rw [← algHom_quot_mk_eq_aeval, show Ideal.Quotient.mk (bZeroIncidenceIdeal .x0)
      (bZeroIncidenceRelations .x0 j) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self j)), map_zero]
  have hp : ∀ q : PrimeSpectrum (BZeroIncidenceChartRing .x0),
      q.asIdeal = RingHom.ker π.toRingHom → q = p := by
    intro q hq; ext1; rw [hq, hker]
  rcases bZeroFinal_point_lift_field a ha with ⟨d, hd, hda⟩ | ⟨d, hd, hda⟩ | ⟨d, hd, hda⟩
  · obtain ⟨q, hq⟩ := bZeroChart_prime_of_point bZeroHomP (bZeroSecondSubst .slope)
      (fun _ => rfl) π d hd hda
    exact Or.inl ⟨q, hp _ hq⟩
  · obtain ⟨q, hq⟩ := bZeroChart_prime_of_point bZeroHomQ
      ((bZeroThirdSubst .x2).comp (bZeroSecondSubst .x1)) (fun _ => rfl) π d hd hda
    exact Or.inr (Or.inl ⟨q, hp _ hq⟩)
  · obtain ⟨q, hq⟩ := bZeroChart_prime_of_point bZeroHomR
      ((bZeroThirdSubst .slope).comp (bZeroSecondSubst .x1)) (fun _ => rfl) π d hd hda
    exact Or.inr (Or.inr ⟨q, hp _ hq⟩)

/-- **G3: surjectivity on ALL scheme points** of the morphism of the local modified family to the
R54 B-zero patch `BZeroIncidenceGluedFamily`. -/
theorem bZeroChart1ToIncidence_surjective_points (y : BZeroIncidenceGluedFamily) :
    ∃ x : BZeroChart1OrderedModifiedFamily, bZeroChart1ToIncidence x = y := by
  obtain ⟨side, z, rfl⟩ := bZeroIncidenceGlued_chart_cover y
  cases side
  · rcases bZeroFinal_prime_lift z with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨bZeroChart1ι .secondSlope q, ?_⟩
      exact (Scheme.Hom.comp_apply (bZeroChart1ι .secondSlope) bZeroChart1ToIncidence q).symm.trans <|
        (congrArg (fun m => m q) bZeroChart1ι_secondSlope_toIncidence).trans <|
        (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom))
          (bZeroIncidenceGlueData.ι .x0) q).trans <|
        congrArg (bZeroIncidenceGlueData.ι .x0) hq
    · refine ⟨bZeroChart1ι .thirdX2 q, ?_⟩
      exact (Scheme.Hom.comp_apply (bZeroChart1ι .thirdX2) bZeroChart1ToIncidence q).symm.trans <|
        (congrArg (fun m => m q) bZeroChart1ι_thirdX2_toIncidence).trans <|
        (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom))
          (bZeroIncidenceGlueData.ι .x0) q).trans <|
        congrArg (bZeroIncidenceGlueData.ι .x0) hq
    · refine ⟨bZeroChart1ι .thirdSlope q, ?_⟩
      exact (Scheme.Hom.comp_apply (bZeroChart1ι .thirdSlope) bZeroChart1ToIncidence q).symm.trans <|
        (congrArg (fun m => m q) bZeroChart1ι_thirdSlope_toIncidence).trans <|
        (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom bZeroHomR.toRingHom))
          (bZeroIncidenceGlueData.ι .x0) q).trans <|
        congrArg (bZeroIncidenceGlueData.ι .x0) hq
  · refine ⟨bZeroChart1ι .sparse z, ?_⟩
    exact (Scheme.Hom.comp_apply (bZeroChart1ι .sparse) bZeroChart1ToIncidence z).symm.trans
      (congrArg (fun m => m z) bZeroChart1ι_sparse_toIncidence)

/-- **G3** as the morphism property `Surjective`. -/
theorem bZeroChart1ToIncidence_surjective : Surjective bZeroChart1ToIncidence :=
  ⟨fun y => bZeroChart1ToIncidence_surjective_points y⟩

/-! ## G4: the full original parameter on every chart, smoothness over `Spec ℂ` -/

theorem bZeroX0_parameter_compose {A : Type} [CommRing A] [Algebra ℂ A]
    (hom : BZeroIncidenceChartRing .x0 →ₐ[ℂ] A) (b : A)
    (hb : hom (bZeroIncidenceChartParameter .x0) = b) :
    Spec.map (CommRingCat.ofHom hom.toRingHom) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b)) := by
  erw [bZeroIncidenceGluedParameter_chart .x0, spec_map_comp_ofHom]
  congr 2
  apply Polynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, principalParameterHom, principalParameterHom,
      Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  · rw [RingHom.comp_apply, principalParameterHom, principalParameterHom,
      Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hb]

/-- The full ORIGINAL parameter `t` on the unchanged sparse chart is coordinate 4. -/
theorem bZeroChart1ι_parameter_sparse :
    bZeroChart1ι .sparse ≫ bZeroChart1Parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (chartX 4 : BZeroIncidenceChartRing .sparse))) := by
  rw [bZeroChart1Parameter, ← Category.assoc, bZeroChart1ι_sparse_toIncidence]
  exact bZeroIncidenceGluedParameter_chart .sparse

/-- The full ORIGINAL parameter `t` on the second slope chart `P` is coordinate 4. -/
theorem bZeroChart1ι_parameter_secondSlope :
    bZeroChart1ι .secondSlope ≫ bZeroChart1Parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (chartX 4 : BZeroSecondChartRing .slope))) := by
  rw [bZeroChart1Parameter, ← Category.assoc, bZeroChart1ι_secondSlope_toIncidence]
  refine (Category.assoc _ _ _).trans ?_
  exact bZeroX0_parameter_compose bZeroHomP _ (by
    rw [bZeroIncidenceChartParameter, bZeroHomP_mk,
      show bZeroSecondSubst .slope (X 4) = X 4 from congrFun bZeroSubstP_X 4])

/-- The full ORIGINAL parameter `t` on the third x2-chart `Q` is coordinate 4. -/
theorem bZeroChart1ι_parameter_thirdX2 :
    bZeroChart1ι .thirdX2 ≫ bZeroChart1Parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (chartX 4 : BZeroThirdChartRing .x2))) := by
  rw [bZeroChart1Parameter, ← Category.assoc, bZeroChart1ι_thirdX2_toIncidence]
  refine (Category.assoc _ _ _).trans ?_
  exact bZeroX0_parameter_compose bZeroHomQ _ (by
    rw [bZeroIncidenceChartParameter, bZeroHomQ_mk,
      show bZeroThirdSubst .x2 (bZeroSecondSubst .x1 (X 4)) = X 4 from congrFun bZeroSubstQ_X 4])

/-- The full ORIGINAL parameter `t` on the third slope chart `R` is coordinate 4. -/
theorem bZeroChart1ι_parameter_thirdSlope :
    bZeroChart1ι .thirdSlope ≫ bZeroChart1Parameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (chartX 4 : BZeroThirdChartRing .slope))) := by
  rw [bZeroChart1Parameter, ← Category.assoc, bZeroChart1ι_thirdSlope_toIncidence]
  refine (Category.assoc _ _ _).trans ?_
  exact bZeroX0_parameter_compose bZeroHomR _ (by
    rw [bZeroIncidenceChartParameter, bZeroHomR_mk,
      show bZeroThirdSubst .slope (bZeroSecondSubst .x1 (X 4)) = X 4 from
        congrFun bZeroSubstR_X 4])

/-- The structure morphism to `Spec ℂ` (through the original parameter). -/
def bZeroChart1StructureMap :
    BZeroChart1OrderedModifiedFamily ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroChart1Parameter ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem smooth_of_principalParameter {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.Smooth ℂ A] (b : A) :
    Smooth (Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))) := by
  rw [spec_map_comp_ofHom]
  have : (principalParameterHom (R := ℂ) b).comp Polynomial.C = algebraMap ℂ A := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, principalParameterHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
  rw [this]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

theorem bZeroChart1ι_smooth (c : BZeroChart1Chart) :
    Smooth (bZeroChart1ι c ≫ bZeroChart1StructureMap) := by
  rw [bZeroChart1StructureMap, ← Category.assoc]
  cases c
  · rw [bZeroChart1ι_parameter_sparse]
    haveI := bZeroSparseChart_smooth
    exact smooth_of_principalParameter _
  · rw [bZeroChart1ι_parameter_secondSlope]
    haveI := bZeroSecondSlopeChart_smooth
    exact smooth_of_principalParameter _
  · rw [bZeroChart1ι_parameter_thirdX2]
    haveI := bZeroThirdX2Chart_smooth
    exact smooth_of_principalParameter _
  · rw [bZeroChart1ι_parameter_thirdSlope]
    haveI := bZeroThirdSlopeChart_smooth
    exact smooth_of_principalParameter _

set_option backward.isDefEq.respectTransparency false in
/-- **G4: the total constructed local family is smooth over `Spec ℂ`** (before any base
change), from the four verified algebraic smoothness results of its whole charts. -/
theorem bZeroChart1OrderedModifiedFamily_smooth : Smooth bZeroChart1StructureMap := by
  refine span_of_pieces _ _ @Smooth _ (bZeroChart1ι_smooth .sparse) ?_
  refine span_of_pieces _ _ @Smooth _ ?_ ?_
  · have := bZeroChart1ι_smooth .secondSlope
    simp only [bZeroChart1ι, Category.assoc] at this
    exact this
  · refine span_of_pieces _ _ @Smooth _ ?_ ?_
    · have := bZeroChart1ι_smooth .thirdX2
      simp only [bZeroChart1ι, Category.assoc] at this
      exact this
    · have := bZeroChart1ι_smooth .thirdSlope
      simp only [bZeroChart1ι, Category.assoc] at this
      exact this

/-! ## The literal fibre over the ORIGINAL `t = 0` -/

/-- The literal fibre of the full original parameter over `t = 0`. -/
abbrev BZeroChart1ZeroFiber : Scheme :=
  pullback bZeroChart1Parameter (polynomialZeroLocusι ℂ)

theorem principalChartZeroFiberι_cover {A : Type} [CommRing A] [Algebra ℂ A] (b : A)
    {Y : Scheme} (g : Y ⟶ Spec (CommRingCat.of (Polynomial ℂ)))
    (v : Spec (CommRingCat.of A) ⟶ Y)
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) b)))
    (z : ↥(pullback g (polynomialZeroLocusι ℂ))) (x : Spec (CommRingCat.of A))
    (hx : v x = pullback.fst g (polynomialZeroLocusι ℂ) z) :
    ∃ w, principalChartZeroFiberι b g v hv w = z := by
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  refine ⟨(principalChartZeroFiberIso b g v hv).hom w, ?_⟩
  rw [← hw, principalChartZeroFiberι, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]

/-- Chart open immersions of `Spec (A ⧸ (t))` into the literal fibre. -/
def bZeroChart1ZeroFiberι_sparse :
    Spec (CommRingCat.of (BZeroIncidenceChartRing .sparse ⧸ Ideal.span {chartX 4})) ⟶
      BZeroChart1ZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroChart1ι .sparse) bZeroChart1ι_parameter_sparse

def bZeroChart1ZeroFiberι_secondSlope :
    Spec (CommRingCat.of (BZeroSecondChartRing .slope ⧸ Ideal.span {chartX 4})) ⟶
      BZeroChart1ZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroChart1ι .secondSlope) bZeroChart1ι_parameter_secondSlope

def bZeroChart1ZeroFiberι_thirdX2 :
    Spec (CommRingCat.of (BZeroThirdChartRing .x2 ⧸ Ideal.span {chartX 4})) ⟶
      BZeroChart1ZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroChart1ι .thirdX2) bZeroChart1ι_parameter_thirdX2

def bZeroChart1ZeroFiberι_thirdSlope :
    Spec (CommRingCat.of (BZeroThirdChartRing .slope ⧸ Ideal.span {chartX 4})) ⟶
      BZeroChart1ZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroChart1ι .thirdSlope) bZeroChart1ι_parameter_thirdSlope

theorem bZeroChart1ZeroFiberι_isOpenImmersion :
    IsOpenImmersion bZeroChart1ZeroFiberι_sparse ∧
    IsOpenImmersion bZeroChart1ZeroFiberι_secondSlope ∧
    IsOpenImmersion bZeroChart1ZeroFiberι_thirdX2 ∧
    IsOpenImmersion bZeroChart1ZeroFiberι_thirdSlope := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · first
    | unfold bZeroChart1ZeroFiberι_sparse | unfold bZeroChart1ZeroFiberι_secondSlope
    | unfold bZeroChart1ZeroFiberι_thirdX2 | unfold bZeroChart1ZeroFiberι_thirdSlope
    infer_instance

/-- **Every point of the literal `t = 0` fibre** lies in one of the four chart fibres. -/
theorem bZeroChart1ZeroFiber_cover (z : BZeroChart1ZeroFiber) :
    (∃ w, bZeroChart1ZeroFiberι_sparse w = z) ∨ (∃ w, bZeroChart1ZeroFiberι_secondSlope w = z) ∨
    (∃ w, bZeroChart1ZeroFiberι_thirdX2 w = z) ∨ (∃ w, bZeroChart1ZeroFiberι_thirdSlope w = z) := by
  obtain ⟨c, x, hx⟩ := bZeroChart1_chart_cover
    (pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ) z)
  cases c
  · exact Or.inl (principalChartZeroFiberι_cover _ _ _ _ z x hx)
  · exact Or.inr (Or.inl (principalChartZeroFiberι_cover _ _ _ _ z x hx))
  · exact Or.inr (Or.inr (Or.inl (principalChartZeroFiberι_cover _ _ _ _ z x hx)))
  · exact Or.inr (Or.inr (Or.inr (principalChartZeroFiberι_cover _ _ _ _ z x hx)))

/-! ## G1/G2: all six pairwise chart intersections as pullback squares -/

theorem isPullback_comp_mono_right {C : Type*} [Category C] {P X Y Z W : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    (m : Z ⟶ W) [Mono m] : IsPullback fst snd (f ≫ m) (g ≫ m) := by
  refine IsPullback.of_isLimit' ⟨by rw [reassoc_of% h.w]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst s.snd ((cancel_mono m).mp (by simpa using s.condition)))
    (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _) ?_
  intro s l h1 h2
  exact h.hom_ext (by rw [h1, h.lift_fst]) (by rw [h2, h.lift_snd])

theorem isPullback_mono_middle {C : Type*} [Category C] {P X Y Y' Z : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y' ⟶ Z} (m : Y ⟶ Y') [Mono m]
    (h : IsPullback fst (snd ≫ m) f g) : IsPullback fst snd f (m ≫ g) := by
  refine IsPullback.of_isLimit' ⟨by rw [h.w, Category.assoc]⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst (s.snd ≫ m) (by rw [s.condition, Category.assoc]))
    (fun s => h.lift_fst _ _ _) ?_ ?_
  · intro s
    apply (cancel_mono m).mp
    simp only [Category.assoc]
    exact h.lift_snd _ _ _
  · intro s l h1 h2
    exact h.hom_ext (by rw [h1, h.lift_fst]) (by rw [h.lift_snd, ← h2, Category.assoc])

/-- `Q ∩ R = Q[1/h₃] ≃ R[1/w]`. -/
theorem bZeroChart1_pullback_QR :
    IsPullback bZeroQRInclQ bZeroQRInclR (bZeroChart1ι .thirdX2) (bZeroChart1ι .thirdSlope) :=
  isPullback_comp_mono_right (span_isPullback bZeroQRInclQ bZeroQRInclR)
    (spanι₂ bZeroPRInclP bZeroPRInclX1 ≫ spanι₂ _ _)

theorem bZeroChart1_pullback_PR_X2 :
    IsPullback bZeroPRInclP bZeroPRInclR (spanι₁ bZeroPRInclP bZeroPRInclX1)
      (spanι₂ bZeroQRInclQ bZeroQRInclR ≫ spanι₂ bZeroPRInclP bZeroPRInclX1) :=
  isPullback_mono_middle _ (span_isPullback bZeroPRInclP bZeroPRInclX1)

/-- `P ∩ R = P[1/v] ≃ R[1/h₂]`. -/
theorem bZeroChart1_pullback_PR :
    IsPullback bZeroPRInclP bZeroPRInclR (bZeroChart1ι .secondSlope) (bZeroChart1ι .thirdSlope) := by
  have h := isPullback_comp_mono_right bZeroChart1_pullback_PR_X2
    (spanι₂ (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2)
  rw [Category.assoc] at h
  exact h

/-- `S ∩ P = S[1/k] ≃ P[1/h]` (the unchanged R54 sparse overlap). -/
theorem bZeroChart1_pullback_SP :
    IsPullback (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclP (bZeroChart1ι .sparse)
      (bZeroChart1ι .secondSlope) :=
  isPullback_mono_middle _ (span_isPullback (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2)

/-- `P ∩ Q = (P ∩ R) ×_R (Q ∩ R)`, an explicit intersection of two basic opens of `R`. -/
theorem bZeroChart1_pullback_PQ :
    IsPullback (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP)
      (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ)
      (bZeroChart1ι .secondSlope) (bZeroChart1ι .thirdX2) := by
  have s' := (IsPullback.of_hasPullback bZeroPRInclR bZeroQRInclR).flip.paste_horiz
    (span_isPullback bZeroQRInclQ bZeroQRInclR)
  have h := s'.flip.paste_horiz (span_isPullback bZeroPRInclP bZeroPRInclX1)
  have h' := isPullback_comp_mono_right h
    (spanι₂ (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2)
  rw [Category.assoc] at h'
  exact h'

/-- The pullback of `S ∩ P` and `P ∩ R` inside `P`. -/
abbrev BZeroChart1SPROverlap : Scheme := pullback bZeroSPInclP bZeroPRInclP

theorem bZeroChart1_pullback_SR_X2 :
    IsPullback (pullback.fst bZeroSPInclP bZeroPRInclP)
      (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroSPInclX2
      (spanι₂ bZeroQRInclQ bZeroQRInclR ≫ spanι₂ bZeroPRInclP bZeroPRInclX1) :=
  (IsPullback.of_hasPullback bZeroSPInclP bZeroPRInclP).paste_vert bZeroChart1_pullback_PR_X2

/-- `S ∩ R = (S ∩ P) ×_P (P ∩ R)`, an explicit intersection of two basic opens of `P`. -/
theorem bZeroChart1_pullback_SR :
    IsPullback (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
      (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR)
      (bZeroChart1ι .sparse) (bZeroChart1ι .thirdSlope) := by
  have h := bZeroChart1_pullback_SR_X2.paste_horiz
    (span_isPullback (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2)
  rw [Category.assoc] at h
  exact h

/-- `S ∩ Q = (S ∩ P ∩ R) ×_R (Q ∩ R)`. -/
theorem bZeroChart1_pullback_SQ :
    IsPullback
      (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
        pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
      (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
        bZeroQRInclQ)
      (bZeroChart1ι .sparse) (bZeroChart1ι .thirdX2) := by
  have f1 := (IsPullback.of_hasPullback
    (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR).flip.paste_horiz
      (span_isPullback bZeroQRInclQ bZeroQRInclR)
  rw [Category.assoc] at f1
  have g := (IsPullback.of_hasPullback bZeroSPInclP bZeroPRInclP).paste_vert
    (span_isPullback bZeroPRInclP bZeroPRInclX1)
  have h := f1.flip.paste_horiz g
  have h' := h.paste_horiz
    (span_isPullback (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2)
  simp only [Category.assoc] at h'
  exact h'

/-! ## Chart maps to `OriginalPencilGlobalFamily` -/

theorem bZeroChart1ι_toGlobal :
    bZeroChart1ι .sparse ≫ bZeroChart1ToGlobal = bZeroIncidenceChartToGlobal .sparse ∧
    bZeroChart1ι .secondSlope ≫ bZeroChart1ToGlobal = bZeroSecondChartToGlobal .slope ∧
    bZeroChart1ι .thirdX2 ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .x2 ∧
    bZeroChart1ι .thirdSlope ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .slope := by
  obtain ⟨hP, hQ, hR⟩ := bZeroChart1ι_toIncidence_eq_patch
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bZeroChart1ToGlobal, ← Category.assoc, bZeroChart1ι_sparse_toIncidence]
    exact bZeroIncidenceGluedToGlobal_chart .sparse
  · rw [bZeroChart1ToGlobal, ← Category.assoc, hP]; rfl
  · rw [bZeroChart1ToGlobal, ← Category.assoc, hQ]; rfl
  · rw [bZeroChart1ToGlobal, ← Category.assoc, hR]; rfl

/-! ## G5: the consumer -/

/-- **BZERO-CHART1-EFFECTIVE-MODIFICATION, complete gate.**

On the ONE glued local scheme `BZeroChart1OrderedModifiedFamily` (fixed local route over
original chart 1: R54 `(x0,B)` patch, then centre `(x1,h)` over its x0-chart, then `(x2,h₂)` over
the second x1-chart), with no hypotheses:

* G1: the actual reciprocal-slope overlap ring isomorphisms `Q[1/h₃] ≃ R[1/w]`,
  `P[1/v] ≃ R[1/h₂]`, `S[1/k] ≃ P[1/h]` (the last on the unchanged R54 overlap ring) are the lifts
  of the explicit incidence substitutions in both directions (inverse law), they preserve the full
  ORIGINAL parameter `t` (coordinate 4), and they are compatible with the actual chart maps from
  the R54 x0-chart (hence with all original coordinates) and with the unchanged R54 transition;
* G2: the four whole unlocalized charts `S, P, Q, R` are open embeddings covering every point;
  all six pairwise intersections are identified as pullback squares; the chart maps to
  `BZeroIncidenceGluedFamily`, `OriginalPencilGlobalFamily` and `Spec ℂ[t]` agree with
  `bZeroFinalChartHom` / `bZeroSecondChartToPatch` / `bZeroThirdChartToPatch` and the unchanged
  sparse chart;
* G3: the morphism to `BZeroIncidenceGluedFamily` is surjective on ALL scheme points;
* G4: the family is smooth over `Spec ℂ` (before base change), the full original parameter is
  coordinate 4 on every chart, and the literal `t = 0` fibre is covered by four open chart fibres.

Scope: local over original chart 1 only; not the global family, not all eleven charts, no blow-up
universal property, no `t = s²`, normalization or refinement. -/
theorem bZeroChart1OrderedModifiedFamily_completeGate :
    -- G1: ring isomorphisms of the reciprocal-slope overlaps and their inverses
    ((∀ x, bZeroQREquiv (algebraMap _ _ x) = bZeroQtoRw x) ∧
      (∀ x, bZeroQREquiv.symm (algebraMap _ _ x) = bZeroRtoQh x) ∧
      (∀ x, bZeroPREquiv (algebraMap _ _ x) = bZeroPtoRh x) ∧
      (∀ x, bZeroPREquiv.symm (algebraMap _ _ x) = bZeroRtoPv x) ∧
      (∀ x, bZeroSPEquiv (algebraMap _ _ x) = bZeroStoPh x) ∧
      (∀ x, bZeroSPEquiv.symm (algebraMap _ _ x) = bZeroPtoSk x)) ∧
    -- G1: the full original parameter `t` is preserved by every transition
    (bZeroQtoRw (chartX 4) = locX bZeroRw 4 ∧ bZeroRtoQh (chartX 4) = locX bZeroQh3 4 ∧
      bZeroPtoRh (chartX 4) = locX bZeroRh2 4 ∧ bZeroRtoPv (chartX 4) = locX bZeroPv 4 ∧
      bZeroStoPh (chartX 4) = locX bZeroPh 4 ∧ bZeroPtoSk (chartX 4) = locX bZeroSk 4) ∧
    -- G1: compatibility with the actual chart maps and the unchanged R54 transition
    ((algebraMap (BZeroThirdChartRing .x2) BZeroQOverlapR).comp bZeroHomQ.toRingHom =
        bZeroRtoQh.toRingHom.comp bZeroHomR.toRingHom ∧
      (algebraMap (BZeroSecondChartRing .slope) BZeroPOverlapR).comp bZeroHomP.toRingHom =
        bZeroRtoPv.toRingHom.comp bZeroHomR.toRingHom ∧
      bZeroPtoSk.toRingHom.comp bZeroHomP.toRingHom =
        (bZeroIncidenceOverlapTransition .sparse).comp
          (algebraMap (BZeroIncidenceChartRing .x0) (BZeroIncidenceOverlapRing .x0))) ∧
    -- G2: open embeddings of exactly the four whole charts, all-point cover
    (∀ c, IsOpenImmersion (bZeroChart1ι c)) ∧
    (∀ x : BZeroChart1OrderedModifiedFamily, ∃ c y, bZeroChart1ι c y = x) ∧
    -- G2: all six pairwise intersections as pullback squares
    (IsPullback bZeroQRInclQ bZeroQRInclR (bZeroChart1ι .thirdX2) (bZeroChart1ι .thirdSlope) ∧
      IsPullback bZeroPRInclP bZeroPRInclR (bZeroChart1ι .secondSlope)
        (bZeroChart1ι .thirdSlope) ∧
      IsPullback (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclP (bZeroChart1ι .sparse)
        (bZeroChart1ι .secondSlope) ∧
      IsPullback (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP)
        (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ)
        (bZeroChart1ι .secondSlope) (bZeroChart1ι .thirdX2) ∧
      IsPullback (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
        (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR)
        (bZeroChart1ι .sparse) (bZeroChart1ι .thirdSlope) ∧
      IsPullback
        (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
          pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
        (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
          bZeroQRInclQ)
        (bZeroChart1ι .sparse) (bZeroChart1ι .thirdX2)) ∧
    -- G2: chart maps to the R54 patch, the original global family and `Spec ℂ[t]`
    (bZeroChart1ι .sparse ≫ bZeroChart1ToIncidence = bZeroIncidenceGlueData.ι .sparse ∧
      bZeroChart1ι .secondSlope ≫ bZeroChart1ToIncidence =
        Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom) ≫ bZeroIncidenceGlueData.ι .x0 ∧
      bZeroChart1ι .thirdX2 ≫ bZeroChart1ToIncidence =
        Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom) ≫ bZeroIncidenceGlueData.ι .x0 ∧
      bZeroChart1ι .thirdSlope ≫ bZeroChart1ToIncidence =
        Spec.map (CommRingCat.ofHom bZeroHomR.toRingHom) ≫ bZeroIncidenceGlueData.ι .x0) ∧
    (bZeroHomP = bZeroFinalChartHom .secondSlope ∧ bZeroHomQ = bZeroFinalChartHom .thirdX2 ∧
      bZeroHomR = bZeroFinalChartHom .thirdSlope) ∧
    (bZeroChart1ι .secondSlope ≫ bZeroChart1ToIncidence = bZeroSecondChartToPatch .slope ∧
      bZeroChart1ι .thirdX2 ≫ bZeroChart1ToIncidence = bZeroThirdChartToPatch .x2 ∧
      bZeroChart1ι .thirdSlope ≫ bZeroChart1ToIncidence = bZeroThirdChartToPatch .slope) ∧
    (bZeroChart1ι .sparse ≫ bZeroChart1ToGlobal = bZeroIncidenceChartToGlobal .sparse ∧
      bZeroChart1ι .secondSlope ≫ bZeroChart1ToGlobal = bZeroSecondChartToGlobal .slope ∧
      bZeroChart1ι .thirdX2 ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .x2 ∧
      bZeroChart1ι .thirdSlope ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .slope) ∧
    bZeroChart1Parameter = bZeroChart1ToGlobal ≫ originalPencilGlobalFamilyParameter ∧
    -- G3: surjective on ALL scheme points
    Surjective bZeroChart1ToIncidence ∧
    (∀ y : BZeroIncidenceGluedFamily, ∃ x, bZeroChart1ToIncidence x = y) ∧
    -- G4: smooth over `Spec ℂ`, full original parameter on every chart, literal `t = 0` fibre
    Smooth bZeroChart1StructureMap ∧
    (bZeroChart1ι .sparse ≫ bZeroChart1Parameter =
        Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
          (chartX 4 : BZeroIncidenceChartRing .sparse))) ∧
      bZeroChart1ι .secondSlope ≫ bZeroChart1Parameter =
        Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
          (chartX 4 : BZeroSecondChartRing .slope))) ∧
      bZeroChart1ι .thirdX2 ≫ bZeroChart1Parameter =
        Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
          (chartX 4 : BZeroThirdChartRing .x2))) ∧
      bZeroChart1ι .thirdSlope ≫ bZeroChart1Parameter =
        Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
          (chartX 4 : BZeroThirdChartRing .slope)))) ∧
    (IsOpenImmersion bZeroChart1ZeroFiberι_sparse ∧
      IsOpenImmersion bZeroChart1ZeroFiberι_secondSlope ∧
      IsOpenImmersion bZeroChart1ZeroFiberι_thirdX2 ∧
      IsOpenImmersion bZeroChart1ZeroFiberι_thirdSlope) ∧
    (∀ z : BZeroChart1ZeroFiber,
      (∃ w, bZeroChart1ZeroFiberι_sparse w = z) ∨ (∃ w, bZeroChart1ZeroFiberι_secondSlope w = z) ∨
      (∃ w, bZeroChart1ZeroFiberι_thirdX2 w = z) ∨ (∃ w, bZeroChart1ZeroFiberι_thirdSlope w = z)) :=
  ⟨⟨bZeroQREquiv_algebraMap, bZeroQREquiv_symm_algebraMap, bZeroPREquiv_algebraMap,
      bZeroPREquiv_symm_algebraMap, bZeroSPEquiv_algebraMap, bZeroSPEquiv_symm_algebraMap⟩,
    ⟨bZeroQtoRw_X 4, bZeroRtoQh_X 4, bZeroPtoRh_X 4, bZeroRtoPv_X 4, bZeroStoPh_X 4,
      bZeroPtoSk_X 4⟩,
    ⟨bZeroQR_compat, bZeroPR_compat, bZeroSP_compat⟩,
    bZeroChart1ι_isOpenImmersion, bZeroChart1_chart_cover,
    ⟨bZeroChart1_pullback_QR, bZeroChart1_pullback_PR, bZeroChart1_pullback_SP,
      bZeroChart1_pullback_PQ, bZeroChart1_pullback_SR, bZeroChart1_pullback_SQ⟩,
    ⟨bZeroChart1ι_sparse_toIncidence, bZeroChart1ι_secondSlope_toIncidence,
      bZeroChart1ι_thirdX2_toIncidence, bZeroChart1ι_thirdSlope_toIncidence⟩,
    bZeroHom_eq_finalChartHom, bZeroChart1ι_toIncidence_eq_patch, bZeroChart1ι_toGlobal,
    bZeroChart1Parameter_eq_global,
    bZeroChart1ToIncidence_surjective, bZeroChart1ToIncidence_surjective_points,
    bZeroChart1OrderedModifiedFamily_smooth,
    ⟨bZeroChart1ι_parameter_sparse, bZeroChart1ι_parameter_secondSlope,
      bZeroChart1ι_parameter_thirdX2, bZeroChart1ι_parameter_thirdSlope⟩,
    bZeroChart1ZeroFiberι_isOpenImmersion, bZeroChart1ZeroFiber_cover⟩

end
end E11Paper1.Chart4

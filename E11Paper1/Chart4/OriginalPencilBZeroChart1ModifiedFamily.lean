module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Overlaps
public import E11Paper1.SchemeSpanGluing

@[expose] public section

/-!
# `BZeroChart1OrderedModifiedFamily`: the glued local ordered modification over chart 1

Fixed LOCAL route over original chart 1 (`Fin 11` index 1): the R54 `(x0, B)` incidence patch,
then centre `(x1, h)` over its x0-chart, then `(x2, h₂)` over the second x1-chart.  This is a
fixed local construction; it is NOT claimed to be identified with the manuscript's global
ordered modification, it does NOT cover the whole original global family or all eleven
charts, and no blow-up universal property is claimed for the raw quotient charts.

The scheme is built by three iterated two-piece gluings along the actual reciprocal-slope
opens (each a genuine `Scheme.GlueData`, `SchemeSpanGluing`):

1. `Q ∪ R` along `Q[1/h₃] ≃ R[1/w]`;
2. `P ∪ (Q ∪ R)` along `P[1/v] ≃ R[1/h₂] ⊆ R`;
3. `S ∪ (P ∪ Q ∪ R)` along the unchanged R54 sparse overlap `S[1/k] ≃ P[1/h] ⊆ P`.

Its open embeddings are exactly the four whole unlocalized charts `S, P, Q, R`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The actual composite chart maps from the R54 x0-chart -/

/-- `P`: the second slope chart map (`= bZeroFinalChartHom .secondSlope`). -/
abbrev bZeroHomP : BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroSecondChartRing .slope :=
  bZeroSecondChartHom .slope
/-- `Q`: the composite third x2-chart map (`= bZeroFinalChartHom .thirdX2`). -/
abbrev bZeroHomQ : BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroThirdChartRing .x2 :=
  (bZeroThirdChartHom .x2).comp (bZeroSecondChartHom .x1)
/-- `R`: the composite third slope chart map (`= bZeroFinalChartHom .thirdSlope`). -/
abbrev bZeroHomR : BZeroIncidenceChartRing .x0 →ₐ[ℂ] BZeroThirdChartRing .slope :=
  (bZeroThirdChartHom .slope).comp (bZeroSecondChartHom .x1)

theorem bZeroHomP_mk (p : BZeroIncidenceAmbient) :
    bZeroHomP (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (bZeroSecondSubst .slope p) := rfl
theorem bZeroHomQ_mk (p : BZeroIncidenceAmbient) :
    bZeroHomQ (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (bZeroThirdSubst .x2 (bZeroSecondSubst .x1 p)) := rfl
theorem bZeroHomR_mk (p : BZeroIncidenceAmbient) :
    bZeroHomR (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (bZeroThirdSubst .slope (bZeroSecondSubst .x1 p)) := rfl

/-- These are literally the R54 composite final-chart maps `bZeroFinalChartHom`. -/
theorem bZeroHom_eq_finalChartHom :
    bZeroHomP = bZeroFinalChartHom .secondSlope ∧ bZeroHomQ = bZeroFinalChartHom .thirdX2 ∧
      bZeroHomR = bZeroFinalChartHom .thirdSlope :=
  ⟨rfl, rfl, rfl⟩

/-! ## Compatibility of the overlap transitions with the actual chart maps -/

theorem bZeroRtoQh_mk (p : BZeroIncidenceAmbient) :
    bZeroRtoQh (Ideal.Quotient.mk _ p) = aeval bZeroRtoQhVals p := rfl

theorem bZeroRtoPv_mk (p : BZeroIncidenceAmbient) :
    bZeroRtoPv (Ideal.Quotient.mk _ p) = aeval bZeroRtoPvVals p := rfl

theorem bZeroPtoSk_mk (p : BZeroIncidenceAmbient) :
    bZeroPtoSk (Ideal.Quotient.mk _ p) = aeval bZeroPtoSkVals p := rfl

theorem bZeroSubstP_X : (fun k => bZeroSecondSubst .slope (X k)) =
    ![X 0, X 5 * X 1, X 2, X 3, X 4, X 5] := by
  funext k; fin_cases k <;> simp [bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]

theorem bZeroSubstQ_X : (fun k => bZeroThirdSubst .x2 (bZeroSecondSubst .x1 (X k))) =
    ![X 0, X 1, X 2, X 3, X 4, X 1 * (X 2 * X 5)] := by
  funext k; fin_cases k <;>
    simp [bZeroThirdSubst, bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]

theorem bZeroSubstR_X : (fun k => bZeroThirdSubst .slope (bZeroSecondSubst .x1 (X k))) =
    ![X 0, X 1, X 5 * X 2, X 3, X 4, X 1 * X 5] := by
  funext k; fin_cases k <;>
    simp [bZeroThirdSubst, bZeroSecondSubst, BZeroSaturationTask.substVar, Function.update]

/-- On `Q ∩ R`, the chart maps of `Q` and `R` from the R54 x0-chart agree. -/
theorem bZeroQR_compat :
    (algebraMap (BZeroThirdChartRing .x2) BZeroQOverlapR).comp bZeroHomQ.toRingHom =
      bZeroRtoQh.toRingHom.comp bZeroHomR.toRingHom := by
  have hi : locX bZeroQh3 5 * locInv bZeroQh3 = 1 := IsLocalization.Away.mul_invSelf _
  apply chartQuot_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (BZeroThirdChartRing .x2) BZeroQOverlapR r).symm
  · intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      bZeroHomQ_mk, bZeroHomR_mk, bZeroRtoQh_mk,
      show bZeroThirdSubst .x2 (bZeroSecondSubst .x1 (X k)) = _ from congrFun bZeroSubstQ_X k,
      show bZeroThirdSubst .slope (bZeroSecondSubst .x1 (X k)) = _ from congrFun bZeroSubstR_X k]
    fin_cases k <;> simp only [bZeroRtoQhVals, aeval_X, map_mul, Fin.isValue, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    linear_combination -(locX bZeroQh3 2) * hi

/-- On `P ∩ R`, the chart maps of `P` and `R` from the R54 x0-chart agree. -/
theorem bZeroPR_compat :
    (algebraMap (BZeroSecondChartRing .slope) BZeroPOverlapR).comp bZeroHomP.toRingHom =
      bZeroRtoPv.toRingHom.comp bZeroHomR.toRingHom := by
  have hi : locX bZeroPv 1 * locInv bZeroPv = 1 := IsLocalization.Away.mul_invSelf _
  apply chartQuot_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (BZeroSecondChartRing .slope) BZeroPOverlapR r).symm
  · intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe, RingHom.coe_coe,
      bZeroHomP_mk, bZeroHomR_mk, bZeroRtoPv_mk,
      show bZeroSecondSubst .slope (X k) = _ from congrFun bZeroSubstP_X k,
      show bZeroThirdSubst .slope (bZeroSecondSubst .x1 (X k)) = _ from congrFun bZeroSubstR_X k]
    fin_cases k <;> simp only [bZeroRtoPvVals, aeval_X, map_mul, Fin.isValue, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -(locX bZeroPv 2) * hi
    · linear_combination -(locX bZeroPv 5) * hi

/-- On `S ∩ P`, the chart map of `P` agrees with the unchanged R54 incidence transition. -/
theorem bZeroSP_compat :
    bZeroPtoSk.toRingHom.comp bZeroHomP.toRingHom =
      (bZeroIncidenceOverlapTransition .sparse).comp
        (algebraMap (BZeroIncidenceChartRing .x0) (BZeroIncidenceOverlapRing .x0)) := by
  have hi : locX bZeroSk 5 * locInv bZeroSk = 1 :=
    IsLocalization.Away.mul_invSelf (S := BZeroIncidenceOverlapRing .sparse) bZeroSk
  rw [bZeroIncidenceOverlapTransition, IsLocalization.Away.lift_comp]
  apply chartQuot_ringHom_ext
  · intro r
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, RingHom.coe_coe, AlgHom.commutes, AlgHom.commutes,
      show (algebraMap ℂ (BZeroIncidenceChartRing .x0) r) =
        Ideal.Quotient.mk _ (MvPolynomial.C r) from rfl, bZeroIncidenceOppositeChartHom,
      Ideal.Quotient.lift_mk, bZeroIncidenceAmbientTransition, MvPolynomial.eval₂Hom_C]
  · intro k
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, RingHom.coe_coe, bZeroHomP_mk, bZeroPtoSk_mk,
      show bZeroSecondSubst .slope (X k) = _ from congrFun bZeroSubstP_X k,
      bZeroIncidenceOppositeChartHom, Ideal.Quotient.lift_mk, bZeroIncidenceAmbientTransition_X]
    fin_cases k <;> simp only [bZeroPtoSkVals, aeval_X, map_mul, Fin.isValue, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rfl
    · rw [show bZeroIncidenceOverlapCoordinates .sparse 1 = locX bZeroSk 1 from rfl]
      linear_combination (locX bZeroSk 1) * hi
    all_goals rfl

/-! ## The unchanged R54 incidence glue condition in explicit form -/

theorem bZeroIncidence_glue_sparse_x0 :
    bZeroIncidenceOverlapInclusion .sparse ≫ bZeroIncidenceGlueData.ι .sparse =
      bZeroIncidenceOverlapSchemeTransition .sparse ≫ bZeroIncidenceOverlapInclusion .x0 ≫
        bZeroIncidenceGlueData.ι .x0 := by
  have h := bZeroIncidenceGlueData.glue_condition .sparse .x0
  simp [bZeroIncidenceGlueData, CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
    bZeroIncidenceCategoryGlueData', bZeroIncidenceGluingTransition] at h
  exact ((cancel_epi _).mp h).symm

/-! ## Spec-level helpers -/

theorem isIso_spec_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  infer_instance

theorem spec_map_comp_ofHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]; rfl

/-! ## The four whole unlocalized chart schemes -/

/-- The four charts of the local ordered modification over original chart 1. -/
inductive BZeroChart1Chart
  | sparse
  | secondSlope
  | thirdX2
  | thirdSlope
  deriving DecidableEq

/-- The whole unlocalized chart schemes. -/
abbrev BZeroChart1ChartScheme : BZeroChart1Chart → Scheme
  | .sparse => BZeroIncidenceChartScheme .sparse
  | .secondSlope => BZeroSecondChartScheme .slope
  | .thirdX2 => BZeroThirdChartScheme .x2
  | .thirdSlope => BZeroThirdChartScheme .slope

/-! ## Gluing step 1: `Q ∪ R` along `Q[1/h₃] ≃ R[1/w]` -/

/-- The overlap `Q ∩ R` as a scheme. -/
abbrev BZeroQROverlapScheme := Spec (CommRingCat.of BZeroQOverlapR)

def bZeroQRInclQ : BZeroQROverlapScheme ⟶ BZeroThirdChartScheme .x2 :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance : IsOpenImmersion bZeroQRInclQ := by unfold bZeroQRInclQ; infer_instance

def bZeroQRInclR : BZeroQROverlapScheme ⟶ BZeroThirdChartScheme .slope :=
  Spec.map (CommRingCat.ofHom bZeroQREquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ BZeroROverlapQ))

instance : IsOpenImmersion bZeroQRInclR := by
  unfold bZeroQRInclR
  haveI := isIso_spec_ringEquiv bZeroQREquiv.symm
  infer_instance

theorem bZeroQRInclR_eq :
    bZeroQRInclR = Spec.map (CommRingCat.ofHom bZeroRtoQh.toRingHom) := by
  rw [bZeroQRInclR, spec_map_comp_ofHom]
  congr 2
  refine RingHom.ext fun x => ?_
  exact bZeroQREquiv_symm_algebraMap x

/-- The third modification of the second x1-chart: `Q ∪ R`. -/
abbrev BZeroChart1ThirdGlued : Scheme := spanGlued bZeroQRInclQ bZeroQRInclR

def bZeroThirdGluedToX0 : BZeroChart1ThirdGlued ⟶ BZeroIncidenceChartScheme .x0 :=
  spanDesc _ _ (Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom))
    (Spec.map (CommRingCat.ofHom bZeroHomR.toRingHom)) (by
      rw [bZeroQRInclR_eq, bZeroQRInclQ, spec_map_comp_ofHom, spec_map_comp_ofHom,
        bZeroQR_compat])

/-! ## Gluing step 2: `P ∪ (Q ∪ R)` along `P[1/v] ≃ R[1/h₂] ⊆ R` -/

abbrev BZeroPROverlapScheme := Spec (CommRingCat.of BZeroPOverlapR)

def bZeroPRInclP : BZeroPROverlapScheme ⟶ BZeroSecondChartScheme .slope :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance : IsOpenImmersion bZeroPRInclP := by unfold bZeroPRInclP; infer_instance

/-- The overlap inclusion into the x1-side `R`. -/
def bZeroPRInclR : BZeroPROverlapScheme ⟶ BZeroThirdChartScheme .slope :=
  Spec.map (CommRingCat.ofHom bZeroPREquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ BZeroROverlapP))

instance : IsOpenImmersion bZeroPRInclR := by
  unfold bZeroPRInclR
  haveI := isIso_spec_ringEquiv bZeroPREquiv.symm
  infer_instance

theorem bZeroPRInclR_eq :
    bZeroPRInclR = Spec.map (CommRingCat.ofHom bZeroRtoPv.toRingHom) := by
  rw [bZeroPRInclR, spec_map_comp_ofHom]
  congr 2
  refine RingHom.ext fun x => ?_
  exact bZeroPREquiv_symm_algebraMap x

def bZeroPRInclX1 : BZeroPROverlapScheme ⟶ BZeroChart1ThirdGlued :=
  bZeroPRInclR ≫ spanι₂ bZeroQRInclQ bZeroQRInclR

instance : IsOpenImmersion bZeroPRInclX1 := by unfold bZeroPRInclX1; infer_instance

/-- The modification over the x0-side chart: `P ∪ Q ∪ R`. -/
abbrev BZeroChart1SecondGlued : Scheme := spanGlued bZeroPRInclP bZeroPRInclX1

def bZeroSecondGluedToX0 : BZeroChart1SecondGlued ⟶ BZeroIncidenceChartScheme .x0 :=
  spanDesc _ _ (Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom))
    bZeroThirdGluedToX0 (by
      rw [bZeroPRInclX1, Category.assoc, bZeroThirdGluedToX0, spanι₂_desc, bZeroPRInclR_eq,
        bZeroPRInclP, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroPR_compat])

/-! ## Gluing step 3: `S ∪ (P ∪ Q ∪ R)` along the unchanged sparse overlap `S[1/k] ≃ P[1/h]` -/

def bZeroSPInclP : BZeroIncidenceOverlapScheme .sparse ⟶ BZeroSecondChartScheme .slope :=
  Spec.map (CommRingCat.ofHom bZeroSPEquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ BZeroPOverlapS))

instance : IsOpenImmersion bZeroSPInclP := by
  unfold bZeroSPInclP
  haveI := isIso_spec_ringEquiv bZeroSPEquiv.symm
  infer_instance

theorem bZeroSPInclP_eq :
    bZeroSPInclP = Spec.map (CommRingCat.ofHom bZeroPtoSk.toRingHom) := by
  rw [bZeroSPInclP, spec_map_comp_ofHom]
  congr 2
  refine RingHom.ext fun x => ?_
  exact bZeroSPEquiv_symm_algebraMap x

def bZeroSPInclX2 : BZeroIncidenceOverlapScheme .sparse ⟶ BZeroChart1SecondGlued :=
  bZeroSPInclP ≫ spanι₁ bZeroPRInclP bZeroPRInclX1

instance : IsOpenImmersion bZeroSPInclX2 := by unfold bZeroSPInclX2; infer_instance

/-- **The glued local ordered modified family over original chart 1.**  Its open embeddings
are exactly the four whole unlocalized charts `S, P, Q, R`. -/
abbrev BZeroChart1OrderedModifiedFamily : Scheme :=
  spanGlued (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2

/-- The open embeddings of the four whole unlocalized charts. -/
def bZeroChart1ι : (c : BZeroChart1Chart) →
    (BZeroChart1ChartScheme c ⟶ BZeroChart1OrderedModifiedFamily)
  | .sparse => spanι₁ _ _
  | .secondSlope => spanι₁ bZeroPRInclP bZeroPRInclX1 ≫ spanι₂ _ _
  | .thirdX2 => spanι₁ bZeroQRInclQ bZeroQRInclR ≫ spanι₂ bZeroPRInclP bZeroPRInclX1 ≫
      spanι₂ _ _
  | .thirdSlope => spanι₂ bZeroQRInclQ bZeroQRInclR ≫ spanι₂ bZeroPRInclP bZeroPRInclX1 ≫
      spanι₂ _ _

instance bZeroChart1ι_isOpenImmersion (c : BZeroChart1Chart) :
    IsOpenImmersion (bZeroChart1ι c) := by
  cases c <;> (unfold bZeroChart1ι; infer_instance)

/-- **All-point open cover** by the four whole charts. -/
theorem bZeroChart1_chart_cover (x : BZeroChart1OrderedModifiedFamily) :
    ∃ c y, bZeroChart1ι c y = x := by
  rcases span_jointly_surjective _ _ x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨.sparse, y, hy⟩
  · rcases span_jointly_surjective _ _ y with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨.secondSlope, z, ?_⟩
      rw [← hy, ← hz]; rfl
    · rcases span_jointly_surjective _ _ z with ⟨w, hw⟩ | ⟨w, hw⟩
      · refine ⟨.thirdX2, w, ?_⟩
        rw [← hy, ← hz, ← hw]; rfl
      · refine ⟨.thirdSlope, w, ?_⟩
        rw [← hy, ← hz, ← hw]; rfl

/-! ## The morphism to the R54 B-zero patch, the original global family and `Spec C[t]` -/

theorem bZeroChart1ToIncidence_compat :
    bZeroIncidenceOverlapInclusion .sparse ≫ bZeroIncidenceGlueData.ι .sparse =
      bZeroSPInclX2 ≫ bZeroSecondGluedToX0 ≫ bZeroIncidenceGlueData.ι .x0 := by
  let a := bZeroIncidenceOverlapSchemeTransition .sparse
  let b := bZeroIncidenceOverlapInclusion .x0
  let j := bZeroIncidenceGlueData.ι .x0
  let k := spanι₁ bZeroPRInclP bZeroPRInclX1
  let p := Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom)
  have hk : k ≫ bZeroSecondGluedToX0 = p := spanι₁_desc _ _ _ _ _
  have hc : a ≫ b = bZeroSPInclP ≫ p := by
    rw [bZeroSPInclP_eq]
    exact (spec_map_comp_ofHom _ _).trans <|
      (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) bZeroSP_compat.symm).trans <|
      (spec_map_comp_ofHom _ _).symm
  exact bZeroIncidence_glue_sparse_x0.trans <|
    (Category.assoc a b j).symm.trans <|
    (congrArg (· ≫ j) hc).trans <|
    (Category.assoc bZeroSPInclP p j).trans <|
    (congrArg (fun m => bZeroSPInclP ≫ m ≫ j) hk.symm).trans <|
    (Category.assoc bZeroSPInclP k (bZeroSecondGluedToX0 ≫ j)).symm

/-- The morphism of the local modified family to the R54 patch `BZeroIncidenceGluedFamily`. -/
def bZeroChart1ToIncidence : BZeroChart1OrderedModifiedFamily ⟶ BZeroIncidenceGluedFamily :=
  spanDesc _ _ (bZeroIncidenceGlueData.ι .sparse)
    (bZeroSecondGluedToX0 ≫ bZeroIncidenceGlueData.ι .x0) bZeroChart1ToIncidence_compat

/-- The morphism to the fixed ORIGINAL global family. -/
def bZeroChart1ToGlobal : BZeroChart1OrderedModifiedFamily ⟶ OriginalPencilGlobalFamily :=
  bZeroChart1ToIncidence ≫ bZeroIncidenceGluedToGlobal

/-- The full ORIGINAL parameter `t`. -/
def bZeroChart1Parameter :
    BZeroChart1OrderedModifiedFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroChart1ToIncidence ≫ bZeroIncidenceGluedParameter

theorem bZeroChart1Parameter_eq_global :
    bZeroChart1Parameter = bZeroChart1ToGlobal ≫ originalPencilGlobalFamilyParameter := by
  rw [bZeroChart1Parameter, bZeroChart1ToGlobal, bZeroIncidenceGluedParameter, Category.assoc]

theorem bZeroChart1ι_sparse_toIncidence :
    bZeroChart1ι .sparse ≫ bZeroChart1ToIncidence = bZeroIncidenceGlueData.ι .sparse :=
  spanι₁_desc _ _ _ _ _

theorem bZeroChart1ι_secondSlope_toIncidence :
    bZeroChart1ι .secondSlope ≫ bZeroChart1ToIncidence =
      Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom) ≫
        bZeroIncidenceGlueData.ι .x0 := by
  let j := bZeroIncidenceGlueData.ι .x0
  let a := spanι₁ bZeroPRInclP bZeroPRInclX1
  let b := spanι₂ (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2
  have hb : b ≫ bZeroChart1ToIncidence = bZeroSecondGluedToX0 ≫ j :=
    spanι₂_desc _ _ _ _ _
  have ha : a ≫ bZeroSecondGluedToX0 = Spec.map (CommRingCat.ofHom bZeroHomP.toRingHom) :=
    spanι₁_desc _ _ _ _ _
  exact (Category.assoc a b bZeroChart1ToIncidence).trans <|
    (congrArg (a ≫ ·) hb).trans <|
    (Category.assoc a bZeroSecondGluedToX0 j).symm.trans <|
    congrArg (· ≫ j) ha

theorem bZeroChart1ι_thirdX2_toIncidence :
    bZeroChart1ι .thirdX2 ≫ bZeroChart1ToIncidence =
      Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom) ≫
        bZeroIncidenceGlueData.ι .x0 := by
  let j := bZeroIncidenceGlueData.ι .x0
  let a := spanι₁ bZeroQRInclQ bZeroQRInclR
  let b := spanι₂ bZeroPRInclP bZeroPRInclX1
  let c := spanι₂ (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2
  have hc : c ≫ bZeroChart1ToIncidence = bZeroSecondGluedToX0 ≫ j :=
    spanι₂_desc _ _ _ _ _
  have hb : b ≫ bZeroSecondGluedToX0 = bZeroThirdGluedToX0 :=
    spanι₂_desc _ _ _ _ _
  have ha : a ≫ bZeroThirdGluedToX0 = Spec.map (CommRingCat.ofHom bZeroHomQ.toRingHom) :=
    spanι₁_desc _ _ _ _ _
  have hbc : (b ≫ c) ≫ bZeroChart1ToIncidence = bZeroThirdGluedToX0 ≫ j :=
    (Category.assoc b c bZeroChart1ToIncidence).trans <|
      (congrArg (b ≫ ·) hc).trans <|
      (Category.assoc b bZeroSecondGluedToX0 j).symm.trans <|
      congrArg (· ≫ j) hb
  exact (Category.assoc a (b ≫ c) bZeroChart1ToIncidence).trans <|
    (congrArg (a ≫ ·) hbc).trans <|
    (Category.assoc a bZeroThirdGluedToX0 j).symm.trans <|
    congrArg (· ≫ j) ha

theorem bZeroChart1ι_thirdSlope_toIncidence :
    bZeroChart1ι .thirdSlope ≫ bZeroChart1ToIncidence =
      Spec.map (CommRingCat.ofHom bZeroHomR.toRingHom) ≫
        bZeroIncidenceGlueData.ι .x0 := by
  let j := bZeroIncidenceGlueData.ι .x0
  let a := spanι₂ bZeroQRInclQ bZeroQRInclR
  let b := spanι₂ bZeroPRInclP bZeroPRInclX1
  let c := spanι₂ (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclX2
  have hc : c ≫ bZeroChart1ToIncidence = bZeroSecondGluedToX0 ≫ j :=
    spanι₂_desc _ _ _ _ _
  have hb : b ≫ bZeroSecondGluedToX0 = bZeroThirdGluedToX0 :=
    spanι₂_desc _ _ _ _ _
  have ha : a ≫ bZeroThirdGluedToX0 = Spec.map (CommRingCat.ofHom bZeroHomR.toRingHom) :=
    spanι₂_desc _ _ _ _ _
  have hbc : (b ≫ c) ≫ bZeroChart1ToIncidence = bZeroThirdGluedToX0 ≫ j :=
    (Category.assoc b c bZeroChart1ToIncidence).trans <|
      (congrArg (b ≫ ·) hc).trans <|
      (Category.assoc b bZeroSecondGluedToX0 j).symm.trans <|
      congrArg (· ≫ j) hb
  exact (Category.assoc a (b ≫ c) bZeroChart1ToIncidence).trans <|
    (congrArg (a ≫ ·) hbc).trans <|
    (Category.assoc a bZeroThirdGluedToX0 j).symm.trans <|
    congrArg (· ≫ j) ha

/-- Agreement with the R54-era chart maps `bZeroSecondChartToPatch`, `bZeroThirdChartToPatch`. -/
theorem bZeroChart1ι_toIncidence_eq_patch :
    bZeroChart1ι .secondSlope ≫ bZeroChart1ToIncidence = bZeroSecondChartToPatch .slope ∧
    bZeroChart1ι .thirdX2 ≫ bZeroChart1ToIncidence = bZeroThirdChartToPatch .x2 ∧
    bZeroChart1ι .thirdSlope ≫ bZeroChart1ToIncidence = bZeroThirdChartToPatch .slope := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bZeroChart1ι_secondSlope_toIncidence]; rfl
  · let a := (bZeroSecondChartHom .x1).toRingHom
    let b := (bZeroThirdChartHom .x2).toRingHom
    let j := bZeroIncidenceGlueData.ι .x0
    exact bZeroChart1ι_thirdX2_toIncidence.trans <|
      (congrArg (· ≫ j) (spec_map_comp_ofHom a b).symm).trans <|
      Category.assoc (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom a)) j
  · let a := (bZeroSecondChartHom .x1).toRingHom
    let b := (bZeroThirdChartHom .slope).toRingHom
    let j := bZeroIncidenceGlueData.ι .x0
    exact bZeroChart1ι_thirdSlope_toIncidence.trans <|
      (congrArg (· ≫ j) (spec_map_comp_ofHom a b).symm).trans <|
      Category.assoc (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom a)) j

end
end E11Paper1.Chart4

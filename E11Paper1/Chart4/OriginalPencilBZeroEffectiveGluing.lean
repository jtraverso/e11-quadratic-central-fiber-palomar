module

public import E11Paper1.Chart4.OriginalPencilBZeroOverlapGeometry
public import E11Paper1.Chart4.BZeroSaturationProof
public import E11Paper1.SmoothTwoActiveGluing

@[expose] public section

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-! Effective gluing of the two actual B-zero incidence charts.
This is a local piece over original chart 1, not the complete modified family.
No blowup universal property, global source coverage, normalization or SNC is assumed. -/

theorem bZeroIncidence_no_three_distinct (i j k : BZeroIncidenceSide)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  cases i <;> cases j <;> cases k <;> simp_all

def bZeroIncidenceGluingTransition (i j : BZeroIncidenceSide) (hij : i ≠ j) :
    BZeroIncidenceOverlapScheme i ⟶ BZeroIncidenceOverlapScheme j := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact bZeroIncidenceOverlapSchemeIso.hom
  · exact bZeroIncidenceOverlapSchemeIso.inv
  · exact (hij rfl).elim

theorem bZeroIncidenceGluingTransition_inverse (i j : BZeroIncidenceSide)
    (hij : i ≠ j) :
    bZeroIncidenceGluingTransition i j hij ≫
      bZeroIncidenceGluingTransition j i hij.symm = 𝟙 _ := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact bZeroIncidenceOverlapSchemeIso.hom_inv_id
  · exact bZeroIncidenceOverlapSchemeIso.inv_hom_id
  · exact (hij rfl).elim

def bZeroIncidenceCategoryGlueData' : CategoryTheory.GlueData' Scheme.{0} where
  J := BZeroIncidenceSide
  U := BZeroIncidenceChartScheme
  V i _ _ := BZeroIncidenceOverlapScheme i
  f i _ _ := bZeroIncidenceOverlapInclusion i
  f_mono _ _ _ := inferInstance
  f_hasPullback _ _ _ _ _ := inferInstance
  t := bZeroIncidenceGluingTransition
  t' i j k hij hik hjk := (bZeroIncidence_no_three_distinct i j k hij hik hjk).elim
  t_fac i j k hij hik hjk := (bZeroIncidence_no_three_distinct i j k hij hik hjk).elim
  t_inv := bZeroIncidenceGluingTransition_inverse
  cocycle i j k hij hik hjk := (bZeroIncidence_no_three_distinct i j k hij hik hjk).elim

def bZeroIncidenceGlueData : Scheme.GlueData where
  toGlueData := CategoryTheory.GlueData.ofGlueData' bZeroIncidenceCategoryGlueData'
  f_open i j := by
    classical
    change IsOpenImmersion (bZeroIncidenceCategoryGlueData'.f' i j)
    dsimp only [CategoryTheory.GlueData'.f']
    split_ifs with h
    · subst j
      infer_instance
    · haveI : IsOpenImmersion (bZeroIncidenceCategoryGlueData'.f i j h) :=
        bZeroIncidenceOverlapInclusion_isOpenImmersion i
      exact IsOpenImmersion.comp _ _

abbrev BZeroIncidenceGluedFamily : Scheme := bZeroIncidenceGlueData.glued

theorem bZeroIncidenceGlueToGlobal_compatible (i j : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.f i j ≫ bZeroIncidenceChartToGlobal i =
      (bZeroIncidenceGlueData.t i j ≫ bZeroIncidenceGlueData.f j i) ≫
        bZeroIncidenceChartToGlobal j := by
  apply glueData'_ofGlueData'_compatible bZeroIncidenceCategoryGlueData'
    bZeroIncidenceChartToGlobal
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · change bZeroIncidenceOverlapInclusion .x0 ≫ bZeroIncidenceChartToGlobal .x0 =
      bZeroIncidenceOverlapSchemeIso.hom ≫
        bZeroIncidenceOverlapInclusion .sparse ≫ bZeroIncidenceChartToGlobal .sparse
    simpa only [bZeroIncidenceOverlapToGlobal, Category.assoc] using
      bZeroIncidenceOverlapSchemeIso_over_global.symm
  · change bZeroIncidenceOverlapInclusion .sparse ≫ bZeroIncidenceChartToGlobal .sparse =
      bZeroIncidenceOverlapSchemeTransition .sparse ≫
        bZeroIncidenceOverlapInclusion .x0 ≫ bZeroIncidenceChartToGlobal .x0
    simpa only [bZeroIncidenceOverlapToGlobal, Category.assoc] using
      (bZeroIncidenceOverlapSchemeTransition_over_global .sparse).symm
  · exact (hij rfl).elim

def bZeroIncidenceGluedToGlobal :
    BZeroIncidenceGluedFamily ⟶ OriginalPencilGlobalFamily :=
  glueCompatibleMorphisms bZeroIncidenceGlueData bZeroIncidenceChartToGlobal
    bZeroIncidenceGlueToGlobal_compatible

@[reassoc]
theorem bZeroIncidenceGluedToGlobal_chart (side : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedToGlobal =
      bZeroIncidenceChartToGlobal side :=
  ι_glueCompatibleMorphisms bZeroIncidenceGlueData _ _ side

def bZeroIncidenceGluedParameter :
    BZeroIncidenceGluedFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroIncidenceGluedToGlobal ≫ originalPencilGlobalFamilyParameter

theorem bZeroIncidenceGluedParameter_chart (side : BZeroIncidenceSide) :
    bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (bZeroIncidenceChartParameter side))) := by
  rw [bZeroIncidenceGluedParameter, bZeroIncidenceGluedToGlobal_chart_assoc]
  exact bZeroIncidenceChartToGlobal_over_complex_parameter side

theorem bZeroIncidenceGlued_chart_cover (x : BZeroIncidenceGluedFamily.carrier) :
    ∃ side y, bZeroIncidenceGlueData.ι side y = x :=
  bZeroIncidenceGlueData.ι_jointly_surjective x

theorem bZeroIncidenceGlued_chart_intersections (i j : BZeroIncidenceSide) :
    IsPullback (bZeroIncidenceGlueData.f i j)
      (bZeroIncidenceGlueData.t i j ≫ bZeroIncidenceGlueData.f j i)
      (bZeroIncidenceGlueData.ι i) (bZeroIncidenceGlueData.ι j) :=
  IsPullback.of_isLimit (bZeroIncidenceGlueData.vPullbackConeIsLimit i j)

/-- Literal fibre over original t=0, not an independently chosen boundary. -/
abbrev BZeroIncidenceGluedZeroFiber : Scheme :=
  pullback bZeroIncidenceGluedParameter (polynomialZeroLocusι ℂ)

abbrev BZeroIncidenceChartZeroFiber (side : BZeroIncidenceSide) : Scheme :=
  Spec (CommRingCat.of (BZeroIncidenceChartRing side ⧸
    Ideal.span {bZeroIncidenceChartParameter side}))

def bZeroIncidenceGluedZeroFiberChartIso (side : BZeroIncidenceSide) :
    pullback (bZeroIncidenceGlueData.ι side)
      (pullback.fst bZeroIncidenceGluedParameter (polynomialZeroLocusι ℂ)) ≅
        BZeroIncidenceChartZeroFiber side :=
  principalChartZeroFiberIso _ _ _ (bZeroIncidenceGluedParameter_chart side)

def bZeroIncidenceGluedZeroFiberChartι (side : BZeroIncidenceSide) :
    BZeroIncidenceChartZeroFiber side ⟶ BZeroIncidenceGluedZeroFiber :=
  principalChartZeroFiberι _ _ _ (bZeroIncidenceGluedParameter_chart side)

instance bZeroIncidenceGluedZeroFiberChartι_isOpenImmersion (side : BZeroIncidenceSide) :
    IsOpenImmersion (bZeroIncidenceGluedZeroFiberChartι side) := by
  exact @principalChartZeroFiberι_isOpenImmersion ℂ (BZeroIncidenceChartRing side) _ _ _
    (bZeroIncidenceChartParameter side) _ bZeroIncidenceGluedParameter (bZeroIncidenceGlueData.ι side)
    (bZeroIncidenceGlueData.ι_isOpenImmersion side) (bZeroIncidenceGluedParameter_chart side)

theorem bZeroIncidenceGluedZeroFiberChartι_comp (side : BZeroIncidenceSide) :
    bZeroIncidenceGluedZeroFiberChartι side ≫
      pullback.fst bZeroIncidenceGluedParameter (polynomialZeroLocusι ℂ) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span {bZeroIncidenceChartParameter side}))) ≫
            bZeroIncidenceGlueData.ι side :=
  principalChartZeroFiberι_comp _ _ _ _

theorem bZeroIncidenceGluedZeroFiber_chart_cover (z : BZeroIncidenceGluedZeroFiber.carrier) :
    ∃ side y, bZeroIncidenceGluedZeroFiberChartι side y = z := by
  obtain ⟨side, x, hx⟩ := bZeroIncidenceGlueData.ι_jointly_surjective
    (pullback.fst bZeroIncidenceGluedParameter (polynomialZeroLocusι ℂ) z)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
  let e := bZeroIncidenceGluedZeroFiberChartIso side
  refine ⟨side, e.hom w, ?_⟩
  have he : e.hom ≫ bZeroIncidenceGluedZeroFiberChartι side =
      pullback.snd (bZeroIncidenceGlueData.ι side) _ := by
    change e.hom ≫ e.inv ≫ _ = _
    exact e.hom_inv_id_assoc _
  exact (Scheme.Hom.comp_apply e.hom (bZeroIncidenceGluedZeroFiberChartι side) w).symm.trans
    ((congrArg (fun m => m w) he).trans hw)

theorem bZeroIncidenceGluedPoint_global (side : BZeroIncidenceSide) (h : ℂ) :
    bZeroIncidenceGluedToGlobal
      (bZeroIncidenceGlueData.ι side (bZeroIncidenceChartPoint side h)) =
        bZeroGlobalPoint := by
  exact (Scheme.Hom.comp_apply (bZeroIncidenceGlueData.ι side) bZeroIncidenceGluedToGlobal
    (bZeroIncidenceChartPoint side h)).symm.trans
    ((congrArg (fun m => m (bZeroIncidenceChartPoint side h))
      (bZeroIncidenceGluedToGlobal_chart side)).trans (bZeroIncidenceChartPoint_global side h))

theorem bZeroIncidenceGlued_consumer :
    E11Paper1.Chart4.BZeroSaturationTask.CompleteGate ∧
    (∀ side, IsOpenImmersion (bZeroIncidenceGlueData.ι side)) ∧
    (∀ x : BZeroIncidenceGluedFamily.carrier,
      ∃ side y, bZeroIncidenceGlueData.ι side y = x) ∧
    (∀ side, bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedToGlobal =
      bZeroIncidenceChartToGlobal side) ∧
    (∀ side, bZeroIncidenceGlueData.ι side ≫ bZeroIncidenceGluedParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (bZeroIncidenceChartParameter side)))) ∧
    (∀ side, IsOpenImmersion (bZeroIncidenceGluedZeroFiberChartι side)) ∧
    (∀ z : BZeroIncidenceGluedZeroFiber.carrier,
      ∃ side y, bZeroIncidenceGluedZeroFiberChartι side y = z) :=
  ⟨E11Paper1.Chart4.BZeroSaturationTask.completeGate, fun _ => inferInstance,
    bZeroIncidenceGlued_chart_cover, bZeroIncidenceGluedToGlobal_chart,
    bZeroIncidenceGluedParameter_chart, fun _ => inferInstance,
    bZeroIncidenceGluedZeroFiber_chart_cover⟩

end
end E11Paper1.Chart4

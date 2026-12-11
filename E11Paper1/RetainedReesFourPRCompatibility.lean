module

public import E11Paper1.RetainedReesFourSparseLattice
public import E11Paper1.RetainedReesFourComponentCover
public import E11Paper1.Chart4.BZeroPROverlapMaps

@[expose] public section

/-! Comparison of the actual P/R gluing with the sector-4 graph. -/
namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
attribute [local instance] OriginalSectorGraphFaces.ambientCommRing
  OriginalSectorGraphFaces.ambientSelfAction
  OriginalSectorGraphFaces.chartBaseCommRing OriginalSectorGraphFaces.graphSelfAction
namespace RetainedReesPR

local instance pSelfAction (c : BZeroSSChart) :
    DistribMulAction (BZeroSSChartRing c) (BZeroSSChartRing c) :=
  (Semiring.toModule : Module (BZeroSSChartRing c) (BZeroSSChartRing c)).toDistribMulAction
open OriginalSectorGraphEmbeddings
open RetainedReesR (χ χ_zero χ_mul)
attribute [local irreducible] RetainedReesR.χ

def one : PRU1 →+* Common :=
  kLoc (RetainedReesP.legacyEmbedding .u1) (ssX 2) (RetainedReesP.legacyEmbedding_X_unit .u1 2)

theorem one_base (a : BZeroSSChartRing .u1) :
    one (algebraMap _ PRU1 a) = RetainedReesP.legacyEmbedding .u1 a := kLoc_algebraMap _ _ _ a

theorem one_injective : Function.Injective one :=
  kLoc_injective _ (RetainedReesP.legacyEmbedding_injective .u1) _ _

theorem one_scalar (a : ℂ) : one (algebraMap ℂ PRU1 a) = algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing .u1) PRU1,
    one_base, RetainedReesP.legacyEmbedding_scalar]

theorem one_inv : one pinv1 = (χ (-UniversalSectorFan.dual 8 2) : Common) := by
  apply (χ (UniversalSectorFan.dual 8 2)).isUnit.mul_right_injective
  have h := congrArg one pl1_inv
  rw [map_mul, map_one, one_base, RetainedReesP.legacyEmbedding_X] at h
  rw [show UniversalSectorFan.coordinateSign (RetainedReesP.index .u1) 2 = 1 from
    by simp [RetainedReesP.index, UniversalSectorFan.coordinateSign], map_one, one_mul] at h
  calc
    _ = 1 := h
    _ = _ := by
      change 1 = (χ (UniversalSectorFan.dual 8 2) : Common) *
        (χ (-UniversalSectorFan.dual 8 2) : Common)
      rw [χ_mul, add_neg_cancel, χ_zero]
      rfl

def four : PRU4 →+* Common :=
  kLoc (RetainedReesP.legacyEmbedding .u4) (ssX 1) (RetainedReesP.legacyEmbedding_X_unit .u4 1)

theorem four_base (a : BZeroSSChartRing .u4) :
    four (algebraMap _ PRU4 a) = RetainedReesP.legacyEmbedding .u4 a := kLoc_algebraMap _ _ _ a

theorem four_injective : Function.Injective four :=
  kLoc_injective _ (RetainedReesP.legacyEmbedding_injective .u4) _ _

theorem four_scalar (a : ℂ) : four (algebraMap ℂ PRU4 a) = algebraMap ℂ Common a := by
  rw [IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing .u4) PRU4,
    four_base, RetainedReesP.legacyEmbedding_scalar]

theorem four_inv : four pinv4 = (χ (-UniversalSectorFan.dual 11 1) : Common) := by
  apply (χ (UniversalSectorFan.dual 11 1)).isUnit.mul_right_injective
  have h := congrArg four pl4_inv
  rw [map_mul, map_one, four_base, RetainedReesP.legacyEmbedding_X] at h
  rw [show UniversalSectorFan.coordinateSign (RetainedReesP.index .u4) 1 = 1 from
    by simp [RetainedReesP.index, UniversalSectorFan.coordinateSign], map_one, one_mul] at h
  calc
    _ = 1 := h
    _ = _ := by
      change 1 = (χ (UniversalSectorFan.dual 11 1) : Common) *
        (χ (-UniversalSectorFan.dual 11 1) : Common)
      rw [χ_mul, add_neg_cancel, χ_zero]
      rfl

theorem dual_one (k : Fin 5) : UniversalSectorFan.dual 13 k =
    ![UniversalSectorFan.dual 8 0,
      UniversalSectorFan.dual 8 4 + UniversalSectorFan.dual 8 2,
      UniversalSectorFan.dual 8 1 + UniversalSectorFan.dual 8 2,
      UniversalSectorFan.dual 8 3, -UniversalSectorFan.dual 8 2] k := by
  fin_cases k <;> decide +kernel

theorem dual_four (k : Fin 5) : UniversalSectorFan.dual 14 k =
    ![UniversalSectorFan.dual 11 0,
      UniversalSectorFan.dual 11 4 + UniversalSectorFan.dual 11 1,
      UniversalSectorFan.dual 11 3,
      UniversalSectorFan.dual 11 1 + UniversalSectorFan.dual 11 2,
      -UniversalSectorFan.dual 11 1] k := by
  fin_cases k <;> decide +kernel

theorem one_prGw : one.comp prGw.toRingHom = RetainedReesR.legacyEmbedding .w := by
  apply resQuot_ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, one_scalar, RetainedReesR.legacyEmbedding_scalar]
  · intro k
    change one (prGw (resX k)) = RetainedReesR.legacyEmbedding .w (resX k)
    rw [prGw_X, RetainedReesR.legacyEmbedding_X]
    fin_cases k <;>
      simp [prGwVals, one_base, one_inv, RetainedReesP.legacyEmbedding_X,
        RetainedReesP.index, RetainedReesR.index, UniversalSectorFan.coordinateSign, χ_mul, dual_one]

theorem four_prGs : four.comp prGs.toRingHom = RetainedReesR.legacyEmbedding .s := by
  apply resQuot_ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, four_scalar, RetainedReesR.legacyEmbedding_scalar]
  · intro k
    change four (prGs (resX k)) = RetainedReesR.legacyEmbedding .s (resX k)
    rw [prGs_X, RetainedReesR.legacyEmbedding_X]
    fin_cases k <;>
      simp [prGsVals, four_base, four_inv, RetainedReesP.legacyEmbedding_X,
        RetainedReesP.index, RetainedReesR.index, UniversalSectorFan.coordinateSign, χ_mul, dual_four]


theorem p_separator (c : BZeroSSChart) (d : Fin 15) (k : Fin 5)
    (hm : UniversalSectorFan.separator (RetainedReesP.index c)
      (UniversalSectorFan.weight (RetainedReesP.index c) d) =
        UniversalSectorFan.dual (RetainedReesP.index c) k)
    (hs : UniversalSectorFan.coordinateSign (RetainedReesP.index c) k = 1) :
    RetainedReesP.chartIso c ((input 3).g (RetainedReesP.index c) d) = ssX k := by
  apply RetainedReesP.legacyEmbedding_injective c
  refine (RetainedReesP.legacyEmbedding_chart c ((input 3).g (RetainedReesP.index c) d)).trans ?_
  change embedding 3 (RetainedReesP.index c) (Ideal.Quotient.mk _
    (UniversalSectorFan.monomialDenominator (RetainedReesP.index c)
      (UniversalSectorFan.weight (RetainedReesP.index c) d))) = _
  rw [embedding_mk, UniversalSectorFan.monomialDenominator, UniversalSectorFan.embed_single,
    RetainedReesP.legacyEmbedding_X, hs, map_one, one_mul, RetainedReesP.χ_value]
  change quotientLocal 3 (AddMonoidAlgebra.single
    (UniversalSectorFan.separator (RetainedReesP.index c)
      (UniversalSectorFan.weight (RetainedReesP.index c) d)) 1) = _
  rw [hm]

theorem separator_one : RetainedReesP.chartIso .u1 ((input 3).g (8 : Fin 15) (13 : Fin 15)) = prB1 :=
  p_separator .u1 13 2 (by decide +kernel)
    (by simp [RetainedReesP.index, UniversalSectorFan.coordinateSign])

theorem separator_four : RetainedReesP.chartIso .u4 ((input 3).g (11 : Fin 15) (14 : Fin 15)) = prB4 :=
  p_separator .u4 14 1 (by decide +kernel)
    (by simp [RetainedReesP.index, UniversalSectorFan.coordinateSign])

private theorem cancelEquiv {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (f : A →+* T) (a : A) :
    f (e.symm (e a)) = f a := congrArg f (e.symm_apply_apply a)

/-- Compare the maps to the actual graph on a full affine overlap. -/
theorem compare {A : Type} [CommRing A] (κ : A →+* Common) (hκ : Function.Injective κ)
    (c : BZeroSSChart) (d : BZeroResSide)
    (a : BZeroSSChartRing c →+* A) (b : BZeroResChartRing d →+* A)
    (ha : κ.comp a = RetainedReesP.legacyEmbedding c)
    (hb : κ.comp b = RetainedReesR.legacyEmbedding d)
    (hu : IsUnit (a (RetainedReesP.chartIso c
      ((input 3).g (RetainedReesP.index c) (RetainedReesR.index d))))) :
    Spec.map (CommRingCat.ofHom a) ≫ bZeroSSι c ≫ RetainedReesP.toGraph =
      Spec.map (CommRingCat.ofHom b) ≫ bZeroResι d ≫ RetainedReesR.toGraph := by
  have ha' : κ.comp (a.comp (RetainedReesP.chartIso c).toRingHom) =
      embedding 3 (RetainedReesP.index c) := by
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun ha (RetainedReesP.chartIso c x)).trans
      (RetainedReesP.legacyEmbedding_chart c x)
  have hb' : κ.comp (b.comp (RetainedReesR.chartIso d).toRingHom) =
      embedding 3 (RetainedReesR.index d) := by
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun hb (RetainedReesR.chartIso d x)).trans
      (cancelEquiv (RetainedReesR.chartIso d) (embedding 3 (RetainedReesR.index d)) x)
  have h := RetainedReesR.actualGraph_compare 3 (RetainedReesP.index c) (RetainedReesR.index d)
    κ hκ (a.comp (RetainedReesP.chartIso c).toRingHom)
    (b.comp (RetainedReesR.chartIso d).toRingHom) ha' hb' hu
  calc
    _ = Spec.map (CommRingCat.ofHom a) ≫
        (Spec.map (CommRingCat.ofHom (RetainedReesP.chartIso c).toRingHom) ≫
          OriginalSectorGlued.chart 3 (RetainedReesP.index c)) := by rw [RetainedReesP.chart_toGraph]
    _ = Spec.map (CommRingCat.ofHom (a.comp (RetainedReesP.chartIso c).toRingHom)) ≫
        OriginalSectorGlued.chart 3 (RetainedReesP.index c) := by
      rw [← Category.assoc, spec_map_comp_ofHom]
    _ = Spec.map (CommRingCat.ofHom (b.comp (RetainedReesR.chartIso d).toRingHom)) ≫
        OriginalSectorGlued.chart 3 (RetainedReesR.index d) := h
    _ = Spec.map (CommRingCat.ofHom b) ≫
        (Spec.map (CommRingCat.ofHom (RetainedReesR.chartIso d).toRingHom) ≫
          OriginalSectorGlued.chart 3 (RetainedReesR.index d)) := by
      rw [← Category.assoc, spec_map_comp_ofHom]
    _ = _ := by rw [RetainedReesR.chart_toGraph]; rfl

theorem piece_one : bZeroPRjP1 ≫ RetainedReesP.toGraph =
    Spec.map (CommRingCat.ofHom prGw.toRingHom) ≫ bZeroResι .w ≫ RetainedReesR.toGraph := by
  rw [bZeroPRjP1, Category.assoc]
  exact compare one one_injective .u1 .w (algebraMap _ PRU1) prGw.toRingHom
    (RingHom.ext one_base) one_prGw (by
      change IsUnit ((algebraMap (BZeroSSChartRing .u1) PRU1)
        (RetainedReesP.chartIso .u1 ((input 3).g (8 : Fin 15) (13 : Fin 15))))
      rw [separator_one]
      exact IsLocalization.Away.algebraMap_isUnit prB1)

theorem piece_four : bZeroPRjP4 ≫ RetainedReesP.toGraph =
    Spec.map (CommRingCat.ofHom prGs.toRingHom) ≫ bZeroResι .s ≫ RetainedReesR.toGraph := by
  rw [bZeroPRjP4, Category.assoc]
  exact compare four four_injective .u4 .s (algebraMap _ PRU4) prGs.toRingHom
    (RingHom.ext four_base) four_prGs (by
      change IsUnit ((algebraMap (BZeroSSChartRing .u4) PRU4)
        (RetainedReesP.chartIso .u4 ((input 3).g (11 : Fin 15) (14 : Fin 15))))
      rw [separator_four]
      exact IsLocalization.Away.algebraMap_isUnit prB4)

/-- The original whole P/R gluing, including every boundary point. -/
@[reassoc]
theorem whole_compatible :
    bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ RetainedReesR.toGraph =
      bZeroPRPreimageP.ι ≫ RetainedReesP.toGraph := by
  apply bZeroPRWholeP_hom_ext
  · change opensLift _ _ _ ≫ bZeroPRToR ≫ _ = _
    rw [bZeroPRToR_1_assoc, opensLift_ι_assoc, opensLift_ι_assoc]
    have h : Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫ bZeroPRjRw =
        Spec.map (CommRingCat.ofHom prGw.toRingHom) ≫ bZeroResι .w := by
      rw [bZeroPRjRw, ← Category.assoc, spec_map_comp_ofHom, bZeroPRE1_symm_comp]
    rw [← Category.assoc, h]
    exact piece_one.symm
  · change opensLift _ _ _ ≫ bZeroPRToR ≫ _ = _
    rw [bZeroPRToR_4_assoc, opensLift_ι_assoc, opensLift_ι_assoc]
    have h : Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫ bZeroPRjRs =
        Spec.map (CommRingCat.ofHom prGs.toRingHom) ≫ bZeroResι .s := by
      rw [bZeroPRjRs, ← Category.assoc, spec_map_comp_ofHom, bZeroPRE4_symm_comp]
    rw [← Category.assoc, h]
    exact piece_four.symm

end RetainedReesPR
end
end E11Paper1.Chart4

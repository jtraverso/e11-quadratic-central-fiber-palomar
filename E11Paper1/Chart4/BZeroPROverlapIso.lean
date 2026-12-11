module

public import E11Paper1.Chart4.BZeroPROverlapTransition

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, PR3: the scheme isomorphism of the WHOLE resolved preimages

`bZeroPRIso : P'.toScheme ≅ R'.toScheme`, where `P' = bZeroPRPreimageP` is the WHOLE preimage of the
quadratic PR overlap in the EXISTING `BZeroSecondSlopeResolved` and `R' = bZeroPRPreimageR` the
WHOLE preimage in the EXISTING `BZeroThirdSlopeResolved`.  It is glued (Mathlib
`Scheme.Cover.glueMorphisms`) from the explicit affine comparisons `bZeroPRE1`, `bZeroPRE4` over the
all-point two-chart covers; agreement on the actual cross intersections is checked through the
EXISTING overlap squares of `P` (`U1 ∩ U4`) and of `R` (`R_w ∩ R_s`) and the ring identities A, B.

No smoothness, surjectivity, normality, separatedness or comparison hypothesis is used.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- Convenient name: the WHOLE preimage `P'` as a scheme. -/
abbrev BZeroPRWholeP : Scheme := bZeroPRPreimageP.toScheme
/-- Convenient name: the WHOLE preimage `R'` as a scheme. -/
abbrev BZeroPRWholeR : Scheme := bZeroPRPreimageR.toScheme

/-! ## Agreement on the cross intersections -/

theorem spec_map_ringEquiv_symm_comp {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
      𝟙 _ := by
  rw [spec_map_comp_ofHom, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem spec_map_ringEquiv_comp_symm {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      𝟙 _ := by
  rw [spec_map_comp_ofHom, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem bZeroPRE1_symm_comp : bZeroPRE1.symm.toRingHom.comp (algebraMap _ PRRw) = prGw.toRingHom :=
  RingHom.ext fun x => bZeroPRE1_symm_algebraMap x

theorem bZeroPRE4_symm_comp : bZeroPRE4.symm.toRingHom.comp (algebraMap _ PRRs) = prGs.toRingHom :=
  RingHom.ext fun x => bZeroPRE4_symm_algebraMap x

theorem bZeroPRE1_comp : bZeroPRE1.toRingHom.comp (algebraMap _ PRU1) = prF1.toRingHom :=
  RingHom.ext fun x => bZeroPRE1_algebraMap x

theorem bZeroPRE4_comp : bZeroPRE4.toRingHom.comp (algebraMap _ PRU4) = prF4.toRingHom :=
  RingHom.ext fun x => bZeroPRE4_algebraMap x

/-- The identity on the P-side intersection `U1 ∩ U4 = Spec U1[1/(b q)]`. -/
theorem bZeroPR_V14_identity :
    Spec.map (CommRingCat.ofHom prR1) ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
        bZeroPRjRw =
      bZeroSSFullTransition .u1 .u4 ≫ Spec.map (CommRingCat.ofHom prR4) ≫
        Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫ bZeroPRjRs := by
  have hw := bZeroRes_overlap_isPullback.w
  rw [bZeroResInclS_eq] at hw
  simp only [bZeroPRjRw, bZeroPRjRs, ← Category.assoc, spec_map_comp_ofHom]
  rw [bZeroPRE1_symm_comp, ← prKappa_comp, bZeroPRE4_symm_comp, ← spec_map_comp_ofHom,
    Category.assoc]
  change Spec.map _ ≫ bZeroResInclW ≫ _ = _
  rw [hw, ← Category.assoc, spec_map_comp_ofHom, bZeroPR_identityA,
    show bZeroSSFullTransition .u1 .u4 = Spec.map (CommRingCat.ofHom prTau.toRingHom) from rfl,
    spec_map_comp_ofHom]

/-- **Agreement on the cross intersection of the two P-side charts.** -/
theorem bZeroPR_hgP {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of PRU1))
    (b : Z ⟶ Spec (CommRingCat.of PRU4)) (h : a ≫ bZeroPRjP1 = b ≫ bZeroPRjP4) :
    a ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫ bZeroPRjRw =
      b ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫ bZeroPRjRs := by
  have pb := bZeroSSResolved_overlap_isPullback .u1 .u4
  have hc : (a ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u1) PRU1))) ≫
      bZeroSSι .u1 =
      (b ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u4) PRU4))) ≫
        bZeroSSι .u4 := by
    simpa only [bZeroPRjP1, bZeroPRjP4, Category.assoc] using h
  set m := pb.lift _ _ hc
  have hm1 : m ≫ bZeroSSFullOverlapIncl .u1 .u4 =
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u1) PRU1)) :=
    pb.lift_fst _ _ hc
  have hm2 : m ≫ bZeroSSFullTransition .u1 .u4 ≫ bZeroSSFullOverlapIncl .u4 .u1 =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u4) PRU4)) :=
    pb.lift_snd _ _ hc
  have ha : a = m ≫ Spec.map (CommRingCat.ofHom prR1) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u1) PRU1))), ← hm1, Category.assoc,
      spec_map_comp_ofHom, prR1_comp]
    rfl
  have hb : b = m ≫ bZeroSSFullTransition .u1 .u4 ≫ Spec.map (CommRingCat.ofHom prR4) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u4) PRU4))), ← hm2, Category.assoc,
      Category.assoc, spec_map_comp_ofHom, prR4_comp]
    rfl
  rw [ha, hb]
  simp only [Category.assoc]
  rw [bZeroPR_V14_identity]

theorem bZeroSSFullOverlapIncl_14 : bZeroSSFullOverlapIncl .u1 .u4 =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u1) PRL14)) := rfl

theorem bZeroSSFullOverlapIncl_41 : bZeroSSFullOverlapIncl .u4 .u1 =
    Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u4) PRL41)) := rfl

theorem bZeroSSFullTransition_14 : bZeroSSFullTransition .u1 .u4 =
    Spec.map (CommRingCat.ofHom prTau.toRingHom) := rfl

/-- The identity on the R-side intersection `Spec R_w[1/(h₂ r)]`. -/
theorem bZeroPR_M_identity :
    Spec.map (CommRingCat.ofHom prRa) ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫
        bZeroPRjP1 =
      Spec.map (CommRingCat.ofHom prLamS) ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫
        bZeroPRjP4 := by
  have hw := bZeroSSResolved_overlap_condition .u1 .u4
  rw [bZeroSSFullOverlapIncl_14, bZeroSSFullOverlapIncl_41, bZeroSSFullTransition_14] at hw
  have e1 : Spec.map (CommRingCat.ofHom prRa) ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫
      bZeroPRjP1 = Spec.map (CommRingCat.ofHom prMu) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u1) PRL14)) ≫ bZeroSSι .u1 := by
    simp only [bZeroPRjP1, ← Category.assoc, spec_map_comp_ofHom]
    rw [bZeroPRE1_comp, ← prMu_comp]
  have e2 : Spec.map (CommRingCat.ofHom prLamS) ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫
      bZeroPRjP4 = Spec.map (CommRingCat.ofHom prMu) ≫
        (Spec.map (CommRingCat.ofHom prTau.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing .u4) PRL41))) ≫
            bZeroSSι .u4 := by
    simp only [bZeroPRjP4, ← Category.assoc, spec_map_comp_ofHom]
    rw [bZeroPRE4_comp, ← bZeroPR_identityB]
  rw [e1, e2, hw]

/-- **Agreement on the cross intersection of the two R-side charts.** -/
theorem bZeroPR_hgR {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of PRRw))
    (b : Z ⟶ Spec (CommRingCat.of PRRs)) (h : a ≫ bZeroPRjRw = b ≫ bZeroPRjRs) :
    a ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫ bZeroPRjP1 =
      b ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫ bZeroPRjP4 := by
  have pb := bZeroRes_overlap_isPullback
  have hc : (a ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) PRRw))) ≫
      bZeroResι .w =
      (b ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .s) PRRs))) ≫
        bZeroResι .s := by
    simpa only [bZeroPRjRw, bZeroPRjRs, Category.assoc] using h
  set m := pb.lift _ _ hc
  have hm1 : m ≫ bZeroResInclW =
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) PRRw)) :=
    pb.lift_fst _ _ hc
  have hm2 : m ≫ bZeroResInclS =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .s) PRRs)) :=
    pb.lift_snd _ _ hc
  have pb2 := isPullback_specAwayMul (prHw : BZeroResChartRing .w) (bZeroResSlope .w)
  have hc2 : a ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) PRRw)) =
      m ≫ Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w))) :=
    hm1.symm
  set n := pb2.lift _ _ hc2
  have hn1 : n ≫ Spec.map (CommRingCat.ofHom prRa) = a := pb2.lift_fst _ _ hc2
  have hn2 : n ≫ Spec.map (CommRingCat.ofHom prRb) = m := pb2.lift_snd _ _ hc2
  have hb : b = n ≫ Spec.map (CommRingCat.ofHom prLamS) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap (BZeroResChartRing .s) PRRs))), ← hm2,
      ← hn2,
      bZeroResInclS_eq, Category.assoc, Category.assoc, spec_map_comp_ofHom, spec_map_comp_ofHom,
      prLamS_comp]
  rw [← hn1, hb]
  simp only [Category.assoc]
  rw [bZeroPR_M_identity]

/-! ## The two comparison morphisms -/

theorem bZeroPRToR_hg {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of PRU1))
    (b : Z ⟶ Spec (CommRingCat.of PRU4)) (h : a ≫ bZeroPRjP1 = b ≫ bZeroPRjP4) :
    a ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub =
      b ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub := by
  rw [← cancel_mono bZeroPRPreimageR.ι]
  simp only [Category.assoc, opensLift_ι]
  exact bZeroPR_hgP a b h

/-- **`P' ⟶ R'`**, glued from `bZeroPRE1`, `bZeroPRE4`. -/
def bZeroPRToR : BZeroPRWholeP ⟶ BZeroPRWholeR :=
  twoGlue bZeroPRPreimageP bZeroPRjP1 bZeroPRjP4 bZeroPRjP1_sub bZeroPRjP4_sub
    bZeroPRPreimageP_cover
    (Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
      opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub)
    (Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫
      opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub)
    bZeroPRToR_hg

theorem bZeroRToPR_hg {Z : Scheme} (a : Z ⟶ Spec (CommRingCat.of PRRw))
    (b : Z ⟶ Spec (CommRingCat.of PRRs)) (h : a ≫ bZeroPRjRw = b ≫ bZeroPRjRs) :
    a ≫ Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫
        opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub =
      b ≫ Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫
        opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub := by
  rw [← cancel_mono bZeroPRPreimageP.ι]
  simp only [Category.assoc, opensLift_ι]
  exact bZeroPR_hgR a b h

/-- **`R' ⟶ P'`**, glued from `bZeroPRE1⁻¹`, `bZeroPRE4⁻¹`. -/
def bZeroRToPR : BZeroPRWholeR ⟶ BZeroPRWholeP :=
  twoGlue bZeroPRPreimageR bZeroPRjRw bZeroPRjRs bZeroPRjRw_sub bZeroPRjRs_sub
    bZeroPRPreimageR_cover
    (Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫
      opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub)
    (Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫
      opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub)
    bZeroRToPR_hg

@[reassoc]
theorem bZeroPRToR_1 :
    opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub ≫ bZeroPRToR =
      Spec.map (CommRingCat.ofHom bZeroPRE1.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub :=
  opensLift_twoGlue₁ _ _ _ _ _ _ _ _ bZeroPRToR_hg

@[reassoc]
theorem bZeroPRToR_4 :
    opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub ≫ bZeroPRToR =
      Spec.map (CommRingCat.ofHom bZeroPRE4.symm.toRingHom) ≫
        opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub :=
  opensLift_twoGlue₂ _ _ _ _ _ _ _ _ bZeroPRToR_hg

@[reassoc]
theorem bZeroRToPR_w :
    opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub ≫ bZeroRToPR =
      Spec.map (CommRingCat.ofHom bZeroPRE1.toRingHom) ≫
        opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub :=
  opensLift_twoGlue₁ _ _ _ _ _ _ _ _ bZeroRToPR_hg

@[reassoc]
theorem bZeroRToPR_s :
    opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub ≫ bZeroRToPR =
      Spec.map (CommRingCat.ofHom bZeroPRE4.toRingHom) ≫
        opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub :=
  opensLift_twoGlue₂ _ _ _ _ _ _ _ _ bZeroRToPR_hg

theorem bZeroPRWholeP_hom_ext {T : Scheme} (a b : BZeroPRWholeP ⟶ T)
    (e₁ : opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub ≫ a =
      opensLift bZeroPRPreimageP bZeroPRjP1 bZeroPRjP1_sub ≫ b)
    (e₄ : opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub ≫ a =
      opensLift bZeroPRPreimageP bZeroPRjP4 bZeroPRjP4_sub ≫ b) : a = b :=
  twoGlue_hom_ext bZeroPRPreimageP bZeroPRjP1 bZeroPRjP4 bZeroPRjP1_sub bZeroPRjP4_sub
    bZeroPRPreimageP_cover a b e₁ e₄

theorem bZeroPRWholeR_hom_ext {T : Scheme} (a b : BZeroPRWholeR ⟶ T)
    (e₁ : opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub ≫ a =
      opensLift bZeroPRPreimageR bZeroPRjRw bZeroPRjRw_sub ≫ b)
    (e₄ : opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub ≫ a =
      opensLift bZeroPRPreimageR bZeroPRjRs bZeroPRjRs_sub ≫ b) : a = b :=
  twoGlue_hom_ext bZeroPRPreimageR bZeroPRjRw bZeroPRjRs bZeroPRjRw_sub bZeroPRjRs_sub
    bZeroPRPreimageR_cover a b e₁ e₄

/-- **PR3: the unconditional scheme isomorphism between the WHOLE resolved preimages.** -/
def bZeroPRIso : BZeroPRWholeP ≅ BZeroPRWholeR where
  hom := bZeroPRToR
  inv := bZeroRToPR
  hom_inv_id := bZeroPRWholeP_hom_ext _ _
    (by rw [bZeroPRToR_1_assoc, bZeroRToPR_w, ← Category.assoc, spec_map_ringEquiv_symm_comp,
      Category.id_comp, Category.comp_id])
    (by rw [bZeroPRToR_4_assoc, bZeroRToPR_s, ← Category.assoc, spec_map_ringEquiv_symm_comp,
      Category.id_comp, Category.comp_id])
  inv_hom_id := bZeroPRWholeR_hom_ext _ _
    (by rw [bZeroRToPR_w_assoc, bZeroPRToR_1, ← Category.assoc, spec_map_ringEquiv_comp_symm,
      Category.id_comp, Category.comp_id])
    (by rw [bZeroRToPR_s_assoc, bZeroPRToR_4, ← Category.assoc, spec_map_ringEquiv_comp_symm,
      Category.id_comp, Category.comp_id])

end
end E11Paper1.Chart4

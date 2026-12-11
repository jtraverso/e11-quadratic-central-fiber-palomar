module

public import E11Paper1.Chart4.PIteratedReesModification

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 5a (PRG3): the step-3 blow-up identification

Ring identities for the overlap embeddings, and `pirPhi3 : BZeroSSGlued32 ≅ PIRBlowup3`.

* `pirPhi3 : BZeroSSGlued32 ≅ PIRBlowup3`: the existing small resolution `U3 ∪ U2` of the conifold
  IS the genuine step-3 blow-up `Proj (Rees (A₂r, (a, v)))`.
* `spanIsoOfIso`: a generic isomorphism of two-piece gluings from isomorphisms of the pieces
  compatible with the overlap embeddings.
* `pirPhi321 : BZeroSSGlued321 ≅ PIRMod2` and `pirPhi : BZeroSecondSlopeResolved ≅ PIRMod`.
* Chartwise agreement with all four fixed embeddings `bZeroSSι c`, both directions; over `Spec S`
  in both directions; all 16 whole intersections of the fixed charts in `PIRMod` are the existing
  `BZeroSSFullOverlap` (actual pullback squares) with the existing transitions; the parameter maps,
  the original parameter and `t = s²` are preserved.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Ring identities for the overlap embeddings -/

theorem pirOv2_comp_L :
    pirOv2.toRingHom.comp pirMap3L =
      (algebraMap (BZeroSSChartRing .u2) (SSArmAway .u2)).comp pirEquiv2.toRingHom :=
  RingHom.ext pirOv2_L

theorem pirOv1_comp_L :
    pirOv1.toRingHom.comp pirMap2L =
      (algebraMap (BZeroSSChartRing .u1) (SSArmAway .u1)).comp pirEquiv1.toRingHom :=
  RingHom.ext pirOv1_L

theorem pirOv4_comp_R :
    pirOv4.toRingHom.comp pirMap1R =
      (algebraMap (BZeroSSChartRing .u4) (SSArmAway .u4)).comp pirEquiv4.toRingHom :=
  RingHom.ext pirOv4_R

theorem pirOv1_comp_θ1 :
    pirOv1.toRingHom.comp pirθ1 = (bZeroSSU3ToArm .u1).toRingHom.comp pirEquiv3.toRingHom :=
  RingHom.ext pirOv1_θ1

theorem pirOv4_comp_θ4 :
    pirOv4.toRingHom.comp pirθ4 = (bZeroSSU3ToArm .u4).toRingHom.comp pirEquiv3.toRingHom :=
  RingHom.ext pirOv4_θ4

theorem pir_ringEquiv_comp_symm {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
  RingHom.ext fun y => e.apply_symm_apply y

theorem pir_ringEquiv_symm_comp {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
  RingHom.ext fun y => e.symm_apply_apply y

theorem pirOv2_symm_L :
    pirMap3L.comp pirEquiv2.symm.toRingHom =
      pirOv2.symm.toRingHom.comp (algebraMap (BZeroSSChartRing .u2) (SSArmAway .u2)) := by
  calc pirMap3L.comp pirEquiv2.symm.toRingHom
        = (pirOv2.symm.toRingHom.comp pirOv2.toRingHom).comp
            (pirMap3L.comp pirEquiv2.symm.toRingHom) := by
          rw [pir_ringEquiv_symm_comp, RingHom.id_comp]
    _ = pirOv2.symm.toRingHom.comp ((pirOv2.toRingHom.comp pirMap3L).comp
            pirEquiv2.symm.toRingHom) := by simp only [RingHom.comp_assoc]
    _ = pirOv2.symm.toRingHom.comp (((algebraMap (BZeroSSChartRing .u2) (SSArmAway .u2)).comp
            pirEquiv2.toRingHom).comp pirEquiv2.symm.toRingHom) := by rw [pirOv2_comp_L]
    _ = _ := by rw [RingHom.comp_assoc, pir_ringEquiv_comp_symm, RingHom.comp_id]

theorem pirOv2_symm_R :
    pirMap3R.comp pirEquiv3.symm.toRingHom =
      pirOv2.symm.toRingHom.comp (bZeroSSU3ToArm .u2).toRingHom := by
  calc pirMap3R.comp pirEquiv3.symm.toRingHom
        = (pirOv2.symm.toRingHom.comp pirOv2.toRingHom).comp
            (pirMap3R.comp pirEquiv3.symm.toRingHom) := by
          rw [pir_ringEquiv_symm_comp, RingHom.id_comp]
    _ = pirOv2.symm.toRingHom.comp ((pirOv2.toRingHom.comp pirMap3R).comp
            pirEquiv3.symm.toRingHom) := by simp only [RingHom.comp_assoc]
    _ = pirOv2.symm.toRingHom.comp (((bZeroSSU3ToArm .u2).toRingHom.comp
            pirEquiv3.toRingHom).comp pirEquiv3.symm.toRingHom) := by rw [pirOv2_R_comp]
    _ = _ := by rw [RingHom.comp_assoc, pir_ringEquiv_comp_symm, RingHom.comp_id]

theorem pir3_glue : Spec.map (CommRingCat.ofHom pirMap3L) ≫ pirι3a =
    Spec.map (CommRingCat.ofHom pirMap3R) ≫ pirι3v := by
  exact (reesAwayMapL_awayι pirA2 pirV pirA_mem3 pirV_mem3).trans
    (reesAwayMapR_awayι pirA2 pirV pirA_mem3 pirV_mem3).symm

/-! ## Step A: the small resolution `U3 ∪ U2` IS the genuine step-3 blow-up -/

/-- The fixed charts `U3`, `U2` embedded in `PIRBlowup3` through `D₊(vT)`, `D₊(aT)`. -/
def pirChart3 : BZeroSSChartScheme .u3 ⟶ PIRBlowup3 :=
  Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom) ≫ pirι3v
def pirChart2 : BZeroSSChartScheme .u2 ⟶ PIRBlowup3 :=
  Spec.map (CommRingCat.ofHom pirEquiv2.toRingHom) ≫ pirι3a

theorem pirChart32_compat : bZeroSSInclU3 .u2 ≫ pirChart3 = bZeroSSInclArm .u2 ≫ pirChart2 := by
  have h3 : bZeroSSInclU3 .u2 ≫ Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom) =
      Spec.map (CommRingCat.ofHom pirOv2.toRingHom) ≫ Spec.map (CommRingCat.ofHom pirMap3R) := by
    rw [bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, pirOv2_R_comp]
  have h2 : bZeroSSInclArm .u2 ≫ Spec.map (CommRingCat.ofHom pirEquiv2.toRingHom) =
      Spec.map (CommRingCat.ofHom pirOv2.toRingHom) ≫ Spec.map (CommRingCat.ofHom pirMap3L) := by
    rw [bZeroSSInclArm, spec_map_comp_ofHom, spec_map_comp_ofHom, pirOv2_comp_L]
  rw [pirChart3, pirChart2, ← Category.assoc, h3, ← Category.assoc, h2, Category.assoc,
    Category.assoc, pir3_glue]

def pirPhi3Hom : BZeroSSGlued32 ⟶ PIRBlowup3 :=
  spanDesc (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) pirChart3 pirChart2 pirChart32_compat

def pirInvChart2 : Spec (CommRingCat.of PIR3a) ⟶ BZeroSSGlued32 :=
  Spec.map (CommRingCat.ofHom pirEquiv2.symm.toRingHom) ≫
    spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)
def pirInvChart3 : Spec (CommRingCat.of PIR3v) ⟶ BZeroSSGlued32 :=
  Spec.map (CommRingCat.ofHom pirEquiv3.symm.toRingHom) ≫
    spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)

theorem pirInvChart_compat :
    Spec.map (CommRingCat.ofHom pirMap3L) ≫ pirInvChart2 =
      Spec.map (CommRingCat.ofHom pirMap3R) ≫ pirInvChart3 := by
  have hL : Spec.map (CommRingCat.ofHom pirMap3L) ≫
      Spec.map (CommRingCat.ofHom pirEquiv2.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom pirOv2.symm.toRingHom) ≫ bZeroSSInclArm .u2 := by
    rw [bZeroSSInclArm, spec_map_comp_ofHom, spec_map_comp_ofHom, pirOv2_symm_L]
  have hR : Spec.map (CommRingCat.ofHom pirMap3R) ≫
      Spec.map (CommRingCat.ofHom pirEquiv3.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom pirOv2.symm.toRingHom) ≫ bZeroSSInclU3 .u2 := by
    rw [bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, pirOv2_symm_R]
  rw [pirInvChart2, pirInvChart3, ← Category.assoc, ← Category.assoc, hL, hR, Category.assoc,
    Category.assoc, span_glue_condition]

def pirPhi3Inv : PIRBlowup3 ⟶ BZeroSSGlued32 :=
  reesGlueMorphisms pirI3_eq_av pirA_mem3 pirV_mem3 pirInvChart2 pirInvChart3 pirInvChart_compat

theorem pirι3a_phi3Inv : pirι3a ≫ pirPhi3Inv = pirInvChart2 :=
  reesAwayι_glueMorphisms_f _ _ _ _ _ _

theorem pirι3v_phi3Inv : pirι3v ≫ pirPhi3Inv = pirInvChart3 :=
  reesAwayι_glueMorphisms_g _ _ _ _ _ _

/-- **The existing small resolution of the conifold IS the genuine step-3 Rees blow-up.** -/
def pirPhi3 : BZeroSSGlued32 ≅ PIRBlowup3 where
  hom := pirPhi3Hom
  inv := pirPhi3Inv
  hom_inv_id := by
    apply span_hom_ext (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2)
    · rw [pirPhi3Hom, spanι₁_desc_assoc, pirChart3, Category.assoc, pirι3v_phi3Inv, pirInvChart3,
        ← Category.assoc, spec_map_comp_eq_id _ _ (pir_ringEquiv_comp_symm pirEquiv3),
        Category.id_comp, Category.comp_id]
    · rw [pirPhi3Hom, spanι₂_desc_assoc, pirChart2, Category.assoc, pirι3a_phi3Inv, pirInvChart2,
        ← Category.assoc, spec_map_comp_eq_id _ _ (pir_ringEquiv_comp_symm pirEquiv2),
        Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply rees_hom_ext pirI3_eq_av pirA_mem3 pirV_mem3
    · erw [← Category.assoc, pirι3a_phi3Inv, pirInvChart2, Category.assoc, pirPhi3Hom,
        spanι₂_desc, pirChart2, ← Category.assoc,
        spec_map_comp_eq_id _ _ (pir_ringEquiv_symm_comp pirEquiv2)]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · erw [← Category.assoc, pirι3v_phi3Inv, pirInvChart3, Category.assoc, pirPhi3Hom,
        spanι₁_desc, pirChart3, ← Category.assoc,
        spec_map_comp_eq_id _ _ (pir_ringEquiv_symm_comp pirEquiv3)]
      exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem pirPhi3_ι₁ : spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫ pirPhi3.hom = pirChart3 :=
  spanι₁_desc _ _ _ _ pirChart32_compat

theorem pirPhi3_ι₂ : spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫ pirPhi3.hom = pirChart2 :=
  spanι₂_desc _ _ _ _ pirChart32_compat

end
end E11Paper1.Chart4

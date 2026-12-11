module

public import E11Paper1.Chart4.BZeroReesBlowupCharts

@[expose] public section

/-!
# R-REES-GEOMETRIC-IDENTIFICATION, part 3 (RG3): the overlap and the isomorphism
`Φ : BZeroThirdSlopeResolved ≅ Proj (Rees I)` over `Spec S`

* The ENTIRE intersection `D₊(wT) ∩ D₊(sT) = D₊(wT·sT)` of the two standard opens is the actual
  pullback of the two standard immersions; mathlib identifies it with `Spec A_(wT·sT)`.  We
  identify `A_(wT·sT)` with the EXISTING overlap ring `R_w[1/r] = BZeroResOverlap .w`
  (`bZeroReesOverlapEquiv`), such that the two transitions become the EXISTING maps:
  `A_(wT) → A_(wT·sT)` is `R_w → R_w[1/r]` (`bZeroReesOverlapEquiv_awayMapL`) and
  `A_(sT) → A_(wT·sT)` is `bZeroResStoW` (`bZeroReesOverlapEquiv_awayMapR`), i.e. the reciprocal
  transition built into the existing `bZeroResOverlapEquiv`
  (`bZeroReesOverlapEquiv_awayMapR_reciprocal`).  At scheme level, the actual pullback is
  isomorphic to `BZeroResOverlapScheme` with the two projections becoming `bZeroResInclW/S`
  (`bZeroReesOverlapIso_fst`, `bZeroReesOverlapIso_snd`).
* `bZeroReesPhi : BZeroThirdSlopeResolved ≅ BZeroReesBlowup`, glued from the two chart
  identifications, with `Φ.hom ≫ bZeroReesBlowupMap = bZeroResToSubst` and the inverse
  commutation, chartwise agreement with both fixed embeddings, and compatibility with the
  original parameter maps (via `bZeroResToQuadChart` and `bZeroThirdSlopeSubstEquiv`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-- The transition `A_(wT) → A_(wT·sT)`. -/
abbrev bZeroReesAwayMapL : BZeroReesAwayW →+* BZeroReesAwayWS :=
  reesAwayMapL bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem

/-- The transition `A_(sT) → A_(wT·sT)`. -/
abbrev bZeroReesAwayMapR : BZeroReesAwayS →+* BZeroReesAwayWS :=
  reesAwayMapR bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem

theorem bZeroReesLocElem_eq :
    Away.isLocalizationElem (reesT_mem bZeroSubstW bZeroReesW_mem)
      (reesT_mem bZeroSubstS bZeroReesS_mem) =
      reesRatio bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem := by
  apply val_injective
  simp only [Away.val_mk, pow_one]

/-- `bZeroReesEquivW` repackaged from its two ring maps (for the localization API). -/
def bZeroReesEquivW' :=
  RingEquiv.ofRingHom bZeroReesHomW bZeroReesInvW bZeroReesHomW_comp_inv bZeroReesInvW_comp_hom

theorem bZeroReesEquivW'_apply (x : BZeroReesAwayW) : bZeroReesEquivW' x = bZeroReesHomW x := rfl

theorem bZeroReesOverlap_powers :
    Submonoid.map bZeroReesEquivW'.toMonoidHom
      (Submonoid.powers (Away.isLocalizationElem (reesT_mem bZeroSubstW bZeroReesW_mem)
        (reesT_mem bZeroSubstS bZeroReesS_mem))) = Submonoid.powers (bZeroResSlope .w) := by
  refine (Submonoid.map_powers _ _).trans ?_
  change Submonoid.powers (bZeroReesHomW _) = _
  rw [bZeroReesLocElem_eq, bZeroReesHomW_apply, bZeroReesEquivW_ratio]

/-- The overlap identification as a ring isomorphism, built by `IsLocalization` from
`A_(wT·sT) = A_(wT)[(wT/sT)⁻¹]` (mathlib's `Away.isLocalization_mul`) and
`R_w[1/r]`, using `sT/wT ↦ r`. -/
def bZeroReesOverlapEquiv :=
  letI := bZeroReesAwayMapL.toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem bZeroSubstW bZeroReesW_mem)
    (reesT_mem bZeroSubstS bZeroReesS_mem) (rfl : bZeroReesWT * bZeroReesST = _) one_ne_zero
  IsLocalization.ringEquivOfRingEquiv BZeroReesAwayWS (BZeroResOverlap .w) bZeroReesEquivW'
    bZeroReesOverlap_powers

/-- **The overlap identification** `A_(wT·sT) → R_w[1/r]` (the existing `BZeroResOverlap .w`)
and its inverse. -/
def bZeroReesOvHom : BZeroReesAwayWS →+* BZeroResOverlap .w := bZeroReesOverlapEquiv.toRingHom
def bZeroReesOvInv : BZeroResOverlap .w →+* BZeroReesAwayWS := bZeroReesOverlapEquiv.symm.toRingHom

theorem bZeroReesOvHom_comp_inv : bZeroReesOvHom.comp bZeroReesOvInv = RingHom.id _ :=
  RingHom.ext fun y => bZeroReesOverlapEquiv.apply_symm_apply y

theorem bZeroReesOvInv_comp_hom : bZeroReesOvInv.comp bZeroReesOvHom = RingHom.id _ :=
  RingHom.ext fun y => bZeroReesOverlapEquiv.symm_apply_apply y

theorem bZeroReesOvHom_injective : Function.Injective bZeroReesOvHom :=
  bZeroReesOverlapEquiv.injective

theorem bZeroReesOvHom_ovInv (y : BZeroResOverlap .w) : bZeroReesOvHom (bZeroReesOvInv y) = y :=
  bZeroReesOverlapEquiv.apply_symm_apply y

/-- **Transition from the `w` chart**: `A_(wT) → A_(wT·sT)` is the existing `R_w → R_w[1/r]`. -/
theorem bZeroReesOvHom_awayMapL (x : BZeroReesAwayW) :
    bZeroReesOvHom (bZeroReesAwayMapL x) = algebraMap _ _ (bZeroReesHomW x) := by
  letI := bZeroReesAwayMapL.toAlgebra
  haveI := Away.isLocalization_mul (reesT_mem bZeroSubstW bZeroReesW_mem)
    (reesT_mem bZeroSubstS bZeroReesS_mem) (rfl : bZeroReesWT * bZeroReesST = _) one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq bZeroReesOverlap_powers x

theorem bZeroReesOvHom_awayMapL_comp :
    bZeroReesOvHom.comp bZeroReesAwayMapL =
      (algebraMap (BZeroResChartRing .w) (BZeroResOverlap .w)).comp bZeroReesHomW :=
  RingHom.ext bZeroReesOvHom_awayMapL

theorem bZeroReesOvHom_fromZero (c : BZeroReesGrade 0) :
    bZeroReesOvHom (fromZeroRingHom BZeroReesGrade _ c) =
      algebraMap _ (BZeroResOverlap .w)
        (bZeroResFromSubst .w ((((c : reesAlgebra bZeroReesIdeal)) : Polynomial _).coeff 0)) := by
  rw [← awayMap_fromZeroRingHom BZeroReesGrade (reesT_mem bZeroSubstS bZeroReesS_mem)
    (rfl : bZeroReesWT * bZeroReesST = _) c, bZeroReesOvHom_awayMapL]
  exact congrArg _ (bZeroReesEquivW_algebraMap c)

/-- **Transition from the `s` chart**: `A_(sT) → A_(wT·sT)` is the existing `bZeroResStoW`. -/
theorem bZeroReesOvHom_awayMapR_comp :
    bZeroReesOvHom.comp bZeroReesAwayMapR =
      bZeroResStoW.toRingHom.comp bZeroReesHomS := by
  apply away_ringHom_ext_of_two (reesT_mem bZeroSubstS bZeroReesS_mem)
    (reesT_mem bZeroSubstW bZeroReesW_mem)
    (rees_adjoin_eq_top bZeroReesIdeal_eq_sw bZeroReesS_mem bZeroReesW_mem)
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq,
      awayMap_fromZeroRingHom, bZeroReesOvHom_fromZero, ← HomogeneousLocalization.algebraMap_eq,
      bZeroReesHomS_apply]
    erw [bZeroReesEquivS_algebraMap]
    exact RingHom.congr_fun bZeroResOverlap_compat _
  · have hprod := awayMap_mk_mul_awayMap_mk (reesT_mem bZeroSubstW bZeroReesW_mem)
      (reesT_mem bZeroSubstS bZeroReesS_mem)
    have h1 := congrArg bZeroReesOvHom hprod
    rw [map_mul, map_one] at h1
    change bZeroReesOvHom (bZeroReesAwayMapL
      (reesRatio bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem)) *
      bZeroReesOvHom (bZeroReesAwayMapR
      (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem)) = 1 at h1
    rw [bZeroReesOvHom_awayMapL, bZeroReesHomW_apply, bZeroReesEquivW_ratio] at h1
    change bZeroReesOvHom (bZeroReesAwayMapR
      (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem)) =
      bZeroResStoW (bZeroReesHomS
      (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem))
    rw [bZeroReesHomS_apply, bZeroReesEquivS_ratio, bZeroResStoW_X]
    have h2 := resLoc_mul_inv .w
    change _ = resLocInv .w
    linear_combination (resLocInv .w) * h1 -
      bZeroReesOvHom (bZeroReesAwayMapR
        (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem)) * h2

theorem bZeroReesOvHom_awayMapR (x : BZeroReesAwayS) :
    bZeroReesOvHom (bZeroReesAwayMapR x) = bZeroResStoW (bZeroReesHomS x) :=
  RingHom.congr_fun bZeroReesOvHom_awayMapR_comp x

/-- **The reciprocal transition is the EXISTING `bZeroResOverlapEquiv`**: composing the overlap
identification with `bZeroResOverlapEquiv : R_w[1/r] ≃ R_s[1/v]`, the transition from the `s`
chart becomes the localization map `R_s → R_s[1/v]`. -/
theorem bZeroReesOvHom_awayMapR_reciprocal (x : BZeroReesAwayS) :
    bZeroResOverlapEquiv (bZeroReesOvHom (bZeroReesAwayMapR x)) =
      algebraMap _ (BZeroResOverlap .s) (bZeroReesHomS x) := by
  rw [bZeroReesOvHom_awayMapR, ← bZeroResOverlapEquiv_symm_algebraMap,
    RingEquiv.apply_symm_apply]

/-- The slope coordinates on the overlap: `sT/wT ↦ r`, `wT/sT ↦ 1/r`. -/
theorem bZeroReesOvHom_ratios :
    bZeroReesOvHom (bZeroReesAwayMapL
      (reesRatio bZeroSubstW bZeroSubstS bZeroReesW_mem bZeroReesS_mem)) = resLocX .w 3 ∧
    bZeroReesOvHom (bZeroReesAwayMapR
      (reesRatio bZeroSubstS bZeroSubstW bZeroReesS_mem bZeroReesW_mem)) = resLocInv .w := by
  constructor
  · rw [bZeroReesOvHom_awayMapL, bZeroReesHomW_apply, bZeroReesEquivW_ratio]
  · rw [bZeroReesOvHom_awayMapR, bZeroReesHomS_apply, bZeroReesEquivS_ratio, bZeroResStoW_X]; rfl

theorem bZeroReesAwayMapL_comp_inv :
    bZeroReesAwayMapL.comp bZeroReesInvW =
      bZeroReesOvInv.comp (algebraMap _ (BZeroResOverlap .w)) := by
  refine RingHom.ext fun y => bZeroReesOvHom_injective ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, bZeroReesOvHom_ovInv, bZeroReesOvHom_awayMapL,
    ← RingHom.comp_apply bZeroReesHomW, bZeroReesHomW_comp_inv, RingHom.id_apply]

theorem bZeroReesAwayMapR_comp_inv :
    bZeroReesAwayMapR.comp bZeroReesInvS = bZeroReesOvInv.comp bZeroResStoW.toRingHom := by
  refine RingHom.ext fun y => bZeroReesOvHom_injective ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, bZeroReesOvHom_ovInv, bZeroReesOvHom_awayMapR,
    ← RingHom.comp_apply bZeroReesHomS, bZeroReesHomS_comp_inv, RingHom.id_apply]
  rfl

theorem bZeroReesOvInv_algebraMap_comp :
    bZeroReesOvInv.comp ((algebraMap _ (BZeroResOverlap .w)).comp bZeroReesHomW) =
      bZeroReesAwayMapL := by
  refine RingHom.ext fun x => bZeroReesOvHom_injective ?_
  rw [RingHom.comp_apply, bZeroReesOvHom_ovInv, bZeroReesOvHom_awayMapL]
  rfl

theorem bZeroReesOvInv_stoW_comp :
    bZeroReesOvInv.comp (bZeroResStoW.toRingHom.comp bZeroReesHomS) = bZeroReesAwayMapR := by
  refine RingHom.ext fun x => bZeroReesOvHom_injective ?_
  rw [RingHom.comp_apply, bZeroReesOvHom_ovInv, bZeroReesOvHom_awayMapR]
  rfl

/-! ## The intersection at scheme level -/

instance bZeroReesOverlapEquiv_isIso :
    IsIso (Spec.map (CommRingCat.ofHom bZeroReesOvInv)) :=
  isIso_spec_of_inverse _ _ bZeroReesOvInv_comp_hom bZeroReesOvHom_comp_inv

/-- **The ENTIRE intersection**: the actual pullback of the two standard immersions of `Proj` is
isomorphic to the existing overlap scheme `Spec R_w[1/r]`. -/
def bZeroReesOverlapIso :
    pullback bZeroReesAwayιW bZeroReesAwayιS ≅ BZeroResOverlapScheme :=
  Proj.pullbackAwayιIso BZeroReesGrade (reesT_mem bZeroSubstW bZeroReesW_mem) Nat.one_pos
      (reesT_mem bZeroSubstS bZeroReesS_mem) Nat.one_pos rfl ≪≫
    asIso (Spec.map (CommRingCat.ofHom bZeroReesOvInv))

/-- Under the overlap identification the first projection is the existing `bZeroResInclW`. -/
theorem bZeroReesOverlapIso_fst :
    (bZeroReesOverlapIso.hom ≫ bZeroResInclW) ≫ bZeroReesChartIsoW.hom =
      pullback.fst bZeroReesAwayιW bZeroReesAwayιS := by
  have h : Spec.map (CommRingCat.ofHom bZeroReesOvInv) ≫ bZeroResInclW ≫
      Spec.map (CommRingCat.ofHom bZeroReesHomW) =
      Spec.map (CommRingCat.ofHom bZeroReesAwayMapL) := by
    rw [bZeroResInclW, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesOvInv_algebraMap_comp]
  change (((Proj.pullbackAwayιIso BZeroReesGrade
      (reesT_mem bZeroSubstW bZeroReesW_mem) Nat.one_pos
      (reesT_mem bZeroSubstS bZeroReesS_mem) Nat.one_pos rfl).hom ≫
      Spec.map (CommRingCat.ofHom bZeroReesOvInv)) ≫ bZeroResInclW) ≫
      Spec.map (CommRingCat.ofHom bZeroReesHomW) = _
  erw [Category.assoc, Category.assoc, h]
  exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left _ _ _ _ _ _

/-- Under the overlap identification the second projection is the existing `bZeroResInclS`. -/
theorem bZeroReesOverlapIso_snd :
    (bZeroReesOverlapIso.hom ≫ bZeroResInclS) ≫ bZeroReesChartIsoS.hom =
      pullback.snd bZeroReesAwayιW bZeroReesAwayιS := by
  have h : Spec.map (CommRingCat.ofHom bZeroReesOvInv) ≫ bZeroResInclS ≫
      Spec.map (CommRingCat.ofHom bZeroReesHomS) =
      Spec.map (CommRingCat.ofHom bZeroReesAwayMapR) := by
    rw [bZeroResInclS_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesOvInv_stoW_comp]
  change (((Proj.pullbackAwayιIso BZeroReesGrade
      (reesT_mem bZeroSubstW bZeroReesW_mem) Nat.one_pos
      (reesT_mem bZeroSubstS bZeroReesS_mem) Nat.one_pos rfl).hom ≫
      Spec.map (CommRingCat.ofHom bZeroReesOvInv)) ≫ bZeroResInclS) ≫
      Spec.map (CommRingCat.ofHom bZeroReesHomS) = _
  erw [Category.assoc, Category.assoc, h]
  exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right _ _ _ _ _ _

/-- The intersection of the two standard opens is exactly `D₊(wT·sT)`. -/
theorem bZeroRees_basicOpen_inter :
    Proj.basicOpen BZeroReesGrade bZeroReesWT ⊓ Proj.basicOpen BZeroReesGrade bZeroReesST =
      Proj.basicOpen BZeroReesGrade (bZeroReesWT * bZeroReesST) :=
  rees_basicOpen_inter _ _ _ _

/-! ## The isomorphism `Φ` -/

theorem bZeroReesChartW_inclW :
    bZeroResInclW ≫ bZeroReesChartW =
      Spec.map (CommRingCat.ofHom bZeroReesOvHom) ≫
        Spec.map (CommRingCat.ofHom bZeroReesAwayMapL) ≫ bZeroReesAwayιW := by
  have h : bZeroResInclW ≫ Spec.map (CommRingCat.ofHom bZeroReesHomW) =
      Spec.map (CommRingCat.ofHom bZeroReesOvHom) ≫
        Spec.map (CommRingCat.ofHom bZeroReesAwayMapL) := by
    rw [bZeroResInclW, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesOvHom_awayMapL_comp]
  rw [bZeroReesChartW, ← Category.assoc, h, Category.assoc]

theorem bZeroReesChartS_inclS :
    bZeroResInclS ≫ bZeroReesChartS =
      Spec.map (CommRingCat.ofHom bZeroReesOvHom) ≫
        Spec.map (CommRingCat.ofHom bZeroReesAwayMapR) ≫ bZeroReesAwayιS := by
  have h : bZeroResInclS ≫ Spec.map (CommRingCat.ofHom bZeroReesHomS) =
      Spec.map (CommRingCat.ofHom bZeroReesOvHom) ≫
        Spec.map (CommRingCat.ofHom bZeroReesAwayMapR) := by
    rw [bZeroResInclS_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesOvHom_awayMapR_comp]
  rw [bZeroReesChartS, ← Category.assoc, h, Category.assoc]

/-- Overlap compatibility of the two chart embeddings into `Proj`. -/
theorem bZeroReesChart_compat :
    bZeroResInclW ≫ bZeroReesChartW = bZeroResInclS ≫ bZeroReesChartS := by
  rw [bZeroReesChartW_inclW, bZeroReesChartS_inclS]
  congr 1
  exact (reesAwayMapL_awayι _ _ _ _).trans (reesAwayMapR_awayι _ _ _ _).symm

/-- `Φ.hom`: glued from the two chart identifications. -/
def bZeroReesPhiHom : BZeroThirdSlopeResolved ⟶ BZeroReesBlowup :=
  spanDesc bZeroResInclW bZeroResInclS bZeroReesChartW bZeroReesChartS bZeroReesChart_compat

/-- The inverse chart maps `Spec A_(wT) → Spec R_w → Resolved`. -/
def bZeroReesInvChartW : Spec (CommRingCat.of BZeroReesAwayW) ⟶ BZeroThirdSlopeResolved :=
  Spec.map (CommRingCat.ofHom bZeroReesInvW) ≫ bZeroResι .w

def bZeroReesInvChartS : Spec (CommRingCat.of BZeroReesAwayS) ⟶ BZeroThirdSlopeResolved :=
  Spec.map (CommRingCat.ofHom bZeroReesInvS) ≫ bZeroResι .s

theorem bZeroReesInvChart_compat :
    Spec.map (CommRingCat.ofHom bZeroReesAwayMapL) ≫ bZeroReesInvChartW =
      Spec.map (CommRingCat.ofHom bZeroReesAwayMapR) ≫ bZeroReesInvChartS := by
  have hL : Spec.map (CommRingCat.ofHom bZeroReesAwayMapL) ≫
      Spec.map (CommRingCat.ofHom bZeroReesInvW) =
      Spec.map (CommRingCat.ofHom bZeroReesOvInv) ≫ bZeroResInclW := by
    rw [bZeroResInclW, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesAwayMapL_comp_inv]
  have hR : Spec.map (CommRingCat.ofHom bZeroReesAwayMapR) ≫
      Spec.map (CommRingCat.ofHom bZeroReesInvS) =
      Spec.map (CommRingCat.ofHom bZeroReesOvInv) ≫ bZeroResInclS := by
    rw [bZeroResInclS_eq, spec_map_comp_ofHom, spec_map_comp_ofHom, bZeroReesAwayMapR_comp_inv]
  rw [bZeroReesInvChartW, bZeroReesInvChartS, ← Category.assoc, ← Category.assoc, hL, hR,
    Category.assoc, Category.assoc, bZeroRes_overlap_isPullback.w]

/-- `Φ.inv`: glued over the actual two-chart cover of `Proj`. -/
def bZeroReesPhiInv : BZeroReesBlowup ⟶ BZeroThirdSlopeResolved :=
  reesGlueMorphisms bZeroReesIdeal_eq_ws bZeroReesW_mem bZeroReesS_mem bZeroReesInvChartW
    bZeroReesInvChartS bZeroReesInvChart_compat

theorem bZeroResι_w_phiHom : bZeroResι .w ≫ bZeroReesPhiHom = bZeroReesChartW :=
  spanι₁_desc _ _ _ _ _

theorem bZeroResι_s_phiHom : bZeroResι .s ≫ bZeroReesPhiHom = bZeroReesChartS :=
  spanι₂_desc _ _ _ _ _

theorem bZeroReesAwayιW_phiInv : bZeroReesAwayιW ≫ bZeroReesPhiInv = bZeroReesInvChartW :=
  reesAwayι_glueMorphisms_f _ _ _ _ _ _

theorem bZeroReesAwayιS_phiInv : bZeroReesAwayιS ≫ bZeroReesPhiInv = bZeroReesInvChartS :=
  reesAwayι_glueMorphisms_g _ _ _ _ _ _

theorem bZeroReesPhi_hom_inv : bZeroReesPhiHom ≫ bZeroReesPhiInv = 𝟙 _ := by
  apply span_hom_ext bZeroResInclW bZeroResInclS
  · change bZeroResι .w ≫ _ = bZeroResι .w ≫ _
    rw [← Category.assoc, bZeroResι_w_phiHom, bZeroReesChartW, Category.assoc,
      bZeroReesAwayιW_phiInv, bZeroReesInvChartW, ← Category.assoc,
      spec_map_comp_eq_id _ _ bZeroReesHomW_comp_inv, Category.id_comp, Category.comp_id]
  · change bZeroResι .s ≫ _ = bZeroResι .s ≫ _
    rw [← Category.assoc, bZeroResι_s_phiHom, bZeroReesChartS, Category.assoc,
      bZeroReesAwayιS_phiInv, bZeroReesInvChartS, ← Category.assoc,
      spec_map_comp_eq_id _ _ bZeroReesHomS_comp_inv, Category.id_comp, Category.comp_id]

theorem bZeroReesPhi_inv_hom : bZeroReesPhiInv ≫ bZeroReesPhiHom = 𝟙 _ := by
  apply rees_hom_ext bZeroReesIdeal_eq_ws bZeroReesW_mem bZeroReesS_mem
  · rw [← Category.assoc, bZeroReesAwayιW_phiInv, bZeroReesInvChartW, Category.assoc,
      bZeroResι_w_phiHom, bZeroReesChartW, ← Category.assoc,
      spec_map_comp_eq_id _ _ bZeroReesInvW_comp_hom, Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, bZeroReesAwayιS_phiInv, bZeroReesInvChartS, Category.assoc,
      bZeroResι_s_phiHom, bZeroReesChartS, ← Category.assoc,
      spec_map_comp_eq_id _ _ bZeroReesInvS_comp_hom, Category.id_comp, Category.comp_id]

/-- **RG3: the concrete isomorphism** `Φ : BZeroThirdSlopeResolved ≅ Proj (Rees (w, s))`. -/
def bZeroReesPhi : BZeroThirdSlopeResolved ≅ BZeroReesBlowup where
  hom := bZeroReesPhiHom
  inv := bZeroReesPhiInv
  hom_inv_id := bZeroReesPhi_hom_inv
  inv_hom_id := bZeroReesPhi_inv_hom

/-- **`Φ` is over `Spec S`**: `Φ.hom ≫ reesBlowupMap = bZeroResToSubst`. -/
theorem bZeroReesPhi_over : bZeroReesPhi.hom ≫ bZeroReesBlowupMap = bZeroResToSubst := by
  apply span_hom_ext bZeroResInclW bZeroResInclS
  · change bZeroResι .w ≫ _ = bZeroResι .w ≫ _
    rw [← Category.assoc]
    change (bZeroResι .w ≫ bZeroReesPhiHom) ≫ _ = _
    rw [bZeroResι_w_phiHom, bZeroReesChartW_over]
    exact (spanι₁_desc _ _ _ _ _).symm
  · change bZeroResι .s ≫ _ = bZeroResι .s ≫ _
    rw [← Category.assoc]
    change (bZeroResι .s ≫ bZeroReesPhiHom) ≫ _ = _
    rw [bZeroResι_s_phiHom, bZeroReesChartS_over]
    exact (spanι₂_desc _ _ _ _ _).symm

/-- **Inverse commutation**: `Φ.inv ≫ bZeroResToSubst = reesBlowupMap`. -/
theorem bZeroReesPhi_inv_over : bZeroReesPhi.inv ≫ bZeroResToSubst = bZeroReesBlowupMap := by
  rw [← bZeroReesPhi_over, Iso.inv_hom_id_assoc]

/-- **Chartwise agreement with both fixed embeddings.** -/
theorem bZeroReesPhi_charts :
    bZeroResι .w ≫ bZeroReesPhi.hom = bZeroReesChartIsoW.hom ≫ bZeroReesAwayιW ∧
    bZeroResι .s ≫ bZeroReesPhi.hom = bZeroReesChartIsoS.hom ≫ bZeroReesAwayιS ∧
    bZeroReesAwayιW ≫ bZeroReesPhi.inv = bZeroReesChartIsoW.inv ≫ bZeroResι .w ∧
    bZeroReesAwayιS ≫ bZeroReesPhi.inv = bZeroReesChartIsoS.inv ≫ bZeroResι .s := by
  refine ⟨bZeroResι_w_phiHom, bZeroResι_s_phiHom, ?_, ?_⟩
  · rw [show bZeroReesPhi.inv = bZeroReesPhiInv from rfl, bZeroReesAwayιW_phiInv,
      bZeroReesInvChartW]
    congr 1
    rw [← cancel_epi bZeroReesChartIsoW.hom, Iso.hom_inv_id]
    exact spec_map_comp_eq_id _ _ bZeroReesHomW_comp_inv
  · rw [show bZeroReesPhi.inv = bZeroReesPhiInv from rfl, bZeroReesAwayιS_phiInv,
      bZeroReesInvChartS]
    congr 1
    rw [← cancel_epi bZeroReesChartIsoS.hom, Iso.hom_inv_id]
    exact spec_map_comp_eq_id _ _ bZeroReesHomS_comp_inv

/-! ## The original parameter maps -/

/-- `Proj (Rees I) → Spec S ≅ BZeroChart1QuadChart .thirdSlope` via `bZeroThirdSlopeSubstEquiv`. -/
def bZeroReesToQuadChart : BZeroReesBlowup ⟶ BZeroChart1QuadChart .thirdSlope :=
  bZeroReesBlowupMap ≫
    Spec.map (CommRingCat.ofHom bZeroThirdSlopeSubstEquiv.toRingEquiv.toRingHom)

def bZeroReesToQuadFamily : BZeroReesBlowup ⟶ BZeroChart1QuadraticFamily :=
  bZeroReesToQuadChart ≫ bZeroChart1QuadChartι .thirdSlope

def bZeroReesToGlobal : BZeroReesBlowup ⟶ OriginalPencilGlobalFamily :=
  bZeroReesToQuadFamily ≫ bZeroChart1QuadToGlobal

/-- The new parameter `s` on `Proj`. -/
def bZeroReesParameter : BZeroReesBlowup ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroReesToQuadFamily ≫ bZeroChart1QuadParameter

/-- The full ORIGINAL parameter `t` on `Proj`. -/
def bZeroReesOriginalParameter : BZeroReesBlowup ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  bZeroReesToQuadFamily ≫ bZeroChart1QuadOriginalParameter

theorem bZeroReesPhi_toQuadChart : bZeroReesPhi.hom ≫ bZeroReesToQuadChart = bZeroResToQuadChart := by
  rw [bZeroReesToQuadChart, ← Category.assoc, bZeroReesPhi_over]; rfl

theorem bZeroReesPhi_toQuadFamily :
    bZeroReesPhi.hom ≫ bZeroReesToQuadFamily = bZeroResToQuadFamily := by
  rw [bZeroReesToQuadFamily, ← Category.assoc, bZeroReesPhi_toQuadChart]; rfl

theorem bZeroReesPhi_toGlobal : bZeroReesPhi.hom ≫ bZeroReesToGlobal = bZeroResToGlobal := by
  rw [bZeroReesToGlobal, ← Category.assoc, bZeroReesPhi_toQuadFamily]; rfl

theorem bZeroReesPhi_parameter : bZeroReesPhi.hom ≫ bZeroReesParameter = bZeroResParameter := by
  rw [bZeroReesParameter, ← Category.assoc, bZeroReesPhi_toQuadFamily]; rfl

theorem bZeroReesPhi_originalParameter :
    bZeroReesPhi.hom ≫ bZeroReesOriginalParameter = bZeroResOriginalParameter := by
  rw [bZeroReesOriginalParameter, ← Category.assoc, bZeroReesPhi_toQuadFamily]; rfl

theorem bZeroReesPhi_inv_originalParameter :
    bZeroReesPhi.inv ≫ bZeroResOriginalParameter = bZeroReesOriginalParameter := by
  rw [← bZeroReesPhi_originalParameter, Iso.inv_hom_id_assoc]

theorem bZeroReesPhi_inv_parameter :
    bZeroReesPhi.inv ≫ bZeroResParameter = bZeroReesParameter := by
  rw [← bZeroReesPhi_parameter, Iso.inv_hom_id_assoc]

theorem bZeroReesPhi_inv_toQuadChart :
    bZeroReesPhi.inv ≫ bZeroResToQuadChart = bZeroReesToQuadChart := by
  rw [← bZeroReesPhi_toQuadChart, Iso.inv_hom_id_assoc]

/-- **`t = s²` on the genuine Rees blow-up.** -/
theorem bZeroRees_t_eq_s_sq :
    bZeroReesOriginalParameter = bZeroReesParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroReesOriginalParameter, bZeroReesParameter, bZeroChart1Quad_t_eq_s_sq, Category.assoc]

/-- **`t = s²` through the fixed ORIGINAL global family.** -/
theorem bZeroRees_literal_square :
    bZeroReesToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroReesParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroReesToGlobal, Category.assoc, bZeroChart1Quad_literal_square, bZeroReesParameter,
    Category.assoc]

end
end E11Paper1.Chart4

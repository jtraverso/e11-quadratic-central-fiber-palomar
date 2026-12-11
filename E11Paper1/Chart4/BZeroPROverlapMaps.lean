module

public import E11Paper1.Chart4.BZeroPROverlapIso

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, PR1 images and PR3 compatibilities

* PR1: `BZeroQuadPROverlap` (the actual pullback of the two quadratic chart embeddings), its
  identification with the base change of the existing raw PR overlap, and the ALL-POINT image
  equivalences `range(fst) = D(b_P)`, `range(snd) = D(h₂)`; the isomorphisms
  `Spec T_P[1/b_P] ≅ overlap ≅ Spec T_R[1/h₂]`.
* PR3: the whole preimages as ACTUAL pullback squares over the quadratic overlap; the
  comparison isomorphism `bZeroPRIso` is compatible with both maps to the quadratic overlap,
  with the maps to `BZeroChart1QuadraticFamily`, the parameter `s`, the original `t = s²`, the
  global pencil map, and identifies the literal `s = 0` fibres.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## PR1: the actual quadratic PR overlap -/

/-- **The actual quadratic PR overlap**: the pullback of the two quadratic chart embeddings. -/
abbrev BZeroQuadPROverlap : Scheme :=
  pullback (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope)

/-- **Identification with the base change of the existing raw PR overlap**. -/
def bZeroQuadPROverlapIsoBaseChange :
    pullback (bZeroPRInclP ≫ bZeroChart1RawChartι .secondSlope) bZeroChart1QuadToModified ≅
      BZeroQuadPROverlap :=
  bZeroChart1Quad_pullback_PR.isoPullback

theorem bZeroQuadPROverlapIsoBaseChange_fst :
    bZeroQuadPROverlapIsoBaseChange.hom ≫ pullback.fst _ _ =
      bZeroChart1QuadOverlapFst (c := .secondSlope) bZeroPRInclP :=
  bZeroChart1Quad_pullback_PR.isoPullback_hom_fst

theorem bZeroQuadPROverlapIsoBaseChange_snd :
    bZeroQuadPROverlapIsoBaseChange.hom ≫ pullback.snd _ _ =
      bZeroChart1QuadOverlapSnd (c := .secondSlope) (c' := .thirdSlope) bZeroPRInclP
        bZeroPRInclR bZeroChart1Raw_pullback_PR.w :=
  bZeroChart1Quad_pullback_PR.isoPullback_hom_snd

/-- **All-point image equivalence on `P`**: a point of the second-slope quadratic chart lies in
the image of the overlap iff `b_P` does not vanish there. -/
theorem bZeroQuadPR_range_fst :
    Set.range (pullback.fst (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope)) =
      (PrimeSpectrum.basicOpen prQb : Set (PrimeSpectrum PRQuadP)) := by
  ext y
  rw [Scheme.Pullback.range_fst]
  constructor
  · rintro ⟨z, hz⟩
    have h1 := congrArg (pullback.fst bZeroChart1Parameter bZeroIncidenceSquareParameter) hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, quadChartι_toModified',
      quadChartι_toModified', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    have hr : Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) y ∈ Set.range bZeroPRInclP := by
      rw [isPullback_range_fst bZeroChart1Raw_pullback_PR]; exact ⟨_, h1⟩
    rw [bZeroPRInclP, range_specAway] at hr
    exact (spec_map_mem_basicOpen _ _ _).1 hr
  · intro hy
    rw [← range_specAway] at hy
    obtain ⟨y', rfl⟩ := hy
    refine ⟨Spec.map (CommRingCat.ofHom prTheta.toRingHom) y', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, prQuad_glueP]

/-- **All-point image equivalence on `R`**: a point of the third-slope quadratic chart lies in
the image of the overlap iff `h₂` does not vanish there. -/
theorem bZeroQuadPR_range_snd :
    Set.range (pullback.snd (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope)) =
      (PrimeSpectrum.basicOpen prQh : Set (PrimeSpectrum PRQuadR)) := by
  ext y
  rw [Scheme.Pullback.range_snd]
  constructor
  · rintro ⟨z, hz⟩
    have h1 := congrArg (pullback.fst bZeroChart1Parameter bZeroIncidenceSquareParameter) hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, quadChartι_toModified',
      quadChartι_toModified', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    have hr : Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) y ∈ Set.range bZeroPRInclR := by
      rw [isPullback_range_snd bZeroChart1Raw_pullback_PR]; exact ⟨_, h1⟩
    have hsub : Set.range bZeroPRInclR ⊆
        Set.range (Spec.map (CommRingCat.ofHom (algebraMap (BZeroThirdChartRing .slope)
          BZeroROverlapP))) := by
      rw [bZeroPRInclR]
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
    have hr' := hsub hr
    rw [range_specAway] at hr'
    exact (spec_map_mem_basicOpen _ _ _).1 hr'
  · intro hy
    rw [← range_specAway] at hy
    obtain ⟨y', rfl⟩ := hy
    refine ⟨Spec.map (CommRingCat.ofHom prTheta'.toRingHom) y', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, prQuad_glueR]

/-- The overlap is `Spec T_P[1/b_P]`. -/
def bZeroQuadPROverlapIsoP : Spec (CommRingCat.of PRQuadPLoc) ≅ BZeroQuadPROverlap :=
  IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap PRQuadP PRQuadPLoc)))
    (pullback.fst _ _) (by rw [range_specAway, bZeroQuadPR_range_fst])

/-- The overlap is `Spec T_R[1/h₂]`. -/
def bZeroQuadPROverlapIsoR : Spec (CommRingCat.of PRQuadRLoc) ≅ BZeroQuadPROverlap :=
  IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap PRQuadR PRQuadRLoc)))
    (pullback.snd _ _) (by rw [range_specAway, bZeroQuadPR_range_snd])

theorem bZeroQuadPROverlapIsoP_fst :
    bZeroQuadPROverlapIsoP.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap PRQuadP PRQuadPLoc)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem bZeroQuadPROverlapIsoP_snd :
    bZeroQuadPROverlapIsoP.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom prTheta.toRingHom) := by
  rw [← cancel_mono (bZeroChart1QuadChartι .thirdSlope), Category.assoc, ← pullback.condition,
    ← Category.assoc, bZeroQuadPROverlapIsoP_fst, prQuad_glueP]

theorem bZeroQuadPROverlapIsoR_snd :
    bZeroQuadPROverlapIsoR.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap PRQuadR PRQuadRLoc)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem bZeroQuadPROverlapIsoR_fst :
    bZeroQuadPROverlapIsoR.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom prTheta'.toRingHom) := by
  rw [← cancel_mono (bZeroChart1QuadChartι .secondSlope), Category.assoc, pullback.condition,
    ← Category.assoc, bZeroQuadPROverlapIsoR_snd, prQuad_glueR]

/-! ## PR2/PR3: the whole preimages as actual pullback squares -/

theorem bZeroPRPreimageP_eq : (bZeroPRPreimageP : Set BZeroSecondSlopeResolved) =
    bZeroSSToQuadChart ⁻¹' Set.range
      (pullback.fst (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope)) := by
  rw [bZeroQuadPR_range_fst]; rfl

theorem bZeroPRPreimageR_eq : (bZeroPRPreimageR : Set BZeroThirdSlopeResolved) =
    bZeroResToQuadChart ⁻¹' Set.range
      (pullback.snd (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope)) := by
  rw [bZeroQuadPR_range_snd]; rfl

theorem opens_ι_mem {X : Scheme} (U : X.Opens) (x : U.toScheme) : U.ι x ∈ U := by
  show U.ι x ∈ (U : Set X)
  rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩

theorem prResι_toQuadChart_assoc (side : BZeroResSide) {Z : Scheme} (h : _ ⟶ Z) :
    bZeroResι side ≫ bZeroResToQuadChart ≫ h =
      Spec.map (CommRingCat.ofHom (bZeroResFromQuad side).toRingHom) ≫ h := by
  rw [← Category.assoc, bZeroResι_toQuadChart]

theorem prSSι_toQuadChart_assoc (c : BZeroSSChart) {Z : Scheme} (h : _ ⟶ Z) :
    bZeroSSι c ≫ bZeroSSToQuadChart ≫ h =
      Spec.map (CommRingCat.ofHom (bZeroSSFromQuad c).toRingHom) ≫ h := by
  rw [← Category.assoc, bZeroSSι_toQuadChart]

theorem bZeroPRWholeP_range :
    Set.range (bZeroPRPreimageP.ι ≫ bZeroSSToQuadChart) ⊆
      Set.range (pullback.fst (bZeroChart1QuadChartι .secondSlope)
        (bZeroChart1QuadChartι .thirdSlope)) := by
  rintro _ ⟨x, rfl⟩
  have := opens_ι_mem bZeroPRPreimageP x
  rw [← SetLike.mem_coe, bZeroPRPreimageP_eq] at this
  exact this

theorem bZeroPRWholeR_range :
    Set.range (bZeroPRPreimageR.ι ≫ bZeroResToQuadChart) ⊆
      Set.range (pullback.snd (bZeroChart1QuadChartι .secondSlope)
        (bZeroChart1QuadChartι .thirdSlope)) := by
  rintro _ ⟨x, rfl⟩
  have := opens_ι_mem bZeroPRPreimageR x
  rw [← SetLike.mem_coe, bZeroPRPreimageR_eq] at this
  exact this

/-- The map from the whole preimage `P'` to the ORIGINAL quadratic PR overlap. -/
def bZeroPRWholePToOverlap : BZeroPRWholeP ⟶ BZeroQuadPROverlap :=
  IsOpenImmersion.lift _ _ bZeroPRWholeP_range

/-- The map from the whole preimage `R'` to the ORIGINAL quadratic PR overlap. -/
def bZeroPRWholeRToOverlap : BZeroPRWholeR ⟶ BZeroQuadPROverlap :=
  IsOpenImmersion.lift _ _ bZeroPRWholeR_range

/-- **`P'` is the actual pullback** of the overlap along the existing `P → T_P`. -/
theorem bZeroPRWholeP_isPullback :
    IsPullback bZeroPRWholePToOverlap bZeroPRPreimageP.ι
      (pullback.fst (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))
      bZeroSSToQuadChart :=
  isPullback_opens_of_range _ _ _ bZeroPRPreimageP_eq _

/-- **`R'` is the actual pullback** of the overlap along the existing `R → T_R`. -/
theorem bZeroPRWholeR_isPullback :
    IsPullback bZeroPRWholeRToOverlap bZeroPRPreimageR.ι
      (pullback.snd (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope))
      bZeroResToQuadChart :=
  isPullback_opens_of_range _ _ _ bZeroPRPreimageR_eq _

/-- Both embeddings into the EXISTING models are open immersions. -/
theorem bZeroPRWhole_openImmersions :
    IsOpenImmersion bZeroPRPreimageP.ι ∧ IsOpenImmersion bZeroPRPreimageR.ι :=
  ⟨inferInstance, inferInstance⟩

/-! ## PR3: compatibility of the comparison isomorphism -/

/-- **Compatibility with the maps to `BZeroChart1QuadraticFamily`.** -/
theorem bZeroPRIso_quadFamily :
    bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResToQuadFamily =
      bZeroPRPreimageP.ι ≫ bZeroSSToQuadFamily := by
  apply bZeroPRWholeP_hom_ext
  · change opensLift _ _ _ ≫ bZeroPRToR ≫ _ = _
    rw [bZeroPRToR_1_assoc, opensLift_ι_assoc, opensLift_ι_assoc]
    simp only [bZeroPRjRw, bZeroPRjP1, bZeroResToQuadFamily, bZeroSSToQuadFamily, Category.assoc]
    rw [prResι_toQuadChart_assoc, prSSι_toQuadChart_assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, spec_map_comp_ofHom, spec_map_comp_ofHom,
      spec_map_comp_ofHom]
    have h : (algebraMap (BZeroSSChartRing .u1) PRU1).comp (bZeroSSFromQuad .u1).toRingHom =
        prLam1.toRingHom.comp (algebraMap PRQuadP PRQuadPLoc) :=
      RingHom.ext fun x => (prLam1_algebraMap x).symm
    have h2 : (bZeroPRE1.symm.toRingHom.comp (algebraMap (BZeroResChartRing .w) PRRw)).comp
        (bZeroResFromQuad .w).toRingHom = prLam1.toRingHom.comp prTheta.toRingHom := by
      rw [bZeroPRE1_symm_comp]
      exact congrArg AlgHom.toRingHom prLam1_theta.symm
    rw [h2, h, ← spec_map_comp_ofHom, ← spec_map_comp_ofHom, Category.assoc, Category.assoc,
      prQuad_glueP]
  · change opensLift _ _ _ ≫ bZeroPRToR ≫ _ = _
    rw [bZeroPRToR_4_assoc, opensLift_ι_assoc, opensLift_ι_assoc]
    simp only [bZeroPRjRs, bZeroPRjP4, bZeroResToQuadFamily, bZeroSSToQuadFamily, Category.assoc]
    rw [prResι_toQuadChart_assoc, prSSι_toQuadChart_assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, spec_map_comp_ofHom, spec_map_comp_ofHom,
      spec_map_comp_ofHom]
    have h : (algebraMap (BZeroSSChartRing .u4) PRU4).comp (bZeroSSFromQuad .u4).toRingHom =
        prLam4.toRingHom.comp (algebraMap PRQuadP PRQuadPLoc) :=
      RingHom.ext fun x => (prLam4_algebraMap x).symm
    have h2 : (bZeroPRE4.symm.toRingHom.comp (algebraMap (BZeroResChartRing .s) PRRs)).comp
        (bZeroResFromQuad .s).toRingHom = prLam4.toRingHom.comp prTheta.toRingHom := by
      rw [bZeroPRE4_symm_comp]
      exact congrArg AlgHom.toRingHom prLam4_theta.symm
    rw [h2, h, ← spec_map_comp_ofHom, ← spec_map_comp_ofHom, Category.assoc, Category.assoc,
      prQuad_glueP]

/-- **Compatibility with both maps to the ORIGINAL quadratic PR overlap.** -/
theorem bZeroPRIso_overlap :
    bZeroPRIso.hom ≫ bZeroPRWholeRToOverlap = bZeroPRWholePToOverlap := by
  rw [← cancel_mono (pullback.fst (bZeroChart1QuadChartι .secondSlope)
      (bZeroChart1QuadChartι .thirdSlope) ≫ bZeroChart1QuadChartι .secondSlope)]
  rw [pullback.condition]
  simp only [Category.assoc, bZeroPRWholeRToOverlap, bZeroPRWholePToOverlap,
    IsOpenImmersion.lift_fac_assoc]
  rw [← pullback.condition, IsOpenImmersion.lift_fac_assoc]
  exact bZeroPRIso_quadFamily

/-- **Compatibility with the new parameter `s`.** -/
theorem bZeroPRIso_parameter :
    bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSParameter := by
  simp only [bZeroResParameter, bZeroSSParameter, ← Category.assoc]
  rw [Category.assoc bZeroPRIso.hom, bZeroPRIso_quadFamily]

/-- **Compatibility with the full ORIGINAL parameter `t`.** -/
theorem bZeroPRIso_originalParameter :
    bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResOriginalParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSOriginalParameter := by
  simp only [bZeroResOriginalParameter, bZeroSSOriginalParameter, ← Category.assoc]
  rw [Category.assoc bZeroPRIso.hom, bZeroPRIso_quadFamily]

/-- **Compatibility with the map to the fixed global pencil `OriginalPencilGlobalFamily`.** -/
theorem bZeroPRIso_global :
    bZeroPRIso.hom ≫ bZeroPRPreimageR.ι ≫ bZeroResToGlobal =
      bZeroPRPreimageP.ι ≫ bZeroSSToGlobal := by
  simp only [bZeroResToGlobal, bZeroSSToGlobal, ← Category.assoc]
  rw [Category.assoc bZeroPRIso.hom, bZeroPRIso_quadFamily]

/-- **The literal `t = s²` through the global family on the whole preimage `P'`.** -/
theorem bZeroPRWholeP_literal_square :
    bZeroPRPreimageP.ι ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroPRPreimageP.ι ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSS_literal_square]

/-- **The literal `t = s²` through the global family on the whole preimage `R'`.** -/
theorem bZeroPRWholeR_literal_square :
    bZeroPRPreimageR.ι ≫ bZeroResToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroPRPreimageR.ι ≫ bZeroResParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroRes_literal_square]

/-- **The literal `s = 0` fibres of the two whole preimages are identified by the comparison.** -/
def bZeroPRZeroFiberIso :
    pullback (bZeroPRPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ≅
      pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ) :=
  asIso (pullback.map _ _ _ _ bZeroPRIso.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, bZeroPRIso_parameter]) (by simp))

end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroSPOverlapIso

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, SP1 images and SP3 compatibilities

* SP1: `BZeroQuadSPOverlap` (the ACTUAL pullback of the two quadratic chart embeddings
  `bZeroChart1QuadChartι .sparse`, `.secondSlope`), its identification with the base change of the
  EXISTING raw reciprocal overlap (`bZeroChart1Quad_pullback_SP`), and the ALL-POINT image
  equivalences `range(fst) = D(k)`, `range(snd) = D(h)`; the isomorphisms
  `Spec T_S[1/k] ≅ overlap ≅ Spec T_P[1/h]`.
* SP2/SP3: the whole preimages as ACTUAL pullback squares over the quadratic overlap; the
  comparison isomorphism `bZeroSPIso` is compatible with both maps to the quadratic overlap, with
  the maps to `BZeroChart1QuadraticFamily`, the parameter `s`, the original `t = s²`, the original
  global pencil map, and identifies the literal `s = 0` fibres.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## SP1: the actual quadratic S/P overlap -/

/-- **The actual quadratic S/P overlap**: the pullback of the two quadratic chart embeddings. -/
abbrev BZeroQuadSPOverlap : Scheme :=
  pullback (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope)

/-- **Identification with the base change of the existing raw S/P overlap**. -/
def bZeroQuadSPOverlapIsoBaseChange :
    pullback (bZeroIncidenceOverlapInclusion .sparse ≫ bZeroChart1RawChartι .sparse)
        bZeroChart1QuadToModified ≅ BZeroQuadSPOverlap :=
  bZeroChart1Quad_pullback_SP.isoPullback

theorem bZeroQuadSPOverlapIsoBaseChange_fst :
    bZeroQuadSPOverlapIsoBaseChange.hom ≫ pullback.fst _ _ =
      bZeroChart1QuadOverlapFst (c := .sparse) (bZeroIncidenceOverlapInclusion .sparse) :=
  bZeroChart1Quad_pullback_SP.isoPullback_hom_fst

theorem bZeroQuadSPOverlapIsoBaseChange_snd :
    bZeroQuadSPOverlapIsoBaseChange.hom ≫ pullback.snd _ _ =
      bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .secondSlope)
        (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclP bZeroChart1Raw_pullback_SP.w :=
  bZeroChart1Quad_pullback_SP.isoPullback_hom_snd

/-- **All-point image equivalence on `S`**: a point of the sparse quadratic chart lies in the
image of the overlap iff `k` does not vanish there. -/
theorem bZeroQuadSP_range_fst :
    Set.range (pullback.fst (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope)) =
      (PrimeSpectrum.basicOpen spQk : Set (PrimeSpectrum SPQuadS)) := by
  ext y
  rw [Scheme.Pullback.range_fst]
  constructor
  · rintro ⟨z, hz⟩
    have h1 := congrArg (pullback.fst bZeroChart1Parameter bZeroIncidenceSquareParameter) hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, quadChartι_toModified',
      quadChartι_toModified', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    have hr : Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) y ∈
        Set.range (bZeroIncidenceOverlapInclusion .sparse) := by
      rw [isPullback_range_fst bZeroChart1Raw_pullback_SP]; exact ⟨_, h1⟩
    rw [bZeroSPOverlapIncl_S_eq, range_specAway] at hr
    exact (spec_map_mem_basicOpen _ _ _).1 hr
  · intro hy
    rw [← range_specAway] at hy
    obtain ⟨y', rfl⟩ := hy
    refine ⟨Spec.map (CommRingCat.ofHom spoTheta.toRingHom) y', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, spoQuad_glueS]

/-- **All-point image equivalence on `P`**: a point of the second-slope quadratic chart lies in
the image of the overlap iff `h` does not vanish there. -/
theorem bZeroQuadSP_range_snd :
    Set.range (pullback.snd (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope)) =
      (PrimeSpectrum.basicOpen spQh : Set (PrimeSpectrum SPQuadP)) := by
  ext y
  rw [Scheme.Pullback.range_snd]
  constructor
  · rintro ⟨z, hz⟩
    have h1 := congrArg (pullback.fst bZeroChart1Parameter bZeroIncidenceSquareParameter) hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, quadChartι_toModified',
      quadChartι_toModified', Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
    have hr : Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) y ∈ Set.range bZeroSPInclP := by
      rw [isPullback_range_snd bZeroChart1Raw_pullback_SP]; exact ⟨_, h1⟩
    have hsub : Set.range bZeroSPInclP ⊆
        Set.range (Spec.map (CommRingCat.ofHom (algebraMap (BZeroSecondChartRing .slope)
          BZeroPOverlapS))) := by
      rw [bZeroSPInclP]
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
    have hr' := hsub hr
    rw [range_specAway] at hr'
    exact (spec_map_mem_basicOpen _ _ _).1 hr'
  · intro hy
    rw [← range_specAway] at hy
    obtain ⟨y', rfl⟩ := hy
    refine ⟨Spec.map (CommRingCat.ofHom spoTheta'.toRingHom) y', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, spoQuad_glueP]

/-- The overlap is `Spec T_S[1/k]`. -/
def bZeroQuadSPOverlapIsoS : Spec (CommRingCat.of SPQuadSLoc) ≅ BZeroQuadSPOverlap :=
  IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap SPQuadS SPQuadSLoc)))
    (pullback.fst _ _) (by rw [range_specAway, bZeroQuadSP_range_fst])

/-- The overlap is `Spec T_P[1/h]`. -/
def bZeroQuadSPOverlapIsoP : Spec (CommRingCat.of SPQuadPLoc) ≅ BZeroQuadSPOverlap :=
  IsOpenImmersion.isoOfRangeEq (Spec.map (CommRingCat.ofHom (algebraMap SPQuadP SPQuadPLoc)))
    (pullback.snd _ _) (by rw [range_specAway, bZeroQuadSP_range_snd])

theorem bZeroQuadSPOverlapIsoS_fst :
    bZeroQuadSPOverlapIsoS.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap SPQuadS SPQuadSLoc)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem bZeroQuadSPOverlapIsoS_snd :
    bZeroQuadSPOverlapIsoS.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom spoTheta.toRingHom) := by
  rw [← cancel_mono (bZeroChart1QuadChartι .secondSlope), Category.assoc, ← pullback.condition,
    ← Category.assoc, bZeroQuadSPOverlapIsoS_fst, spoQuad_glueS]

theorem bZeroQuadSPOverlapIsoP_snd :
    bZeroQuadSPOverlapIsoP.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap SPQuadP SPQuadPLoc)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem bZeroQuadSPOverlapIsoP_fst :
    bZeroQuadSPOverlapIsoP.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom spoTheta'.toRingHom) := by
  rw [← cancel_mono (bZeroChart1QuadChartι .sparse), Category.assoc, pullback.condition,
    ← Category.assoc, bZeroQuadSPOverlapIsoP_snd, spoQuad_glueP]

/-! ## SP2: the whole preimages as actual pullback squares -/

theorem bZeroSPPreimageS_eq : (bZeroSPPreimageS : Set BZeroSparseResolved) =
    bZeroSpToQuadChart ⁻¹' Set.range
      (pullback.fst (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope)) := by
  rw [bZeroQuadSP_range_fst]; rfl

theorem bZeroSPPreimageP_eq : (bZeroSPPreimageP : Set BZeroSecondSlopeResolved) =
    bZeroSSToQuadChart ⁻¹' Set.range
      (pullback.snd (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope)) := by
  rw [bZeroQuadSP_range_snd]; rfl

theorem bZeroSPWholeS_range :
    Set.range (bZeroSPPreimageS.ι ≫ bZeroSpToQuadChart) ⊆
      Set.range (pullback.fst (bZeroChart1QuadChartι .sparse)
        (bZeroChart1QuadChartι .secondSlope)) := by
  rintro _ ⟨x, rfl⟩
  have := opens_ι_mem bZeroSPPreimageS x
  rw [← SetLike.mem_coe, bZeroSPPreimageS_eq] at this
  exact this

theorem bZeroSPWholeP_range :
    Set.range (bZeroSPPreimageP.ι ≫ bZeroSSToQuadChart) ⊆
      Set.range (pullback.snd (bZeroChart1QuadChartι .sparse)
        (bZeroChart1QuadChartι .secondSlope)) := by
  rintro _ ⟨x, rfl⟩
  have := opens_ι_mem bZeroSPPreimageP x
  rw [← SetLike.mem_coe, bZeroSPPreimageP_eq] at this
  exact this

/-- The map from the whole preimage `S'` to the ORIGINAL quadratic S/P overlap. -/
def bZeroSPWholeSToOverlap : BZeroSPWholeS ⟶ BZeroQuadSPOverlap :=
  IsOpenImmersion.lift _ _ bZeroSPWholeS_range

/-- The map from the whole preimage `P'` to the ORIGINAL quadratic S/P overlap. -/
def bZeroSPWholePToOverlap : BZeroSPWholeP ⟶ BZeroQuadSPOverlap :=
  IsOpenImmersion.lift _ _ bZeroSPWholeP_range

/-- **`S'` is the actual pullback** of the overlap along the existing `S → T_S`. -/
theorem bZeroSPWholeS_isPullback :
    IsPullback bZeroSPWholeSToOverlap bZeroSPPreimageS.ι
      (pullback.fst (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))
      bZeroSpToQuadChart :=
  isPullback_opens_of_range _ _ _ bZeroSPPreimageS_eq _

/-- **`P'` is the actual pullback** of the overlap along the existing `P → T_P`. -/
theorem bZeroSPWholeP_isPullback :
    IsPullback bZeroSPWholePToOverlap bZeroSPPreimageP.ι
      (pullback.snd (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope))
      bZeroSSToQuadChart :=
  isPullback_opens_of_range _ _ _ bZeroSPPreimageP_eq _

/-- Both embeddings into the EXISTING models are open immersions. -/
theorem bZeroSPWhole_openImmersions :
    IsOpenImmersion bZeroSPPreimageS.ι ∧ IsOpenImmersion bZeroSPPreimageP.ι :=
  ⟨inferInstance, inferInstance⟩

/-! ## SP3: compatibility of the comparison isomorphism -/

theorem spoSpι_toQuadChart_assoc (c : BZeroSpChart) {Z : Scheme} (h : _ ⟶ Z) :
    bZeroSpι c ≫ bZeroSpToQuadChart ≫ h =
      Spec.map (CommRingCat.ofHom (bZeroSpFromQuad c).toRingHom) ≫ h := by
  rw [← Category.assoc, bZeroSpι_toQuadChart]

/-- **Compatibility with the maps to `BZeroChart1QuadraticFamily`.** -/
theorem bZeroSPIso_quadFamily :
    bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSToQuadFamily =
      bZeroSPPreimageS.ι ≫ bZeroSpToQuadFamily := by
  apply bZeroSPWholeS_hom_ext
  intro p
  rw [bZeroSPIso_piece_assoc, bZeroSPgS, Category.assoc, opensLift_ι_assoc, opensLift_ι_assoc,
    ← Category.assoc, spoE_comp]
  simp only [bZeroSPjS, bZeroSSToQuadFamily, bZeroSpToQuadFamily, Category.assoc]
  rw [prSSι_toQuadChart_assoc, spoSpι_toQuadChart_assoc, ← Category.assoc, ← Category.assoc,
    spec_map_comp_ofHom, spec_map_comp_ofHom]
  have h1 : (spoF p).toRingHom.comp (bZeroSSFromQuad (spoP p)).toRingHom =
      (spoLamS p).toRingHom.comp spoTheta.toRingHom :=
    congrArg AlgHom.toRingHom (spoLamS_theta p).symm
  have h2 : (algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)).comp
      (bZeroSpFromQuad (spoS p)).toRingHom =
        (spoLamS p).toRingHom.comp (algebraMap SPQuadS SPQuadSLoc) :=
    RingHom.ext fun x => (spoLamS_algebraMap p x).symm
  rw [h1, h2, ← spec_map_comp_ofHom, ← spec_map_comp_ofHom, Category.assoc, Category.assoc,
    spoQuad_glueS]

/-- **Compatibility with both maps to the ORIGINAL quadratic S/P overlap.** -/
theorem bZeroSPIso_overlap :
    bZeroSPIso.hom ≫ bZeroSPWholePToOverlap = bZeroSPWholeSToOverlap := by
  rw [← cancel_mono (pullback.fst (bZeroChart1QuadChartι .sparse)
      (bZeroChart1QuadChartι .secondSlope) ≫ bZeroChart1QuadChartι .sparse)]
  rw [pullback.condition]
  simp only [Category.assoc, bZeroSPWholePToOverlap, bZeroSPWholeSToOverlap,
    IsOpenImmersion.lift_fac_assoc]
  rw [← pullback.condition, IsOpenImmersion.lift_fac_assoc]
  exact bZeroSPIso_quadFamily

/-- **Compatibility with the new parameter `s`.** -/
theorem bZeroSPIso_parameter :
    bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpParameter := by
  simp only [bZeroSSParameter, bZeroSpParameter, ← Category.assoc]
  rw [Category.assoc bZeroSPIso.hom, bZeroSPIso_quadFamily]

/-- **Compatibility with the full ORIGINAL parameter `t`.** -/
theorem bZeroSPIso_originalParameter :
    bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSOriginalParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpOriginalParameter := by
  simp only [bZeroSSOriginalParameter, bZeroSpOriginalParameter, ← Category.assoc]
  rw [Category.assoc bZeroSPIso.hom, bZeroSPIso_quadFamily]

/-- **Compatibility with the map to the fixed original global pencil family.** -/
theorem bZeroSPIso_global :
    bZeroSPIso.hom ≫ bZeroSPPreimageP.ι ≫ bZeroSSToGlobal =
      bZeroSPPreimageS.ι ≫ bZeroSpToGlobal := by
  simp only [bZeroSSToGlobal, bZeroSpToGlobal, ← Category.assoc]
  rw [Category.assoc bZeroSPIso.hom, bZeroSPIso_quadFamily]

/-- **The literal `t = s²` through the global family on the whole preimage `S'`.** -/
theorem bZeroSPWholeS_literal_square :
    bZeroSPPreimageS.ι ≫ bZeroSpToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSPPreimageS.ι ≫ bZeroSpParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSp_literal_square]

/-- **The literal `t = s²` through the global family on the whole preimage `P'`.** -/
theorem bZeroSPWholeP_literal_square :
    bZeroSPPreimageP.ι ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSPPreimageP.ι ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSS_literal_square]

/-- **The literal `s = 0` fibres of the two whole preimages are identified by the comparison.** -/
def bZeroSPZeroFiberIso :
    pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ) ≅
      pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) :=
  asIso (pullback.map _ _ _ _ bZeroSPIso.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, bZeroSPIso_parameter]) (by simp))

end
end E11Paper1.Chart4

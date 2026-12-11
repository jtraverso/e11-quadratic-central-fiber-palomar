module

public import E11Paper1.Chart4.BZeroSPQRNormalizationIso

@[expose] public section

/-!
# E11-SPQR-ABSOLUTE-NORMALIZATION-R93: the absolute normalization of the actual local quadratic
family and its identification with the relative normalization of the SPQR resolution

* AN1 (`BZeroQuadChartNormal`): the four actual chart rings `R_c` are reduced, embed into their
  total quotient rings `FractionRing R_c` (localization at ALL non-zero-divisors; no domain or
  field claim), and are integrally closed there.
* AN2: the absolute normalization chart rings `integralClosure R_c (FractionRing R_c)`, their
  canonical maps over `R_c`, and base-compatible isomorphisms of the ENTIRE preimages of the four
  charts in the actual relative normalization with these spectra / rings.
* AN3: the genuine scheme `NormalizedQuadraticFamily`, glued from the four absolute normalization
  charts along the actual whole pairwise intersections (pullbacks of the chart maps) with the
  triple cocycle; its canonical integral map to `BZeroChart1QuadraticFamily`; ONE concrete
  isomorphism `BZeroSPQRRelativeNormalization ≅ NormalizedQuadraticFamily` over the quadratic
  family; the factorization of the resolved map; parameter `s`, global map and literal `t = s²`.
* AN4: the hypothesis-free consumer `bZeroSPQRAbsoluteNormalization_complete`.

The smooth resolution is NOT identified with the normalization: the resolution map is not an
isomorphism (`bZeroResolvedSPQRToQuadFamily_not_isIso`) and hence neither is the map from the
resolution to its relative normalization (`bZeroSPQRToRelativeNormalization_not_isIso`).
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## AN2: the absolute normalization chart schemes -/

/-- The absolute normalization chart `Spec (integralClosure R_c (FractionRing R_c))`. -/
abbrev BZeroQuadAbsNormChart (c : BZeroChart1Chart) : Scheme :=
  Spec (CommRingCat.of (BZeroQuadAbsNormRing c))

/-- The canonical normalization map `Spec N_c ⟶ Spec R_c` (`Spec` of `R_c → N_c`). -/
def bZeroQuadAbsNormToChart (c : BZeroChart1Chart) :
    BZeroQuadAbsNormChart c ⟶ BZeroChart1QuadChart c :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadAbsNormRing c)))

instance bZeroQuadAbsNormToChart_isIso (c : BZeroChart1Chart) :
    IsIso (bZeroQuadAbsNormToChart c) := by
  haveI := isIso_ofHom_of_bijective _ (bZeroQuadAbsNorm_algebraMap_bijective c)
  unfold bZeroQuadAbsNormToChart
  infer_instance

/-- The absolute normalization chart mapped to the original quadratic family. -/
def bZeroQuadAbsNormι (c : BZeroChart1Chart) :
    BZeroQuadAbsNormChart c ⟶ BZeroChart1QuadraticFamily :=
  bZeroQuadAbsNormToChart c ≫ bZeroChart1QuadChartι c

instance bZeroQuadAbsNormι_isOpenImmersion (c : BZeroChart1Chart) :
    IsOpenImmersion (bZeroQuadAbsNormι c) := by
  unfold bZeroQuadAbsNormι
  infer_instance

theorem bZeroQuadAbsNormι_range (c : BZeroChart1Chart) :
    Set.range (bZeroQuadAbsNormι c) = Set.range (bZeroChart1QuadChartι c) := by
  rw [bZeroQuadAbsNormι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (bZeroQuadAbsNormToChart c).surjective.range_eq, Set.image_univ]

theorem bZeroQuadAbsNorm_cover (z : BZeroChart1QuadraticFamily) :
    ∃ c y, bZeroQuadAbsNormι c y = z := by
  obtain ⟨c, w, rfl⟩ := bZeroChart1QuadChart_cover z
  have : bZeroChart1QuadChartι c w ∈ Set.range (bZeroQuadAbsNormι c) := by
    rw [bZeroQuadAbsNormι_range]; exact ⟨w, rfl⟩
  obtain ⟨y, hy⟩ := this
  exact ⟨c, y, hy⟩

/-- The open cover of the quadratic family by the four absolute normalization charts. -/
def bZeroQuadAbsNormCover : BZeroChart1QuadraticFamily.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroChart1Chart BZeroQuadAbsNormChart bZeroQuadAbsNormι
    bZeroQuadAbsNorm_cover

/-! ## AN3: the glued absolute normalization -/

/-- **The absolute normalization of `BZeroChart1QuadraticFamily`**: the four absolute
normalization charts glued along the actual whole pairwise intersections. -/
abbrev NormalizedQuadraticFamily : Scheme := bZeroQuadAbsNormCover.gluedCover.glued

/-- The canonical map of the absolute normalization to the original quadratic family. -/
def normalizedQuadraticFamilyToQuad : NormalizedQuadraticFamily ⟶ BZeroChart1QuadraticFamily :=
  bZeroQuadAbsNormCover.fromGlued

instance normalizedQuadraticFamilyToQuad_isIso : IsIso normalizedQuadraticFamilyToQuad := by
  unfold normalizedQuadraticFamilyToQuad
  infer_instance

/-- The canonical map of the absolute normalization is integral. -/
theorem normalizedQuadraticFamilyToQuad_integral : IsIntegralHom normalizedQuadraticFamilyToQuad :=
  inferInstance

/-- The four chart embeddings of the absolute normalization. -/
def normalizedQuadraticFamilyChartι (c : BZeroChart1Chart) :
    BZeroQuadAbsNormChart c ⟶ NormalizedQuadraticFamily :=
  bZeroQuadAbsNormCover.gluedCover.ι c

instance (c : BZeroChart1Chart) : IsOpenImmersion (normalizedQuadraticFamilyChartι c) := by
  exact Scheme.GlueData.ι_isOpenImmersion bZeroQuadAbsNormCover.gluedCover c

/-- On each chart the canonical map is the normalization map followed by the ORIGINAL chart. -/
theorem normalizedQuadraticFamilyChartι_toQuad (c : BZeroChart1Chart) :
    normalizedQuadraticFamilyChartι c ≫ normalizedQuadraticFamilyToQuad =
      bZeroQuadAbsNormToChart c ≫ bZeroChart1QuadChartι c :=
  bZeroQuadAbsNormCover.ι_fromGlued c

/-- All-point cover of the absolute normalization by its four charts. -/
theorem normalizedQuadraticFamily_cover (x : NormalizedQuadraticFamily) :
    ∃ c y, normalizedQuadraticFamilyChartι c y = x :=
  bZeroQuadAbsNormCover.gluedCover.ι_jointly_surjective x

/-- The gluing intersections are the WHOLE pullbacks of the absolute normalization charts. -/
theorem normalizedQuadraticFamily_V (i j : BZeroChart1Chart) :
    bZeroQuadAbsNormCover.gluedCover.V (i, j) = pullback (bZeroQuadAbsNormι i) (bZeroQuadAbsNormι j) :=
  rfl

/-- The six pair intersections are actual pullback squares inside `NormalizedQuadraticFamily`. -/
theorem normalizedQuadraticFamily_pair_isPullback (i j : BZeroChart1Chart) :
    IsPullback (bZeroQuadAbsNormCover.gluedCover.f i j)
      (bZeroQuadAbsNormCover.gluedCover.t i j ≫ bZeroQuadAbsNormCover.gluedCover.f j i)
      (normalizedQuadraticFamilyChartι i) (normalizedQuadraticFamilyChartι j) :=
  IsPullback.of_isLimit (bZeroQuadAbsNormCover.gluedCover.vPullbackConeIsLimit i j)

/-- The whole pair intersections of the absolute normalization charts are identified with the
whole pair intersections of the ORIGINAL source charts. -/
def normalizedQuadraticFamilyPairIso (i j : BZeroChart1Chart) :
    pullback (bZeroQuadAbsNormι i) (bZeroQuadAbsNormι j) ≅
      pullback (bZeroChart1QuadChartι i) (bZeroChart1QuadChartι j) :=
  asIso (pullback.map _ _ _ _ (bZeroQuadAbsNormToChart i) (bZeroQuadAbsNormToChart j) (𝟙 _)
    (by simp [bZeroQuadAbsNormι]) (by simp [bZeroQuadAbsNormι]))

theorem normalizedQuadraticFamilyPairIso_fst (i j : BZeroChart1Chart) :
    (normalizedQuadraticFamilyPairIso i j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ bZeroQuadAbsNormToChart i := by
  simp [normalizedQuadraticFamilyPairIso]

theorem normalizedQuadraticFamilyPairIso_snd (i j : BZeroChart1Chart) :
    (normalizedQuadraticFamilyPairIso i j).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ bZeroQuadAbsNormToChart j := by
  simp [normalizedQuadraticFamilyPairIso]

/-- The full triple cocycle condition of the gluing. -/
theorem normalizedQuadraticFamily_cocycle (i j k : BZeroChart1Chart) :
    bZeroQuadAbsNormCover.gluedCover.t' i j k ≫ bZeroQuadAbsNormCover.gluedCover.t' j k i ≫
      bZeroQuadAbsNormCover.gluedCover.t' k i j = 𝟙 _ :=
  bZeroQuadAbsNormCover.gluedCover.cocycle i j k

/-! ## AN3: the concrete isomorphism with the actual relative normalization -/

instance : IsIso bZeroSPQRRelativeNormalizationToQuad := bZeroSPQRRelativeNormalizationToQuad_isIso

/-- **The concrete isomorphism** `BZeroSPQRRelativeNormalization ≅ NormalizedQuadraticFamily`
over the original quadratic family. -/
def bZeroSPQRRelativeNormalizationIsoNormalized :
    BZeroSPQRRelativeNormalization ≅ NormalizedQuadraticFamily :=
  asIso bZeroSPQRRelativeNormalizationToQuad ≪≫ (asIso normalizedQuadraticFamilyToQuad).symm

@[reassoc]
theorem bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad :
    bZeroSPQRRelativeNormalizationIsoNormalized.hom ≫ normalizedQuadraticFamilyToQuad =
      bZeroSPQRRelativeNormalizationToQuad := by
  simp [bZeroSPQRRelativeNormalizationIsoNormalized]

@[reassoc]
theorem bZeroSPQRRelativeNormalizationIsoNormalized_inv_toQuad :
    bZeroSPQRRelativeNormalizationIsoNormalized.inv ≫ bZeroSPQRRelativeNormalizationToQuad =
      normalizedQuadraticFamilyToQuad := by
  simp [bZeroSPQRRelativeNormalizationIsoNormalized]

theorem mem_range_normalizedQuadraticFamilyChartι (c : BZeroChart1Chart)
    (x : NormalizedQuadraticFamily) :
    x ∈ Set.range (normalizedQuadraticFamilyChartι c) ↔
      normalizedQuadraticFamilyToQuad x ∈ bZeroQuadChartOpen c := by
  rw [mem_bZeroQuadChartOpen]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Scheme.Hom.comp_apply, normalizedQuadraticFamilyChartι_toQuad, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := (bZeroQuadAbsNormToChart c).surjective w
    refine ⟨y, normalizedQuadraticFamilyToQuad.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, normalizedQuadraticFamilyChartι_toQuad, Scheme.Hom.comp_apply, hw]

/-- **Whole-preimage compatibility**: the concrete isomorphism carries the ENTIRE preimage of the
chart `U_c` in the relative normalization onto the image of the absolute normalization chart. -/
theorem bZeroSPQRRelativeNormalizationIsoNormalized_preimage (c : BZeroChart1Chart) :
    bZeroSPQRRelativeNormalizationIsoNormalized.hom ⁻¹ᵁ
        (normalizedQuadraticFamilyChartι c).opensRange =
      bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c := by
  ext x
  change bZeroSPQRRelativeNormalizationIsoNormalized.hom x ∈
      Set.range (normalizedQuadraticFamilyChartι c) ↔ _
  rw [mem_range_normalizedQuadraticFamilyChartι, ← Scheme.Hom.comp_apply,
    bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad]
  rfl

theorem bZeroSPQRRelNormPreimage_range (c : BZeroChart1Chart) :
    Set.range (bZeroQuadAbsNormι c ≫ inv bZeroSPQRRelativeNormalizationToQuad) =
      Set.range (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι := by
  rw [Scheme.Opens.range_ι]
  ext x
  change _ ↔ bZeroSPQRRelativeNormalizationToQuad x ∈ bZeroQuadChartOpen c
  rw [mem_bZeroQuadChartOpen, ← bZeroQuadAbsNormι_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply bZeroSPQRRelativeNormalizationToQuad.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hy]

/-- **AN2: the ENTIRE preimage of the chart `U_c` in the actual relative normalization is
isomorphic to the absolute normalization chart `Spec (integralClosure R_c (FractionRing R_c))`.**
-/
def bZeroSPQRRelNormPreimageIso (c : BZeroChart1Chart) :
    (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).toScheme ≅
      BZeroQuadAbsNormChart c :=
  (IsOpenImmersion.isoOfRangeEq (bZeroQuadAbsNormι c ≫ inv bZeroSPQRRelativeNormalizationToQuad)
    (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι
    (bZeroSPQRRelNormPreimage_range c)).symm

/-- The preimage isomorphism is compatible with the canonical base maps to the ORIGINAL chart. -/
theorem bZeroSPQRRelNormPreimageIso_base (c : BZeroChart1Chart) :
    (bZeroSPQRRelNormPreimageIso c).hom ≫ bZeroQuadAbsNormToChart c ≫ bZeroChart1QuadChartι c =
      (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι ≫
        bZeroSPQRRelativeNormalizationToQuad := by
  have h := IsOpenImmersion.isoOfRangeEq_hom_fac
    (bZeroQuadAbsNormι c ≫ inv bZeroSPQRRelativeNormalizationToQuad)
    (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι
    (bZeroSPQRRelNormPreimage_range c)
  rw [bZeroSPQRRelNormPreimageIso, Iso.symm_hom, ← bZeroQuadAbsNormι]
  rw [← cancel_epi (IsOpenImmersion.isoOfRangeEq
    (bZeroQuadAbsNormι c ≫ inv bZeroSPQRRelativeNormalizationToQuad)
    (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι
    (bZeroSPQRRelNormPreimage_range c)).hom, Iso.hom_inv_id_assoc, ← Category.assoc, h,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **AN2 (rings): the sections of the actual relative normalization over the ENTIRE preimage of
`U_c` are identified with the absolute normalization chart ring.** -/
def bZeroSPQRRelNormSectionEquiv (c : BZeroChart1Chart) :
    Γ(BZeroSPQRRelativeNormalization, bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c)
      ≃+* BZeroQuadAbsNormRing c :=
  haveI := bZeroSPQRRelativeNormalizationToQuad_app_isIso c
  (asIso (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c))).symm
      |>.commRingCatIsoToRingEquiv |>.trans
    ((bZeroQuadChartSectionEquiv c).symm.trans (bZeroQuadAbsNormEquiv c).toRingEquiv)

/-- The section identification is compatible with the canonical maps from the ORIGINAL chart
ring (base compatibility over `R_c`). -/
theorem bZeroSPQRRelNormSectionEquiv_base (c : BZeroChart1Chart) (r : BZeroChart1QuadChartRing c) :
    bZeroSPQRRelNormSectionEquiv c
        (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c)
          (bZeroQuadChartSectionEquiv c r)) =
      algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadAbsNormRing c) r := by
  haveI := bZeroSPQRRelativeNormalizationToQuad_app_isIso c
  simp only [bZeroSPQRRelNormSectionEquiv, RingEquiv.trans_apply]
  have h1 : Iso.commRingCatIsoToRingEquiv
      (asIso (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c))).symm
        (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c)
          (bZeroQuadChartSectionEquiv c r)) = bZeroQuadChartSectionEquiv c r := by
    change (inv (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c)))
      ((bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c))
        (bZeroQuadChartSectionEquiv c r)) = _
    rw [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]
  rw [h1, RingEquiv.symm_apply_apply]
  rfl

/-- The relative integral closure of the chart sections in the sections of the resolution over
the ENTIRE preimage is exactly (the image of) the chart: the canonical map is bijective. -/
theorem bZeroSPQR_relativeIntegralClosure_eq_chart (c : BZeroChart1Chart) :
    letI := (bZeroResolvedSPQRToQuadFamily.app (bZeroQuadChartOpen c)).hom.toAlgebra
    Function.Bijective (algebraMap Γ(BZeroChart1QuadraticFamily, bZeroQuadChartOpen c)
      (integralClosure Γ(BZeroChart1QuadraticFamily, bZeroQuadChartOpen c)
        Γ(BZeroResolvedSPQRFamily, bZeroResolvedSPQRToQuadFamily ⁻¹ᵁ bZeroQuadChartOpen c))) :=
  bZeroSPQR_chart_integralClosure_bijective c

/-! ## AN3: factorization, parameter, global map and `t = s²` -/

/-- The resolved map factored through the SAME absolute intermediate. -/
def bZeroResolvedSPQRToNormalized : BZeroResolvedSPQRFamily ⟶ NormalizedQuadraticFamily :=
  bZeroSPQRToRelativeNormalization ≫ bZeroSPQRRelativeNormalizationIsoNormalized.hom

/-- **The resolved map factors through the absolute normalization.** -/
theorem bZeroResolvedSPQRToNormalized_factorization :
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyToQuad =
      bZeroResolvedSPQRToQuadFamily := by
  rw [bZeroResolvedSPQRToNormalized, Category.assoc,
    bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad,
    bZeroSPQRRelativeNormalization_factorization]

/-- The actual parameter `s` on the absolute normalization. -/
def normalizedQuadraticFamilyParameter :
    NormalizedQuadraticFamily ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  normalizedQuadraticFamilyToQuad ≫ bZeroChart1QuadParameter

/-- The map to the fixed ORIGINAL global pencil family. -/
def normalizedQuadraticFamilyToGlobal : NormalizedQuadraticFamily ⟶ OriginalPencilGlobalFamily :=
  normalizedQuadraticFamilyToQuad ≫ bZeroChart1QuadToGlobal

/-- **Literal `t = s²`** on the absolute normalization. -/
theorem normalizedQuadraticFamily_literal_square :
    normalizedQuadraticFamilyToGlobal ≫ originalPencilGlobalFamilyParameter =
      normalizedQuadraticFamilyParameter ≫ bZeroIncidenceSquareParameter := by
  rw [normalizedQuadraticFamilyToGlobal, Category.assoc, bZeroChart1Quad_literal_square,
    normalizedQuadraticFamilyParameter, Category.assoc]

theorem bZeroSPQRRelativeNormalizationIsoNormalized_parameter :
    bZeroSPQRRelativeNormalizationIsoNormalized.hom ≫ normalizedQuadraticFamilyParameter =
      bZeroSPQRRelativeNormalizationParameter := by
  rw [normalizedQuadraticFamilyParameter,
    bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad_assoc]
  rfl

theorem bZeroSPQRRelativeNormalizationIsoNormalized_global :
    bZeroSPQRRelativeNormalizationIsoNormalized.hom ≫ normalizedQuadraticFamilyToGlobal =
      bZeroSPQRRelativeNormalizationToGlobal := by
  rw [normalizedQuadraticFamilyToGlobal,
    bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad_assoc]
  rfl

theorem bZeroResolvedSPQRToNormalized_parameter :
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyParameter =
      bZeroResolvedSPQRParameter := by
  rw [bZeroResolvedSPQRToNormalized, Category.assoc,
    bZeroSPQRRelativeNormalizationIsoNormalized_parameter,
    bZeroSPQRToRelativeNormalization_parameter]

theorem bZeroResolvedSPQRToNormalized_global :
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyToGlobal =
      bZeroResolvedSPQRToGlobal := by
  rw [bZeroResolvedSPQRToNormalized, Category.assoc,
    bZeroSPQRRelativeNormalizationIsoNormalized_global, bZeroSPQRToRelativeNormalization_global]

/-- The resolution is NOT its (relative = absolute) normalization. -/
theorem bZeroSPQRToRelativeNormalization_not_isIso : ¬ IsIso bZeroSPQRToRelativeNormalization :=
  fun h => bZeroSPQRRelativeNormalization_not_both_isIso ⟨h, inferInstance⟩

/-! ## AN4: the hypothesis-free consumer -/

/-- **E11-SPQR-ABSOLUTE-NORMALIZATION-R93 consumer (AN1–AN3).** -/
theorem bZeroSPQRAbsoluteNormalization_complete :
    -- AN1: reduced charts, embedding into the total quotient ring, integral closedness
    (∀ c, IsReduced (BZeroChart1QuadChartRing c)) ∧
    (∀ c, Function.Injective
      (algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c))) ∧
    (∀ c, IsReduced (BZeroQuadTotalQuotient c)) ∧
    (∀ c, IsIntegrallyClosedIn (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)) ∧
    -- AN2: absolute normalization chart rings, full integral closure, whole preimages
    (∀ c, Function.Bijective
      (algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadAbsNormRing c))) ∧
    (∀ c, (Algebra.ofId (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)).range =
      integralClosure (BZeroChart1QuadChartRing c) (BZeroQuadTotalQuotient c)) ∧
    (∀ c, (bZeroSPQRRelNormPreimageIso c).hom ≫ bZeroQuadAbsNormToChart c ≫
        bZeroChart1QuadChartι c =
      (bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c).ι ≫
        bZeroSPQRRelativeNormalizationToQuad) ∧
    (∀ c r, bZeroSPQRRelNormSectionEquiv c
        (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c)
          (bZeroQuadChartSectionEquiv c r)) =
      algebraMap (BZeroChart1QuadChartRing c) (BZeroQuadAbsNormRing c) r) ∧
    -- AN3: genuine glued scheme, integral canonical map, pullback intersections, cocycle
    IsIntegralHom normalizedQuadraticFamilyToQuad ∧
    IsIso normalizedQuadraticFamilyToQuad ∧
    (∀ x : NormalizedQuadraticFamily, ∃ c y, normalizedQuadraticFamilyChartι c y = x) ∧
    (∀ i j, IsPullback (bZeroQuadAbsNormCover.gluedCover.f i j)
      (bZeroQuadAbsNormCover.gluedCover.t i j ≫ bZeroQuadAbsNormCover.gluedCover.f j i)
      (normalizedQuadraticFamilyChartι i) (normalizedQuadraticFamilyChartι j)) ∧
    (∀ i j k, bZeroQuadAbsNormCover.gluedCover.t' i j k ≫
      bZeroQuadAbsNormCover.gluedCover.t' j k i ≫ bZeroQuadAbsNormCover.gluedCover.t' k i j =
        𝟙 _) ∧
    -- AN3: the actual relative normalization map is an isomorphism, ONE concrete iso both ways
    IsIso bZeroSPQRRelativeNormalizationToQuad ∧
    bZeroSPQRRelativeNormalizationIsoNormalized.hom ≫ normalizedQuadraticFamilyToQuad =
      bZeroSPQRRelativeNormalizationToQuad ∧
    bZeroSPQRRelativeNormalizationIsoNormalized.inv ≫ bZeroSPQRRelativeNormalizationToQuad =
      normalizedQuadraticFamilyToQuad ∧
    (∀ c, bZeroSPQRRelativeNormalizationIsoNormalized.hom ⁻¹ᵁ
        (normalizedQuadraticFamilyChartι c).opensRange =
      bZeroSPQRRelativeNormalizationToQuad ⁻¹ᵁ bZeroQuadChartOpen c) ∧
    -- AN3: factorization, parameter, global map, literal `t = s²`
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyToQuad =
      bZeroResolvedSPQRToQuadFamily ∧
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyParameter =
      bZeroResolvedSPQRParameter ∧
    bZeroResolvedSPQRToNormalized ≫ normalizedQuadraticFamilyToGlobal =
      bZeroResolvedSPQRToGlobal ∧
    normalizedQuadraticFamilyToGlobal ≫ originalPencilGlobalFamilyParameter =
      normalizedQuadraticFamilyParameter ≫ bZeroIncidenceSquareParameter ∧
    -- the smooth resolution is not identified with the normalization
    ¬ IsIso bZeroResolvedSPQRToQuadFamily ∧ ¬ IsIso bZeroSPQRToRelativeNormalization :=
  ⟨bZeroChart1QuadChart_isReduced, bZeroQuadTotalQuotient_injective,
    bZeroQuadTotalQuotient_isReduced, bZeroChart1QuadChart_isIntegrallyClosedIn,
    bZeroQuadAbsNorm_algebraMap_bijective, bZeroQuadAbsNorm_range,
    bZeroSPQRRelNormPreimageIso_base, bZeroSPQRRelNormSectionEquiv_base,
    normalizedQuadraticFamilyToQuad_integral, inferInstance, normalizedQuadraticFamily_cover,
    normalizedQuadraticFamily_pair_isPullback, normalizedQuadraticFamily_cocycle,
    bZeroSPQRRelativeNormalizationToQuad_isIso,
    bZeroSPQRRelativeNormalizationIsoNormalized_hom_toQuad,
    bZeroSPQRRelativeNormalizationIsoNormalized_inv_toQuad,
    bZeroSPQRRelativeNormalizationIsoNormalized_preimage,
    bZeroResolvedSPQRToNormalized_factorization, bZeroResolvedSPQRToNormalized_parameter,
    bZeroResolvedSPQRToNormalized_global, normalizedQuadraticFamily_literal_square,
    bZeroResolvedSPQRToQuadFamily_not_isIso, bZeroSPQRToRelativeNormalization_not_isIso⟩

end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroQuadChartNormal
public import E11Paper1.Chart4.BZeroSPQRQChartDense
public import E11Paper1.NormalizationSectionCriterion

@[expose] public section

/-!
# The actual relative normalization of the SPQR resolution is an isomorphism onto the
quadratic family

For each of the four actual charts `U_c = ι_c(Spec R_c)` of `BZeroChart1QuadraticFamily` we use:

* `R_c` is integrally closed in every localization at non-zero-divisors
  (`bZeroChart1QuadChart_awayIntegrallyClosed`);
* the non-zero-divisor `τ_c` (`k x1 x2`, `v x2`, `1`, `w`) whose basic open lies in the smooth
  Q chart (`quadDivTau_mem_Q`);
* the section `σ_c : D(τ_c) ⟶ BZeroResolvedSPQRFamily` through the actual Q chart of the
  resolution (`bZeroResolvedSPQRInclQ`), with `σ_c ≫ f` the inclusion;
* injectivity of `σ_c` on the WHOLE inverse image `f⁻¹ U_c`, from reducedness of the resolution,
  density of its Q chart, and density of `D(τ_c)` in `U_c`.

The section criterion then shows that `Γ(U_c) → integralClosure Γ(U_c) Γ(f⁻¹ U_c)` is bijective on
the ENTIRE inverse images, so the actual Mathlib morphism
`bZeroSPQRRelativeNormalizationToQuad` is an isomorphism (by Zariski-locality on the four charts).
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem bZeroResolvedSPQRInclQ_toQuad :
    bZeroResolvedSPQRInclQ ≫ bZeroResolvedSPQRToQuadFamily = bZeroChart1QuadChartι .thirdX2 := by
  simp only [bZeroResolvedSPQRInclQ, bZeroResolvedPQRInclQ, Category.assoc,
    bZeroResolvedSPQRInclPQR_toQuad, bZeroResolvedPQRInclQR_toQuad, bZeroResolvedQRInclQ_toQuad]

/-! ## The test denominators on all four charts -/

/-- The test denominator `τ_c` on each actual chart (`1` on the smooth Q chart). -/
def bZeroQuadTau : (c : BZeroChart1Chart) → BZeroChart1QuadChartRing c
  | .sparse => quadDivTau .sparse
  | .secondSlope => quadDivTau .secondSlope
  | .thirdX2 => 1
  | .thirdSlope => quadDivTau .thirdSlope

theorem bZeroQuadTau_isRegular (c : BZeroChart1Chart) : IsRegular (bZeroQuadTau c) := by
  cases c
  · exact quadDivTau_isRegular .sparse
  · exact quadDivTau_isRegular .secondSlope
  · exact isRegular_one
  · exact quadDivTau_isRegular .thirdSlope

theorem bZeroQuadTau_mem_Q (c : BZeroChart1Chart) (p : BZeroChart1QuadChart c)
    (hp : bZeroQuadTau c ∉ p.asIdeal) :
    bZeroChart1QuadChartι c p ∈ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  cases c
  · exact quadDivTau_mem_Q .sparse p hp
  · exact quadDivTau_mem_Q .secondSlope p hp
  · exact ⟨p, rfl⟩
  · exact quadDivTau_mem_Q .thirdSlope p hp

/-! ## The chart opens, their section rings and the test opens -/

/-- The WHOLE chart open `U_c = ι_c(Spec R_c)` of the quadratic family. -/
abbrev bZeroQuadChartOpen (c : BZeroChart1Chart) : BZeroChart1QuadraticFamily.Opens :=
  bZeroChart1QuadChartι c ''ᵁ ⊤

theorem bZeroQuadChartOpen_isAffine (c : BZeroChart1Chart) :
    IsAffineOpen (bZeroQuadChartOpen c) :=
  (isAffineOpen_top _).image_of_isOpenImmersion _

theorem mem_bZeroQuadChartOpen (c : BZeroChart1Chart) (z : BZeroChart1QuadraticFamily) :
    z ∈ bZeroQuadChartOpen c ↔ z ∈ Set.range (bZeroChart1QuadChartι c) := by
  constructor
  · rintro ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩

/-- `R_c ≃ Γ(U_c)`, the canonical identification of the chart ring with the sections of the
quadratic family over the WHOLE chart open. -/
def bZeroQuadChartSectionEquiv (c : BZeroChart1Chart) :
    BZeroChart1QuadChartRing c ≃+* Γ(BZeroChart1QuadraticFamily, bZeroQuadChartOpen c) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (BZeroChart1QuadChartRing c))).symm ≪≫
    ((bZeroChart1QuadChartι c).appIso ⊤).symm).commRingCatIsoToRingEquiv

/-- The test open `V_c = D(τ_c) ⊆ U_c`. -/
abbrev bZeroQuadTestOpen (c : BZeroChart1Chart) : BZeroChart1QuadraticFamily.Opens :=
  BZeroChart1QuadraticFamily.basicOpen (bZeroQuadChartSectionEquiv c (bZeroQuadTau c))

theorem bZeroQuadTestOpen_eq (c : BZeroChart1Chart) :
    bZeroQuadTestOpen c = bZeroChart1QuadChartι c ''ᵁ
      (Spec (CommRingCat.of (BZeroChart1QuadChartRing c))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (BZeroChart1QuadChartRing c))).inv (bZeroQuadTau c)) :=
  (Scheme.image_basicOpen _ _).symm

theorem mem_bZeroQuadTestOpen (c : BZeroChart1Chart) (z : BZeroChart1QuadraticFamily) :
    z ∈ bZeroQuadTestOpen c ↔
      ∃ p : BZeroChart1QuadChart c, bZeroQuadTau c ∉ p.asIdeal ∧ bZeroChart1QuadChartι c p = z := by
  rw [bZeroQuadTestOpen_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, ?_, rfl⟩
    have hp' : p ∈ (Spec (CommRingCat.of (BZeroChart1QuadChartRing c))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (BZeroChart1QuadChartRing c))).inv (bZeroQuadTau c)) :=
      hp
    rw [basicOpen_eq_of_affine] at hp'
    exact hp'
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, ?_, rfl⟩
    change p ∈ (Spec (CommRingCat.of (BZeroChart1QuadChartRing c))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of (BZeroChart1QuadChartRing c))).inv (bZeroQuadTau c))
    rw [basicOpen_eq_of_affine]
    exact hp

theorem bZeroQuadTestOpen_sub_Q (c : BZeroChart1Chart) :
    Set.range (bZeroQuadTestOpen c).ι ⊆ Set.range (bZeroChart1QuadChartι .thirdX2) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨p, hp, hpv⟩ := (mem_bZeroQuadTestOpen c v.1).mp v.2
  erw [Scheme.Opens.ι_apply, ← hpv]
  exact bZeroQuadTau_mem_Q c p hp

/-! ## The test sections through the actual Q chart of the resolution -/

/-- The lift of the test open into the smooth Q chart. -/
def bZeroQuadTestLift (c : BZeroChart1Chart) :
    (bZeroQuadTestOpen c).toScheme ⟶ BZeroChart1QuadChart .thirdX2 :=
  IsOpenImmersion.lift (bZeroChart1QuadChartι .thirdX2) (bZeroQuadTestOpen c).ι
    (bZeroQuadTestOpen_sub_Q c)

theorem bZeroQuadTestLift_fac (c : BZeroChart1Chart) :
    bZeroQuadTestLift c ≫ bZeroChart1QuadChartι .thirdX2 = (bZeroQuadTestOpen c).ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- **The test section** `σ_c : V_c ⟶ BZeroResolvedSPQRFamily`, through the actual Q chart. -/
def bZeroQuadTestSection (c : BZeroChart1Chart) :
    (bZeroQuadTestOpen c).toScheme ⟶ BZeroResolvedSPQRFamily :=
  bZeroQuadTestLift c ≫ bZeroResolvedSPQRInclQ

theorem bZeroQuadTestSection_toQuad (c : BZeroChart1Chart) :
    bZeroQuadTestSection c ≫ bZeroResolvedSPQRToQuadFamily = (bZeroQuadTestOpen c).ι := by
  rw [bZeroQuadTestSection, Category.assoc, bZeroResolvedSPQRInclQ_toQuad, bZeroQuadTestLift_fac]

/-- Every open subset of the WHOLE inverse image `f⁻¹ U_c` that misses the test section is
empty. -/
theorem bZeroQuadTestSection_dense (c : BZeroChart1Chart)
    (O : BZeroResolvedSPQRFamily.Opens)
    (hO : O ≤ bZeroResolvedSPQRToQuadFamily ⁻¹ᵁ bZeroQuadChartOpen c)
    (hmiss : ∀ v, bZeroQuadTestSection c v ∉ O) : O = ⊥ := by
  by_contra hne
  have hOne : (O : Set BZeroResolvedSPQRFamily).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hne (TopologicalSpace.Opens.ext (by simpa using h))
  haveI := bZeroResolvedSPQRInclQ_dominant
  obtain ⟨_, hqO, q, rfl⟩ :=
    (bZeroResolvedSPQRInclQ.denseRange).inter_open_nonempty _ O.2 hOne
  -- the open `N = ι_Q (inclQ⁻¹ O)` of the quadratic family
  set O' : Set (BZeroChart1QuadChart .thirdX2) := bZeroResolvedSPQRInclQ ⁻¹' O with hO'
  have hO'open : IsOpen O' := O.2.preimage bZeroResolvedSPQRInclQ.continuous
  set N := bZeroChart1QuadChartι .thirdX2 '' O' with hN
  have hNopen : IsOpen N :=
    (bZeroChart1QuadChartι .thirdX2).isOpenEmbedding.isOpenMap _ hO'open
  have hNsub : ∀ y ∈ N, y ∈ Set.range (bZeroChart1QuadChartι c) := by
    rintro _ ⟨q', hq', rfl⟩
    have h1 : bZeroResolvedSPQRToQuadFamily (bZeroResolvedSPQRInclQ q') ∈
        bZeroQuadChartOpen c := hO hq'
    rw [← Scheme.Hom.comp_apply, bZeroResolvedSPQRInclQ_toQuad] at h1
    exact (mem_bZeroQuadChartOpen c _).mp h1
  -- its preimage in `Spec R_c` is a nonempty open, hence meets `D(τ_c)`
  set M := bZeroChart1QuadChartι c ⁻¹' N with hM
  have hMopen : IsOpen M := hNopen.preimage (bZeroChart1QuadChartι c).continuous
  have hMne : M.Nonempty := by
    obtain ⟨p, hp⟩ := hNsub _ ⟨q, hqO, rfl⟩
    exact ⟨p, by rw [hM, Set.mem_preimage, hp]; exact ⟨q, hqO, rfl⟩⟩
  obtain ⟨p, hpM, hpτ⟩ :=
    basicOpen_meets_of_isRegular (bZeroQuadTau_isRegular c) M hMopen hMne
  obtain ⟨q', hq', hq'p⟩ := hpM
  have hv : bZeroChart1QuadChartι c p ∈ bZeroQuadTestOpen c :=
    (mem_bZeroQuadTestOpen c _).mpr ⟨p, hpτ, rfl⟩
  apply hmiss ⟨_, hv⟩
  have hlift : bZeroQuadTestLift c ⟨_, hv⟩ = q' := by
    apply (bZeroChart1QuadChartι .thirdX2).isOpenEmbedding.injective
    erw [← Scheme.Hom.comp_apply, bZeroQuadTestLift_fac, hq'p] <;> rfl
  change bZeroResolvedSPQRInclQ (bZeroQuadTestLift c ⟨_, hv⟩) ∈ O
  rw [hlift]
  exact hq'

theorem bZeroQuadTestSection_app_injective (c : BZeroChart1Chart) :
    Function.Injective ((bZeroQuadTestSection c).app
      (bZeroResolvedSPQRToQuadFamily ⁻¹ᵁ bZeroQuadChartOpen c)) := by
  haveI := bZeroResolvedSPQRFamily_isReduced
  exact app_injective_of_dense _ _ fun O hO hmiss => bZeroQuadTestSection_dense c O hO hmiss

/-! ## The relative normalization over every chart -/

/-- **On the ENTIRE inverse image of every chart**, the canonical map
`Γ(U_c) → integralClosure Γ(U_c) Γ(f⁻¹ U_c)` is bijective. -/
theorem bZeroSPQR_chart_integralClosure_bijective (c : BZeroChart1Chart) :
    letI := (bZeroResolvedSPQRToQuadFamily.app (bZeroQuadChartOpen c)).hom.toAlgebra
    Function.Bijective (algebraMap Γ(BZeroChart1QuadraticFamily, bZeroQuadChartOpen c)
      (integralClosure Γ(BZeroChart1QuadraticFamily, bZeroQuadChartOpen c)
        Γ(BZeroResolvedSPQRFamily,
          bZeroResolvedSPQRToQuadFamily ⁻¹ᵁ bZeroQuadChartOpen c))) :=
  integralClosure_algebraMap_bijective_of_section bZeroResolvedSPQRToQuadFamily
    (bZeroQuadChartOpen_isAffine c) (bZeroQuadChartSectionEquiv c)
    (bZeroChart1QuadChart_awayIntegrallyClosed c) (bZeroQuadTau_isRegular c).mem_nonZeroDivisors
    (bZeroQuadTestSection c) (bZeroQuadTestSection_toQuad c) (bZeroQuadTestSection_app_injective c)

theorem isIso_ofHom_of_bijective {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Bijective φ) : IsIso (CommRingCat.ofHom φ) :=
  (RingEquiv.ofBijective φ hφ).toCommRingCatIso.isIso_hom

/-- The actual normalization map is an isomorphism on sections over every chart. -/
theorem bZeroSPQRRelativeNormalizationToQuad_app_isIso (c : BZeroChart1Chart) :
    IsIso (bZeroSPQRRelativeNormalizationToQuad.app (bZeroQuadChartOpen c)) := by
  rw [Scheme.Hom.fromNormalization_app _ (bZeroQuadChartOpen_isAffine c)]
  haveI := isIso_ofHom_of_bijective _ (bZeroSPQR_chart_integralClosure_bijective c)
  infer_instance

theorem bZeroQuadChartOpen_iSup : ⨆ c, bZeroQuadChartOpen c = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨c, w, rfl⟩ := bZeroChart1QuadChart_cover z
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, ⟨w, trivial, rfl⟩⟩

/-- **The actual Mathlib relative normalization morphism `BZeroSPQRRelativeNormalization ⟶
BZeroChart1QuadraticFamily` is an isomorphism.** -/
theorem bZeroSPQRRelativeNormalizationToQuad_isIso :
    IsIso bZeroSPQRRelativeNormalizationToQuad := by
  have h : MorphismProperty.isomorphisms Scheme bZeroSPQRRelativeNormalizationToQuad := by
    apply IsZariskiLocalAtTarget.of_iSup_eq_top _ bZeroQuadChartOpen_iSup
    intro c
    change IsIso _
    rw [isIso_morphismRestrict_iff_isIso_app _ (bZeroQuadChartOpen_isAffine c)]
    exact bZeroSPQRRelativeNormalizationToQuad_app_isIso c
  exact h

end
end E11Paper1.Chart4

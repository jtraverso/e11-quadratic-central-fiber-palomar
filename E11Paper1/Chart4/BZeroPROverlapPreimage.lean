module

public import E11Paper1.Chart4.BZeroPROverlapCompat

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, PR2: the WHOLE resolved preimages and their two-chart covers

* `bZeroPRPreimageP : BZeroSecondSlopeResolved.Opens` — the preimage under the EXISTING
  resolution map `bZeroSSToQuadChart` of `D(b_P)`, which is (PR1) the image of the actual
  quadratic PR overlap; similarly `bZeroPRPreimageR` in `BZeroThirdSlopeResolved` (`D(h₂)`).
  Both are genuine open subschemes, sitting in ACTUAL pullback squares over the quadratic
  overlap (`bZeroPRWholeP_isPullback`, `bZeroPRWholeR_isPullback`, proved in `BZeroPROverlapMaps`).
* The restricted chart embeddings `jP1 : Spec U1[1/b] → P`, `jP4 : Spec U4[1/b] → P`,
  `jRw : Spec R_w[1/h₂] → R`, `jRs : Spec R_s[1/h₂] → R`, with
  `range jP1 = range(U1) ∩ P'`, etc.
* ALL-POINT covers: `P' = range jP1 ∪ range jP4` and `R' = range jRw ∪ range jRs`.  On `P` the
  charts `U2`, `U3` are not discarded: every point of `P'` lying on `U2` (resp. `U3`) is proved
  to lie on `U1`, since `b = -a p² c` on `U2` is divisible by the overlap element `a p` of
  `U2 ∩ U1`, and `b = r v` on `U3` is divisible by the overlap element `v` of `U3 ∩ U1`
  (actual pullback squares `bZeroSSResolved_overlap_isPullback`).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The whole preimages -/

/-- **The WHOLE preimage in the resolved `P`** of the quadratic PR overlap: `π_P⁻¹ D(b_P)`. -/
def bZeroPRPreimageP : BZeroSecondSlopeResolved.Opens :=
  bZeroSSToQuadChart ⁻¹ᵁ (PrimeSpectrum.basicOpen prQb : (BZeroChart1QuadChart .secondSlope).Opens)

/-- **The WHOLE preimage in the resolved `R`** of the quadratic PR overlap: `π_R⁻¹ D(h₂)`. -/
def bZeroPRPreimageR : BZeroThirdSlopeResolved.Opens :=
  bZeroResToQuadChart ⁻¹ᵁ (PrimeSpectrum.basicOpen prQh : (BZeroChart1QuadChart .thirdSlope).Opens)

theorem mem_bZeroPRPreimageP (x : BZeroSecondSlopeResolved) :
    x ∈ bZeroPRPreimageP ↔
      bZeroSSToQuadChart x ∈ (PrimeSpectrum.basicOpen prQb : Set (PrimeSpectrum PRQuadP)) :=
  Iff.rfl

theorem mem_bZeroPRPreimageR (x : BZeroThirdSlopeResolved) :
    x ∈ bZeroPRPreimageR ↔
      bZeroResToQuadChart x ∈ (PrimeSpectrum.basicOpen prQh : Set (PrimeSpectrum PRQuadR)) :=
  Iff.rfl

/-- A chart point of `P` lies in `P'` iff `b` (in that chart) does not vanish there. -/
theorem bZeroSSι_mem_preimage (c : BZeroSSChart) (y : BZeroSSChartScheme c) :
    bZeroSSι c y ∈ bZeroPRPreimageP ↔
      y ∈ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (bZeroSSToric c 1) : BZeroSSChartRing c) :
        Set (PrimeSpectrum (BZeroSSChartRing c))) := by
  rw [mem_bZeroPRPreimageP, ← Scheme.Hom.comp_apply, bZeroSSι_toQuadChart,
    spec_map_mem_basicOpen]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroSSFromQuad_prQb]

/-- A chart point of `R` lies in `R'` iff `h₂` does not vanish there. -/
theorem bZeroResι_mem_preimage (side : BZeroResSide) (y : BZeroResChartScheme side) :
    bZeroResι side y ∈ bZeroPRPreimageR ↔
      y ∈ (PrimeSpectrum.basicOpen (resX 4 : BZeroResChartRing side) :
        Set (PrimeSpectrum (BZeroResChartRing side))) := by
  rw [mem_bZeroPRPreimageR, ← Scheme.Hom.comp_apply, bZeroResι_toQuadChart,
    spec_map_mem_basicOpen]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bZeroResFromQuad_prQh]

/-! ## The restricted chart embeddings -/

/-- `Spec U1[1/b] → U1 → P`. -/
def bZeroPRjP1 : Spec (CommRingCat.of PRU1) ⟶ BZeroSecondSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ PRU1)) ≫ bZeroSSι .u1
/-- `Spec U4[1/b] → U4 → P`. -/
def bZeroPRjP4 : Spec (CommRingCat.of PRU4) ⟶ BZeroSecondSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ PRU4)) ≫ bZeroSSι .u4
/-- `Spec R_w[1/h₂] → R_w → R`. -/
def bZeroPRjRw : Spec (CommRingCat.of PRRw) ⟶ BZeroThirdSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ PRRw)) ≫ bZeroResι .w
/-- `Spec R_s[1/h₂] → R_s → R`. -/
def bZeroPRjRs : Spec (CommRingCat.of PRRs) ⟶ BZeroThirdSlopeResolved :=
  Spec.map (CommRingCat.ofHom (algebraMap _ PRRs)) ≫ bZeroResι .s

instance : IsOpenImmersion bZeroPRjP1 := by unfold bZeroPRjP1; infer_instance
instance : IsOpenImmersion bZeroPRjP4 := by unfold bZeroPRjP4; infer_instance
instance : IsOpenImmersion bZeroPRjRw := by unfold bZeroPRjRw; infer_instance
instance : IsOpenImmersion bZeroPRjRs := by unfold bZeroPRjRs; infer_instance

theorem mem_range_comp_specAway {A : Type} [CommRing A] (f : A) {X : Scheme}
    (ι : Spec (CommRingCat.of A) ⟶ X) (x : X) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) ≫ ι) ↔
      ∃ y ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)), ι y = x := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) z, ?_, rfl⟩
    rw [← range_specAway]; exact ⟨z, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← range_specAway] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩

theorem toric_u1_b : (Ideal.Quotient.mk _ (bZeroSSToric .u1 1) : BZeroSSChartRing .u1) = prB1 := by
  simp [bZeroSSToric]

theorem toric_u4_b : (Ideal.Quotient.mk _ (bZeroSSToric .u4 1) : BZeroSSChartRing .u4) = prB4 := by
  simp [bZeroSSToric]

/-- `range jP1 = range(U1) ∩ P'`. -/
theorem range_bZeroPRjP1 :
    Set.range bZeroPRjP1 = Set.range (bZeroSSι .u1) ∩ bZeroPRPreimageP := by
  ext x
  rw [bZeroPRjP1, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    erw [SetLike.mem_coe, bZeroSSι_mem_preimage, toric_u1_b]; exact hy
  · rintro ⟨⟨y, rfl⟩, hx⟩
    erw [SetLike.mem_coe, bZeroSSι_mem_preimage, toric_u1_b] at hx
    exact ⟨y, hx, rfl⟩

/-- `range jP4 = range(U4) ∩ P'`. -/
theorem range_bZeroPRjP4 :
    Set.range bZeroPRjP4 = Set.range (bZeroSSι .u4) ∩ bZeroPRPreimageP := by
  ext x
  rw [bZeroPRjP4, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    erw [SetLike.mem_coe, bZeroSSι_mem_preimage, toric_u4_b]; exact hy
  · rintro ⟨⟨y, rfl⟩, hx⟩
    erw [SetLike.mem_coe, bZeroSSι_mem_preimage, toric_u4_b] at hx
    exact ⟨y, hx, rfl⟩

/-- `range jR_side = range(R_side) ∩ R'`. -/
theorem range_bZeroPRjRw :
    Set.range bZeroPRjRw = Set.range (bZeroResι .w) ∩ bZeroPRPreimageR := by
  ext x
  rw [bZeroPRjRw, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (bZeroResι_mem_preimage .w y).2 hy⟩
  · rintro ⟨⟨y, rfl⟩, hx⟩
    exact ⟨y, (bZeroResι_mem_preimage .w y).1 hx, rfl⟩

theorem range_bZeroPRjRs :
    Set.range bZeroPRjRs = Set.range (bZeroResι .s) ∩ bZeroPRPreimageR := by
  ext x
  rw [bZeroPRjRs, mem_range_comp_specAway]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, (bZeroResι_mem_preimage .s y).2 hy⟩
  · rintro ⟨⟨y, rfl⟩, hx⟩
    exact ⟨y, (bZeroResι_mem_preimage .s y).1 hx, rfl⟩

theorem bZeroPRjP1_sub : Set.range bZeroPRjP1 ⊆ bZeroPRPreimageP := by
  rw [range_bZeroPRjP1]; exact Set.inter_subset_right
theorem bZeroPRjP4_sub : Set.range bZeroPRjP4 ⊆ bZeroPRPreimageP := by
  rw [range_bZeroPRjP4]; exact Set.inter_subset_right
theorem bZeroPRjRw_sub : Set.range bZeroPRjRw ⊆ bZeroPRPreimageR := by
  rw [range_bZeroPRjRw]; exact Set.inter_subset_right
theorem bZeroPRjRs_sub : Set.range bZeroPRjRs ⊆ bZeroPRPreimageR := by
  rw [range_bZeroPRjRs]; exact Set.inter_subset_right

/-! ## Factorization of `U2`, `U3` through `U1` on the preimage -/

theorem mem_basicOpen_of_dvd {A : Type} [CommRing A] {f g : A} (h : f ∣ g) (y : PrimeSpectrum A)
    (hy : y ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A))) :
    y ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
  obtain ⟨k, rfl⟩ := h
  intro hf
  exact hy (Ideal.mul_mem_right k _ hf)

/-- A point of `U_c` in the principal open `D(ssG c u1)` lies on `U1` (actual overlap). -/
theorem bZeroSSι_mem_range_u1 (c : BZeroSSChart) (y : BZeroSSChartScheme c)
    (hy : y ∈ (PrimeSpectrum.basicOpen (ssG c .u1) : Set (PrimeSpectrum (BZeroSSChartRing c)))) :
    bZeroSSι c y ∈ Set.range (bZeroSSι .u1) := by
  have hr : y ∈ Set.range (bZeroSSFullOverlapIncl c .u1) := by
    change y ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (BZeroSSChartRing c) (Localization.Away (ssG c .u1)))))
    rw [range_specAway]; exact hy
  obtain ⟨z, rfl⟩ := hr
  refine ⟨(bZeroSSFullTransition c .u1 ≫ bZeroSSFullOverlapIncl .u1 c) z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← bZeroSSResolved_overlap_condition]

/-- **Every point of `P'` on `U2` lies on `U1`** (`b = -a p² c` is divisible by `a p`). -/
theorem bZeroPR_u2_factor (y : BZeroSSChartScheme .u2) (hx : bZeroSSι .u2 y ∈ bZeroPRPreimageP) :
    bZeroSSι .u2 y ∈ Set.range (bZeroSSι .u1) := by
  rw [bZeroSSι_mem_preimage] at hx
  refine bZeroSSι_mem_range_u1 .u2 y (mem_basicOpen_of_dvd ?_ y hx)
  refine ⟨-(ssX 2 * ssX 3), ?_⟩
  simp only [ssG, bZeroSSToric]
  simp; ring

/-- **Every point of `P'` on `U3` lies on `U1`** (`b = r v` is divisible by `v`). -/
theorem bZeroPR_u3_factor (y : BZeroSSChartScheme .u3) (hx : bZeroSSι .u3 y ∈ bZeroPRPreimageP) :
    bZeroSSι .u3 y ∈ Set.range (bZeroSSι .u1) := by
  rw [bZeroSSι_mem_preimage] at hx
  refine bZeroSSι_mem_range_u1 .u3 y (mem_basicOpen_of_dvd ?_ y hx)
  refine ⟨ssX 3, ?_⟩
  simp only [ssG, bZeroSSToric]
  simp; ring

/-- **ALL-POINT two-chart cover of the whole preimage `P'`.** -/
theorem bZeroPRPreimageP_cover (x : BZeroSecondSlopeResolved) (hx : x ∈ bZeroPRPreimageP) :
    x ∈ Set.range bZeroPRjP1 ∨ x ∈ Set.range bZeroPRjP4 := by
  rw [range_bZeroPRjP1, range_bZeroPRjP4]
  obtain ⟨c, y, rfl⟩ := bZeroSS_chart_cover x
  cases c
  · exact Or.inl ⟨⟨y, rfl⟩, hx⟩
  · exact Or.inl ⟨bZeroPR_u2_factor y hx, hx⟩
  · exact Or.inl ⟨bZeroPR_u3_factor y hx, hx⟩
  · exact Or.inr ⟨⟨y, rfl⟩, hx⟩

/-- **ALL-POINT two-chart cover of the whole preimage `R'`.** -/
theorem bZeroPRPreimageR_cover (x : BZeroThirdSlopeResolved) (hx : x ∈ bZeroPRPreimageR) :
    x ∈ Set.range bZeroPRjRw ∨ x ∈ Set.range bZeroPRjRs := by
  rw [range_bZeroPRjRw, range_bZeroPRjRs]
  obtain ⟨side, y, rfl⟩ := bZeroRes_chart_cover x
  cases side
  · exact Or.inl ⟨⟨y, rfl⟩, hx⟩
  · exact Or.inr ⟨⟨y, rfl⟩, hx⟩

end
end E11Paper1.Chart4

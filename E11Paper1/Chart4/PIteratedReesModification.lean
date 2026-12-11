module

public import E11Paper1.Chart4.PIteratedReesOverlaps
public import E11Paper1.Chart4.BZeroReesBlowupCharts
public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapComparison

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 4 (PRG1 schemes): the three genuine blow-ups and
the iterated Rees modification by chart replacement

* `PIRBlowup1 = Proj (Rees (S, (a, s)))` over `Spec S`;
  `PIRBlowup2 = Proj (Rees (A₁ₐ, (b, r)))` over the `a`-chart `Spec A₁ₐ`;
  `PIRBlowup3 = Proj (Rees (A₂r, (a, v)))` over the conifold chart `Spec A₂r`.
  Each is mathlib's actual `Proj` of a genuine graded Rees algebra, with its canonical map to the
  base and its all-point two-chart cover (exceptional points included).
* Chart replacement: `PIRMod2` glues the WHOLE step-3 blow-up `PIRBlowup3` (replacing the `r`-chart
  of step 2) to the unchanged `b`-chart `Spec A₂b` along the genuine step-2 intersection
  `Spec A₂br = D₊(bT) ∩ D₊(rT)`; `PIRMod` glues `PIRMod2` (replacing the `a`-chart of step 1) to the
  unchanged `s`-chart `Spec A₁ₛ` along the genuine step-1 intersection `Spec A₁ₐₛ = D₊(aT) ∩ D₊(sT)`.
  The overlap embeddings into the replaced side are `Spec pirθ1`, `Spec pirθ4` followed by the
  `v`-chart of `PIRBlowup3`; they are proved to lie over the unchanged charts (`pirθ1_base`,
  `pirθ4_base`), which gives the modification morphisms `PIRMod2 → PIRBlowup2`,
  `PIRMod → PIRBlowup1 → Spec S`.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Generic: the transition into the intersection chart is an open immersion -/

theorem reesAwayMapL_isOpenImmersion {R : Type} [CommRing R] {I : Ideal R} (f g : R)
    (hf : f ∈ I) (hg : g ∈ I) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg))) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (reesAwayMapL f g hf hg)) ≫
      reesAwayι f hf) := by
    rw [reesAwayMapL_awayι]; infer_instance
  exact IsOpenImmersion.of_comp _ (reesAwayι f hf)

theorem reesAwayMapR_isOpenImmersion {R : Type} [CommRing R] {I : Ideal R} (f g : R)
    (hf : f ∈ I) (hg : g ∈ I) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg))) := by
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (reesAwayMapR f g hf hg)) ≫
      reesAwayι g hg) := by
    rw [reesAwayMapR_awayι]; infer_instance
  exact IsOpenImmersion.of_comp _ (reesAwayι g hg)

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap1L)) :=
  reesAwayMapL_isOpenImmersion pirA pirS pirA_mem1 pirS_mem1
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap1R)) :=
  reesAwayMapR_isOpenImmersion pirA pirS pirA_mem1 pirS_mem1
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap2L)) :=
  reesAwayMapL_isOpenImmersion pirB1 pirR pirB_mem2 pirR_mem2
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap2R)) :=
  reesAwayMapR_isOpenImmersion pirB1 pirR pirB_mem2 pirR_mem2
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap3L)) :=
  reesAwayMapL_isOpenImmersion pirA2 pirV pirA_mem3 pirV_mem3
instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirMap3R)) :=
  reesAwayMapR_isOpenImmersion pirA2 pirV pirA_mem3 pirV_mem3

/-! ## PRG1: the three genuine blow-ups -/

/-- **Step 1**: `Proj (⊕ₙ I₁ⁿ)`, `I₁ = (a, s) ⊆ S`. -/
abbrev PIRBlowup1 : Scheme := ReesBlowup pirI1
/-- **Step 2**: `Proj (⊕ₙ I₂ⁿ)`, `I₂ = (b, r) ⊆ A₁ₐ`. -/
abbrev PIRBlowup2 : Scheme := ReesBlowup pirI2
/-- **Step 3**: `Proj (⊕ₙ I₃ⁿ)`, `I₃ = (a, v) ⊆ A₂r`. -/
abbrev PIRBlowup3 : Scheme := ReesBlowup pirI3

abbrev pirBlowup1Map : PIRBlowup1 ⟶ Spec (CommRingCat.of PIRS) := reesBlowupMap pirI1
abbrev pirBlowup2Map : PIRBlowup2 ⟶ Spec (CommRingCat.of PIR1a) := reesBlowupMap pirI2
abbrev pirBlowup3Map : PIRBlowup3 ⟶ Spec (CommRingCat.of PIR2r) := reesBlowupMap pirI3

/-- The six degree-one standard open immersions. -/
abbrev pirι1a : Spec (CommRingCat.of PIR1a) ⟶ PIRBlowup1 := reesAwayι pirA pirA_mem1
abbrev pirι1s : Spec (CommRingCat.of PIR1s) ⟶ PIRBlowup1 := reesAwayι pirS pirS_mem1
abbrev pirι2b : Spec (CommRingCat.of PIR2b) ⟶ PIRBlowup2 := reesAwayι pirB1 pirB_mem2
abbrev pirι2r : Spec (CommRingCat.of PIR2r) ⟶ PIRBlowup2 := reesAwayι pirR pirR_mem2
abbrev pirι3a : Spec (CommRingCat.of PIR3a) ⟶ PIRBlowup3 := reesAwayι pirA2 pirA_mem3
abbrev pirι3v : Spec (CommRingCat.of PIR3v) ⟶ PIRBlowup3 := reesAwayι pirV pirV_mem3

@[reassoc] theorem pirι1a_over : pirι1a ≫ pirBlowup1Map = Spec.map (CommRingCat.ofHom pirBase1a) :=
  reesAwayι_over _ _
@[reassoc] theorem pirι1s_over : pirι1s ≫ pirBlowup1Map = Spec.map (CommRingCat.ofHom pirBase1s) :=
  reesAwayι_over _ _
@[reassoc] theorem pirι2b_over : pirι2b ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirBase2b) :=
  reesAwayι_over _ _
@[reassoc] theorem pirι2r_over : pirι2r ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirBase2r) :=
  reesAwayι_over _ _
@[reassoc] theorem pirι3a_over : pirι3a ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirBase3a) :=
  reesAwayι_over _ _
@[reassoc] theorem pirι3v_over : pirι3v ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirBase3v) :=
  reesAwayι_over _ _

/-- **All-point covers** (exceptional points included) of the three genuine blow-ups. -/
theorem pirBlowup1_cover (x : PIRBlowup1) : (∃ y, pirι1a y = x) ∨ (∃ y, pirι1s y = x) :=
  rees_chart_cover pirI1_eq_as pirA_mem1 pirS_mem1 x

theorem pirBlowup2_cover (x : PIRBlowup2) : (∃ y, pirι2b y = x) ∨ (∃ y, pirι2r y = x) :=
  rees_chart_cover pirI2_eq_br pirB_mem2 pirR_mem2 x

theorem pirBlowup3_cover (x : PIRBlowup3) : (∃ y, pirι3a y = x) ∨ (∃ y, pirι3v y = x) :=
  rees_chart_cover pirI3_eq_av pirA_mem3 pirV_mem3 x

/-- The two standard opens of each step meet exactly in the standard open of the product. -/
theorem pirBlowup_inter :
    Proj.basicOpen (reesGrade pirI1) pirAT ⊓ Proj.basicOpen (reesGrade pirI1) pirST =
      Proj.basicOpen (reesGrade pirI1) (pirAT * pirST) ∧
    Proj.basicOpen (reesGrade pirI2) pirBT ⊓ Proj.basicOpen (reesGrade pirI2) pirRT =
      Proj.basicOpen (reesGrade pirI2) (pirBT * pirRT) ∧
    Proj.basicOpen (reesGrade pirI3) pirA3T ⊓ Proj.basicOpen (reesGrade pirI3) pirVT =
      Proj.basicOpen (reesGrade pirI3) (pirA3T * pirVT) :=
  ⟨rees_basicOpen_inter _ _ _ _, rees_basicOpen_inter _ _ _ _, rees_basicOpen_inter _ _ _ _⟩

/-- The genuine intersections are the actual pullbacks of the two standard immersions
(mathlib's `Proj.pullbackAwayιIso`). -/
def pirInter1Iso : pullback pirι1a pirι1s ≅ Spec (CommRingCat.of PIR1as) :=
  Proj.pullbackAwayιIso _ (reesT_mem pirA pirA_mem1) Nat.one_pos (reesT_mem pirS pirS_mem1)
    Nat.one_pos rfl

def pirInter2Iso : pullback pirι2b pirι2r ≅ Spec (CommRingCat.of PIR2br) :=
  Proj.pullbackAwayιIso _ (reesT_mem pirB1 pirB_mem2) Nat.one_pos (reesT_mem pirR pirR_mem2)
    Nat.one_pos rfl

def pirInter3Iso : pullback pirι3a pirι3v ≅ Spec (CommRingCat.of PIR3av) :=
  Proj.pullbackAwayιIso _ (reesT_mem pirA2 pirA_mem3) Nat.one_pos (reesT_mem pirV pirV_mem3)
    Nat.one_pos rfl

/-! ## The chart-replacement gluing -/

theorem pir_spec_θ1 :
    Spec.map (CommRingCat.ofHom pirθ1) =
      Spec.map (CommRingCat.ofHom pirOv1.symm.toRingHom) ≫ bZeroSSInclU3 .u1 ≫
        Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom) := by
  rw [bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom]
  rfl

theorem pir_spec_θ4 :
    Spec.map (CommRingCat.ofHom pirθ4) =
      Spec.map (CommRingCat.ofHom pirOv4.symm.toRingHom) ≫ bZeroSSInclU3 .u4 ≫
        Spec.map (CommRingCat.ofHom pirEquiv3.toRingHom) := by
  rw [bZeroSSInclU3_eq, spec_map_comp_ofHom, spec_map_comp_ofHom]
  rfl

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirθ1)) := by
  haveI := isIso_spec_ringEquiv pirOv1.symm
  haveI := isIso_spec_ringEquiv pirEquiv3
  rw [pir_spec_θ1]; infer_instance

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom pirθ4)) := by
  haveI := isIso_spec_ringEquiv pirOv4.symm
  haveI := isIso_spec_ringEquiv pirEquiv3
  rw [pir_spec_θ4]; infer_instance

/-- The step-2 intersection `Spec A₂br`, embedded in the whole step-3 blow-up (through its
`v`-chart). -/
def pirInclB3 : Spec (CommRingCat.of PIR2br) ⟶ PIRBlowup3 :=
  Spec.map (CommRingCat.ofHom pirθ1) ≫ pirι3v

/-- The step-2 intersection `Spec A₂br`, embedded in the unchanged `b`-chart. -/
def pirInclB2 : Spec (CommRingCat.of PIR2br) ⟶ Spec (CommRingCat.of PIR2b) :=
  Spec.map (CommRingCat.ofHom pirMap2L)

set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion pirInclB3 :=
  IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom pirθ1)) (reesAwayι pirV pirV_mem3)
instance : IsOpenImmersion pirInclB2 := by unfold pirInclB2; infer_instance

/-- **The modification of the step-2 blow-up**: `PIRBlowup3 ∪ Spec A₂b` along `Spec A₂br`. -/
abbrev PIRMod2 : Scheme := spanGlued pirInclB3 pirInclB2

/-- The step-1 intersection `Spec A₁ₐₛ`, embedded in `PIRMod2` (through the `v`-chart of step 3). -/
def pirInclS3 : Spec (CommRingCat.of PIR1as) ⟶ PIRMod2 :=
  Spec.map (CommRingCat.ofHom pirθ4) ≫ pirι3v ≫ spanι₁ pirInclB3 pirInclB2

/-- The step-1 intersection `Spec A₁ₐₛ`, embedded in the unchanged `s`-chart. -/
def pirInclS1 : Spec (CommRingCat.of PIR1as) ⟶ Spec (CommRingCat.of PIR1s) :=
  Spec.map (CommRingCat.ofHom pirMap1R)

set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion pirInclS3 := by
  letI : IsOpenImmersion (pirι3v ≫ spanι₁ pirInclB3 pirInclB2) :=
    IsOpenImmersion.comp (reesAwayι pirV pirV_mem3) (spanι₁ pirInclB3 pirInclB2)
  exact IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom pirθ4))
    (pirι3v ≫ spanι₁ pirInclB3 pirInclB2)
instance : IsOpenImmersion pirInclS1 := by unfold pirInclS1; infer_instance

/-- **THE ITERATED REES MODIFICATION** `PIRMod2 ∪ Spec A₁ₛ` along `Spec A₁ₐₛ`. -/
abbrev PIRMod : Scheme := spanGlued pirInclS3 pirInclS1

/-! ## The modification morphisms -/

theorem pirInclB3_over : pirInclB3 ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirMap2R) := by
  erw [pirInclB3, Category.assoc, pirι3v_over, spec_map_comp_ofHom, pirθ1_base] <;> rfl

theorem pirMod2_compat : pirInclB3 ≫ pirBlowup3Map ≫ pirι2r = pirInclB2 ≫ pirι2b := by
  erw [← Category.assoc, pirInclB3_over, pirInclB2]
  exact (reesAwayMapR_awayι pirB1 pirR pirB_mem2 pirR_mem2).trans
    (reesAwayMapL_awayι pirB1 pirR pirB_mem2 pirR_mem2).symm

/-- **`PIRMod2 → PIRBlowup2`**: the step-3 blow-up over the `r`-chart, the identity on the
`b`-chart. -/
def pirMod2ToBlowup2 : PIRMod2 ⟶ PIRBlowup2 :=
  spanDesc pirInclB3 pirInclB2 (pirBlowup3Map ≫ pirι2r) pirι2b pirMod2_compat

theorem pirInclS3_over :
    pirInclS3 ≫ pirMod2ToBlowup2 ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirMap1L) := by
  have hspan : spanι₁ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 =
      pirBlowup3Map ≫ pirι2r :=
    spanι₁_desc _ _ _ _ _
  have hchart : pirι3v ≫ spanι₁ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 ≫ pirBlowup2Map =
      Spec.map (CommRingCat.ofHom (pirBase3v.comp pirBase2r)) := by
    rw [← Category.assoc (spanι₁ pirInclB3 pirInclB2), hspan]
    erw [Category.assoc pirBlowup3Map, pirι2r_over, pirι3v_over_assoc, spec_map_comp_ofHom] <;> rfl
  erw [pirInclS3, Category.assoc, Category.assoc, hchart, spec_map_comp_ofHom, pirθ4_base] <;> rfl

theorem pirMod_compat :
    pirInclS3 ≫ pirMod2ToBlowup2 ≫ pirBlowup2Map ≫ pirι1a = pirInclS1 ≫ pirι1s := by
  erw [← Category.assoc pirMod2ToBlowup2, ← Category.assoc, pirInclS3_over, pirInclS1]
  exact (reesAwayMapL_awayι pirA pirS pirA_mem1 pirS_mem1).trans
    (reesAwayMapR_awayι pirA pirS pirA_mem1 pirS_mem1).symm

/-- **`PIRMod → PIRBlowup1`**: the modified `a`-chart over `D₊(aT)`, the identity on the `s`-chart. -/
def pirModToBlowup1 : PIRMod ⟶ PIRBlowup1 :=
  spanDesc pirInclS3 pirInclS1 (pirMod2ToBlowup2 ≫ pirBlowup2Map ≫ pirι1a) pirι1s pirMod_compat

/-- **The modification over `Spec S`**: `PIRMod → PIRBlowup1 → Spec S`. -/
def pirModToSubst : PIRMod ⟶ Spec (CommRingCat.of PIRS) := pirModToBlowup1 ≫ pirBlowup1Map

/-! ## The four final charts of the modification and the exact cover -/

/-- The four final genuine Rees charts in `PIRMod`. -/
def pirModι1 : Spec (CommRingCat.of PIR2b) ⟶ PIRMod :=
  spanι₂ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1
def pirModι2 : Spec (CommRingCat.of PIR3a) ⟶ PIRMod :=
  pirι3a ≫ spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1
def pirModι3 : Spec (CommRingCat.of PIR3v) ⟶ PIRMod :=
  pirι3v ≫ spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1
def pirModι4 : Spec (CommRingCat.of PIR1s) ⟶ PIRMod := spanι₂ pirInclS3 pirInclS1

instance : IsOpenImmersion pirModι1 := by unfold pirModι1; infer_instance
set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion pirModι2 := by
  letI : IsOpenImmersion (spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1) :=
    IsOpenImmersion.comp (spanι₁ pirInclB3 pirInclB2) (spanι₁ pirInclS3 pirInclS1)
  exact IsOpenImmersion.comp (reesAwayι pirA2 pirA_mem3)
    (spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1)
set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion pirModι3 := by
  letI : IsOpenImmersion (spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1) :=
    IsOpenImmersion.comp (spanι₁ pirInclB3 pirInclB2) (spanι₁ pirInclS3 pirInclS1)
  exact IsOpenImmersion.comp (reesAwayι pirV pirV_mem3)
    (spanι₁ pirInclB3 pirInclB2 ≫ spanι₁ pirInclS3 pirInclS1)
instance : IsOpenImmersion pirModι4 := by unfold pirModι4; infer_instance

/-- **The exact final open cover**: every point of the iterated Rees modification (exceptional
points of all three steps included) lies in one of the four final genuine Rees charts. -/
theorem pirMod_cover (x : PIRMod) :
    (∃ y, pirModι1 y = x) ∨ (∃ y, pirModι2 y = x) ∨ (∃ y, pirModι3 y = x) ∨
      (∃ y, pirModι4 y = x) := by
  rcases span_jointly_surjective pirInclS3 pirInclS1 x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases span_jointly_surjective pirInclB3 pirInclB2 y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases pirBlowup3_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inr (Or.inl ⟨w, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
    · exact Or.inl ⟨z, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨y, rfl⟩))

/-- The final charts over `Spec S`: each is `Spec` of the composite structure map. -/
theorem pirModι1_over : pirModι1 ≫ pirModToSubst =
    Spec.map (CommRingCat.ofHom (pirBase2b.comp pirBase1a)) := by
  rw [pirModι1, pirModToSubst, pirModToBlowup1]
  simp only [pirMod2ToBlowup2, Category.assoc, spanι₁_desc_assoc, spanι₂_desc_assoc, pirι2b_over_assoc, pirι1a_over]
  rw [spec_map_comp_ofHom]

theorem pirModι2_over : pirModι2 ≫ pirModToSubst =
    Spec.map (CommRingCat.ofHom (pirBase3a.comp (pirBase2r.comp pirBase1a))) := by
  rw [pirModι2, pirModToSubst, pirModToBlowup1]
  simp only [pirMod2ToBlowup2, Category.assoc, spanι₁_desc_assoc, pirι3a_over_assoc, pirι2r_over_assoc, pirι1a_over]
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]

theorem pirModι3_over : pirModι3 ≫ pirModToSubst =
    Spec.map (CommRingCat.ofHom (pirBase3v.comp (pirBase2r.comp pirBase1a))) := by
  rw [pirModι3, pirModToSubst, pirModToBlowup1]
  simp only [pirMod2ToBlowup2, Category.assoc, spanι₁_desc_assoc, pirι3v_over_assoc, pirι2r_over_assoc, pirι1a_over]
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]

theorem pirModι4_over : pirModι4 ≫ pirModToSubst = Spec.map (CommRingCat.ofHom pirBase1s) := by
  rw [pirModι4, pirModToSubst, pirModToBlowup1, spanι₂_desc_assoc, pirι1s_over]

/-- The glue conditions of the two replacement steps (the overlaps ARE actual pullbacks). -/
theorem pirMod_isPullback :
    IsPullback pirInclB3 pirInclB2 (spanι₁ pirInclB3 pirInclB2) (spanι₂ pirInclB3 pirInclB2) ∧
    IsPullback pirInclS3 pirInclS1 (spanι₁ pirInclS3 pirInclS1) (spanι₂ pirInclS3 pirInclS1) :=
  ⟨span_isPullback _ _, span_isPullback _ _⟩

end
end E11Paper1.Chart4

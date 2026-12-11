module

public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapGlue

@[expose] public section

/-!
# BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON, part 3: comparison with the EXISTING star gluing

* `bZeroSSFullToResolved : BZeroSSFullGlued ⟶ BZeroSecondSlopeResolved` (glued from the EXISTING
  chart embeddings `bZeroSSι`; the compatibility on EVERY ordered overlap, including the three
  noncentral pairs, is proved by factoring each overlap through the central chart `U3` and
  comparing ring maps after the injective embedding into `K`);
* `bZeroSSResolvedToFull` in the opposite direction (from the three star gluing steps);
* they are mutually inverse: `bZeroSSFullIso : BZeroSSFullGlued ≅ BZeroSecondSlopeResolved`,
  with `bZeroSSFullι c ≫ iso.hom = bZeroSSι c` for EVERY chart;
* hence in the EXISTING scheme `BZeroSecondSlopeResolved`, for EVERY ordered pair `(i, j)` the
  intersection of the chart embeddings `bZeroSSι i`, `bZeroSSι j` is the principal open
  `U_i[1/g i j]` (an actual `IsPullback` square), in particular
  `U1 ∩ U2 = D(a q)`, `U1 ∩ U4 = D(b q)`, `U2 ∩ U4 = D(p c)`;
* compatibility of the iso with `bZeroSSToQuadChart`, the parameter `s`, the original `t`,
  the global pencil map and the literal `s = 0` fibre.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Ring-level comparison of the outer embeddings with the existing overlaps -/

theorem ssPhi_arm (e : BZeroSSArm) : ssPhi e.chart = ssArmToKₐ e := by cases e <;> rfl

theorem ssArm_kLoc_eq (e : BZeroSSArm) (hu : IsUnit (ssArmToK e (ssX e.slope))) :
    kLoc (ssArmToK e) (ssX e.slope) hu =
      (ssArm3ToK e).comp (bZeroSSArmOverlapEquiv e).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ssX e.slope : BZeroSSChartRing e.chart))
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, kLoc_algebraMap]
  rfl

/-- On the existing overlap `U3 → U_arm[1/·]`, the embedding into `K` is the localization map. -/
theorem ssArm_kLoc_U3ToArm (e : BZeroSSArm) (hu : IsUnit (ssArmToK e (ssX e.slope))) :
    (kLoc (ssArmToK e) (ssX e.slope) hu).comp (bZeroSSU3ToArm e).toRingHom =
      algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing := by
  rw [ssArm_kLoc_eq]
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe]
  rw [← bZeroSSArmOverlapEquiv_symm_algebraMap, RingEquiv.apply_symm_apply,
    ssArm3ToK_algebraMap]

/-- The restriction `U_arm[1/slope] → U_arm[1/g arm j]` when the slope divides `g arm j`. -/
def ssRes (e : BZeroSSArm) (j : BZeroSSChart)
    (h : (ssX e.slope : BZeroSSChartRing e.chart) ∣ ssG e.chart j) :
    SSArmAway e →+* Localization.Away (ssG e.chart j) :=
  IsLocalization.Away.lift (ssX e.slope : BZeroSSChartRing e.chart)
    (g := algebraMap _ (Localization.Away (ssG e.chart j)))
    (IsLocalization.Away.isUnit_of_dvd _ h)

theorem ssRes_algebraMap (e : BZeroSSArm) (j : BZeroSSChart) (h) (a : BZeroSSChartRing e.chart) :
    ssRes e j h (algebraMap _ _ a) = algebraMap _ _ a :=
  IsLocalization.Away.lift_eq _ _ a

theorem ssLoc2_ssRes (e : BZeroSSArm) (j : BZeroSSChart) (h)
    (hu : IsUnit (ssArmToK e (ssX e.slope))) :
    (ssLoc2 e.chart j).comp (ssRes e j h) = kLoc (ssArmToK e) (ssX e.slope) hu := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ssX e.slope : BZeroSSChartRing e.chart))
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, kLoc_algebraMap, ssRes_algebraMap, ssLoc2_algebraMap, ssPhi_arm]
  rfl

theorem ssArmToK_slope_isUnit (e : BZeroSSArm) : IsUnit (ssArmToK e (ssX e.slope)) := by
  have := ssPhi_ssH_isUnit e.chart {(⟨e.slope.val - 1, by cases e <;> decide⟩ : Fin 3)}
  rw [ssH, Finset.prod_singleton, ssPhi_arm] at this
  cases e <;> exact this

/-- **Factorization of an outer-chart overlap through `U3`.** -/
theorem ssArm_factor (e : BZeroSSArm) (j : BZeroSSChart)
    (h : (ssX e.slope : BZeroSSChartRing e.chart) ∣ ssG e.chart j) :
    (ssLoc2 e.chart j).comp ((ssRes e j h).comp (bZeroSSU3ToArm e).toRingHom) =
        algebraMap _ _ ∧
      bZeroSSGlueInput.f e.chart j ≫ bZeroSSι e.chart =
        Spec.map (CommRingCat.ofHom ((ssRes e j h).comp (bZeroSSU3ToArm e).toRingHom)) ≫
          bZeroSSι .u3 := by
  constructor
  · rw [← RingHom.comp_assoc, ssLoc2_ssRes e j h (ssArmToK_slope_isUnit e), ssArm_kLoc_U3ToArm]
  · have hf : bZeroSSGlueInput.f e.chart j =
        Spec.map (CommRingCat.ofHom (ssRes e j h)) ≫ bZeroSSInclArm e := by
      rw [bZeroSSInclArm, spec_map_comp_ofHom]
      change Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing e.chart) (Localization.Away (ssG e.chart j)))) = _
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (RingHom.ext fun a => (ssRes_algebraMap e j h a).symm)
    have hu : Spec.map (CommRingCat.ofHom (ssRes e j h)) ≫ bZeroSSInclU3 e =
        Spec.map (CommRingCat.ofHom ((ssRes e j h).comp (bZeroSSU3ToArm e).toRingHom)) := by
      erw [bZeroSSInclU3_eq, spec_map_comp_ofHom] <;> rfl
    exact (congrArg (fun g => g ≫ bZeroSSι e.chart) hf).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun g => Spec.map (CommRingCat.ofHom (ssRes e j h)) ≫ g)
          (bZeroSS_glue_condition e).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ bZeroSSι .u3) hu))))

/-- **Every off-diagonal overlap embeds into `U3` compatibly with `K`** (no hand checks). -/
theorem ssFactor (i j : BZeroSSChart) (hij : i ≠ j) :
    ∃ θ : BZeroSSChartRing .u3 →+* Localization.Away (ssG i j),
      (ssLoc2 i j).comp θ = algebraMap _ _ ∧
      bZeroSSGlueInput.f i j ≫ bZeroSSι i = Spec.map (CommRingCat.ofHom θ) ≫ bZeroSSι .u3 := by
  cases i
  · have h : (ssX 3 : BZeroSSChartRing .u1) ∣ ssG .u1 j := by
      cases j
      · exact absurd rfl hij
      · exact Dvd.intro_left _ rfl
      · exact dvd_refl _
      · exact Dvd.intro_left _ rfl
    exact ⟨_, ssArm_factor .u1 j h⟩
  · have h : (ssX 2 : BZeroSSChartRing .u2) ∣ ssG .u2 j := by
      cases j
      · exact Dvd.intro_left _ rfl
      · exact absurd rfl hij
      · exact dvd_refl _
      · exact Dvd.intro _ rfl
    exact ⟨_, ssArm_factor .u2 j h⟩
  · refine ⟨algebraMap _ _, ?_, rfl⟩
    refine RingHom.ext fun x => ?_
    exact ssLoc2_algebraMap .u3 j x
  · have h : (ssX 2 : BZeroSSChartRing .u4) ∣ ssG .u4 j := by
      cases j
      · exact Dvd.intro_left _ rfl
      · exact Dvd.intro _ rfl
      · exact dvd_refl _
      · exact absurd rfl hij
    exact ⟨_, ssArm_factor .u4 j h⟩

/-- **The existing chart embeddings agree on EVERY ordered overlap of the full datum.** -/
theorem ssFull_compat (i j : BZeroSSChart) :
    bZeroSSGlueInput.glueData.f i j ≫ bZeroSSι i =
      (bZeroSSGlueInput.glueData.t i j ≫ bZeroSSGlueInput.glueData.f j i) ≫ bZeroSSι j := by
  by_cases hij : i = j
  · subst hij
    change bZeroSSGlueInput.f i i ≫ _ = (bZeroSSGlueInput.t i i ≫ bZeroSSGlueInput.f i i) ≫ _
    erw [bZeroSSGlueInput.t_self, Category.id_comp]
  · obtain ⟨θ, hθ, hf⟩ := ssFactor i j hij
    obtain ⟨θ', hθ', hf'⟩ := ssFactor j i (Ne.symm hij)
    change bZeroSSGlueInput.f i j ≫ _ = (bZeroSSGlueInput.t i j ≫ bZeroSSGlueInput.f j i) ≫ _
    have hring : θ = (bZeroSSGlueInput.tau i j).toRingHom.comp θ' := by
      refine RingHom.ext fun x => ?_
      apply ssLoc2_injective i j
      change ssLoc2 i j (θ x) = ssLoc2 i j (bZeroSSGlueInput.tau i j (θ' x))
      exact (RingHom.congr_fun hθ x).trans ((RingHom.congr_fun hθ' x).symm.trans
        (bZeroSSGlueInput.loc2_tau i j (θ' x)).symm)
    have ht : bZeroSSGlueInput.t i j =
        Spec.map (CommRingCat.ofHom (bZeroSSGlueInput.tau i j).toRingHom) := rfl
    have hm : Spec.map (CommRingCat.ofHom θ) =
        bZeroSSGlueInput.t i j ≫ Spec.map (CommRingCat.ofHom θ') := by
      erw [ht, spec_map_comp_ofHom, ← hring] <;> rfl
    exact hf.trans ((congrArg (fun g => g ≫ bZeroSSι .u3) hm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun g => bZeroSSGlueInput.t i j ≫ g) hf'.symm).trans
          (Category.assoc _ _ _).symm)))

/-- The comparison morphism from the full gluing to the EXISTING star gluing. -/
def bZeroSSFullToResolved : BZeroSSFullGlued ⟶ BZeroSecondSlopeResolved :=
  glueCompatibleMorphisms bZeroSSGlueInput.glueData (fun c => bZeroSSι c) ssFull_compat

@[reassoc]
theorem bZeroSSFullι_toResolved (c : BZeroSSChart) :
    bZeroSSFullι c ≫ bZeroSSFullToResolved = bZeroSSι c :=
  ι_glueCompatibleMorphisms bZeroSSGlueInput.glueData _ _ c

/-! ## The inverse morphism, from the three star gluing steps -/

theorem ssArm_tau_eq (e : BZeroSSArm) :
    ∀ x : BZeroSSChartRing .u3, ssLoc2 e.chart .u3 (bZeroSSGlueInput.tau e.chart .u3
      (algebraMap (BZeroSSChartRing .u3) (Localization.Away (ssG .u3 e.chart)) x)) =
        algebraMap _ BZeroSSTorusRing x := by
  intro x
  exact (bZeroSSGlueInput.loc2_tau e.chart .u3 _).trans (ssLoc2_algebraMap .u3 e.chart x)

/-- The full-gluing chart embeddings satisfy the star glue conditions. -/
theorem ssFull_star_condition (e : BZeroSSArm) :
    bZeroSSInclU3 e ≫ bZeroSSFullι .u3 = bZeroSSInclArm e ≫ bZeroSSFullι e.chart := by
  have hg := bZeroSSGlueInput.glue_condition e.chart .u3
  have key : ∀ x : BZeroSSChartRing .u3,
      kLoc (ssArmToK e) (ssX e.slope) (ssArmToK_slope_isUnit e) (bZeroSSU3ToArm e x) =
        algebraMap _ BZeroSSTorusRing x :=
    fun x => RingHom.congr_fun (ssArm_kLoc_U3ToArm e (ssArmToK_slope_isUnit e)) x
  cases e
  · have hring : (bZeroSSU3ToArm .u1).toRingHom =
        (bZeroSSGlueInput.tau .u1 .u3).toRingHom.comp
          (algebraMap (BZeroSSChartRing .u3) (Localization.Away (ssG .u3 .u1))) := by
      refine RingHom.ext fun x => ?_
      apply ssLoc2_injective .u1 .u3
      exact (key x).trans (ssArm_tau_eq .u1 x).symm
    erw [bZeroSSInclU3_eq, hring, ← spec_map_comp_ofHom]
    exact hg
  · have hring : (bZeroSSU3ToArm .u2).toRingHom =
        (bZeroSSGlueInput.tau .u2 .u3).toRingHom.comp
          (algebraMap (BZeroSSChartRing .u3) (Localization.Away (ssG .u3 .u2))) := by
      refine RingHom.ext fun x => ?_
      apply ssLoc2_injective .u2 .u3
      exact (key x).trans (ssArm_tau_eq .u2 x).symm
    erw [bZeroSSInclU3_eq, hring, ← spec_map_comp_ofHom]
    exact hg
  · have hring : (bZeroSSU3ToArm .u4).toRingHom =
        (bZeroSSGlueInput.tau .u4 .u3).toRingHom.comp
          (algebraMap (BZeroSSChartRing .u3) (Localization.Away (ssG .u3 .u4))) := by
      refine RingHom.ext fun x => ?_
      apply ssLoc2_injective .u4 .u3
      exact (key x).trans (ssArm_tau_eq .u4 x).symm
    erw [bZeroSSInclU3_eq, hring, ← spec_map_comp_ofHom]
    exact hg

def bZeroSSGlued32ToFull : BZeroSSGlued32 ⟶ BZeroSSFullGlued :=
  spanDesc _ _ (bZeroSSFullι .u3) (bZeroSSFullι .u2) (ssFull_star_condition .u2)

def bZeroSSGlued321ToFull : BZeroSSGlued321 ⟶ BZeroSSFullGlued :=
  spanDesc _ _ bZeroSSGlued32ToFull (bZeroSSFullι .u1) (by
    rw [bZeroSSInclU3to32, Category.assoc, bZeroSSGlued32ToFull, spanι₁_desc]
    exact ssFull_star_condition .u1)

/-- The comparison morphism from the EXISTING star gluing to the full gluing. -/
def bZeroSSResolvedToFull : BZeroSecondSlopeResolved ⟶ BZeroSSFullGlued :=
  spanDesc _ _ bZeroSSGlued321ToFull (bZeroSSFullι .u4) (by
    rw [bZeroSSInclU3to321, Category.assoc, Category.assoc, bZeroSSGlued321ToFull, spanι₁_desc,
      bZeroSSGlued32ToFull, spanι₁_desc]
    exact ssFull_star_condition .u4)

@[reassoc]
theorem bZeroSSι_toFull (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSResolvedToFull = bZeroSSFullι c := by
  cases c <;>
  simp only [bZeroSSι, bZeroSSResolvedToFull, bZeroSSGlued321ToFull, bZeroSSGlued32ToFull,
    Category.assoc, spanι₁_desc, spanι₂_desc]

theorem bZeroSSFull_hom_ext {Z : Scheme} (a b : BZeroSSFullGlued ⟶ Z)
    (h : ∀ c, bZeroSSFullι c ≫ a = bZeroSSFullι c ≫ b) : a = b := by
  apply bZeroSSGlueInput.glueData.openCover.hom_ext
  intro c
  exact h c

theorem bZeroSSResolved_hom_ext {Z : Scheme} (a b : BZeroSecondSlopeResolved ⟶ Z)
    (h : ∀ c, bZeroSSι c ≫ a = bZeroSSι c ≫ b) : a = b := by
  apply span_hom_ext
  · apply span_hom_ext
    · apply span_hom_ext
      · simpa [bZeroSSι, Category.assoc] using h .u3
      · simpa [bZeroSSι, Category.assoc] using h .u2
    · simpa [bZeroSSι, Category.assoc] using h .u1
  · simpa [bZeroSSι, Category.assoc] using h .u4

/-- **The full four-chart gluing is isomorphic to the EXISTING `BZeroSecondSlopeResolved`.** -/
def bZeroSSFullIso : BZeroSSFullGlued ≅ BZeroSecondSlopeResolved where
  hom := bZeroSSFullToResolved
  inv := bZeroSSResolvedToFull
  hom_inv_id := bZeroSSFull_hom_ext _ _ fun c => by
    rw [bZeroSSFullι_toResolved_assoc, bZeroSSι_toFull, Category.comp_id]
  inv_hom_id := bZeroSSResolved_hom_ext _ _ fun c => by
    rw [bZeroSSι_toFull_assoc, bZeroSSFullι_toResolved, Category.comp_id]

/-- **The iso commutes with EVERY chart embedding.** -/
theorem bZeroSSFullIso_ι (c : BZeroSSChart) : bZeroSSFullι c ≫ bZeroSSFullIso.hom = bZeroSSι c :=
  bZeroSSFullι_toResolved c

theorem bZeroSSFullIso_inv_ι (c : BZeroSSChart) :
    bZeroSSι c ≫ bZeroSSFullIso.inv = bZeroSSFullι c :=
  bZeroSSι_toFull c

/-! ## All-pair intersections in the EXISTING scheme -/

/-- **Every ordered pair of whole charts of the EXISTING `BZeroSecondSlopeResolved` intersects in
the principal open `U_i[1/g i j]`** (actual pullback square of `bZeroSSι i`, `bZeroSSι j`). -/
theorem bZeroSSResolved_overlap_isPullback (i j : BZeroSSChart) :
    IsPullback (bZeroSSFullOverlapIncl i j) (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i)
      (bZeroSSι i) (bZeroSSι j) := by
  have h := bZeroSSFull_overlap_isPullback i j
  rw [← bZeroSSFullIso_ι i, ← bZeroSSFullIso_ι j]
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) bZeroSSFullIso (by simp) (by simp)
    (by simp) (by simp)

/-- The overlap open `U_i[1/g i j] ⊆ U_i` lands in the EXISTING scheme compatibly from both
sides (glue condition in `BZeroSecondSlopeResolved`). -/
theorem bZeroSSResolved_overlap_condition (i j : BZeroSSChart) :
    bZeroSSFullOverlapIncl i j ≫ bZeroSSι i =
      (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i) ≫ bZeroSSι j :=
  ssFull_compat i j

/-! ## Compatibility with the actual maps -/

/-- The fully glued scheme's own glued morphism to `Spec S` (from the K-compatible chart maps). -/
def bZeroSSFullToSubst : BZeroSSFullGlued ⟶ Spec (CommRingCat.of BZeroSecondSlopeSubstRing) :=
  bZeroSSGlueInput.desc ((algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing).comp
    (bZeroSSFromSubst .u3).toRingHom) (fun c => (bZeroSSFromSubst c).toRingHom) ssPhi_comp_fromSubst

/-- **The iso commutes with the maps to `Spec S`.** -/
theorem bZeroSSFullIso_toSubst : bZeroSSFullIso.hom ≫ bZeroSSToSubst = bZeroSSFullToSubst := by
  apply bZeroSSFull_hom_ext
  intro c
  erw [← Category.assoc, bZeroSSFullIso_ι, bZeroSSι_toSubst, bZeroSSFullToSubst, bZeroSSFullι,
    KGlueInput.ι_desc] <;> rfl

/-- The map of the full gluing to the SAME actual second-slope quadratic chart. -/
def bZeroSSFullToQuadChart : BZeroSSFullGlued ⟶ BZeroChart1QuadChart .secondSlope :=
  bZeroSSFullToSubst ≫
    Spec.map (CommRingCat.ofHom bZeroSecondSlopeSubstEquiv.toRingEquiv.toRingHom)

/-- **The iso commutes with `bZeroSSToQuadChart`.** -/
theorem bZeroSSFullIso_toQuadChart :
    bZeroSSFullIso.hom ≫ bZeroSSToQuadChart = bZeroSSFullToQuadChart := by
  rw [bZeroSSToQuadChart, ← Category.assoc, bZeroSSFullIso_toSubst, bZeroSSFullToQuadChart]

theorem bZeroSSFullι_toQuadChart (c : BZeroSSChart) :
    bZeroSSFullι c ≫ bZeroSSFullToQuadChart =
      Spec.map (CommRingCat.ofHom (bZeroSSFromQuad c).toRingHom) := by
  rw [← bZeroSSFullIso_toQuadChart, ← Category.assoc, bZeroSSFullIso_ι, bZeroSSι_toQuadChart]

/-- **The iso commutes with the new parameter `s`.** -/
theorem bZeroSSFullIso_parameter (c : BZeroSSChart) :
    bZeroSSFullι c ≫ bZeroSSFullIso.hom ≫ bZeroSSParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (Ideal.Quotient.mk _ (bZeroSSToric c 3) : BZeroSSChartRing c))) := by
  rw [← Category.assoc, bZeroSSFullIso_ι, bZeroSSι_parameter]

/-- **The full original `t = s²` through `OriginalPencilGlobalFamily` on the full gluing.** -/
theorem bZeroSSFull_literal_square :
    bZeroSSFullIso.hom ≫ bZeroSSToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroSSFullIso.hom ≫ bZeroSSParameter ≫ bZeroIncidenceSquareParameter := by
  rw [bZeroSS_literal_square]

/-- **The iso commutes with the map to the global pencil family on each chart.** -/
theorem bZeroSSFullIso_toGlobal (c : BZeroSSChart) :
    bZeroSSFullι c ≫ bZeroSSFullIso.hom ≫ bZeroSSToGlobal =
      Spec.map (CommRingCat.ofHom (bZeroSSOriginalHom c)) ≫ bZeroIncidenceGlueData.ι .x0 ≫
        bZeroIncidenceGluedToGlobal := by
  rw [← Category.assoc, bZeroSSFullIso_ι, bZeroSSι_toGlobal]

/-- **The literal `s = 0` fibre of the full gluing** is identified with that of the EXISTING
scheme: pulling back along the iso gives an iso of the actual fibre pullbacks. -/
def bZeroSSFullZeroFiberIso :
    pullback (bZeroSSFullIso.hom ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ≅
      BZeroSSZeroFiber :=
  asIso (pullback.map _ _ _ _ bZeroSSFullIso.hom (𝟙 _) (𝟙 _) (by simp) (by simp))

end
end E11Paper1.Chart4

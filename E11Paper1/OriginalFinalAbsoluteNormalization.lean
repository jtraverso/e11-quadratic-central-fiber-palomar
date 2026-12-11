module

public import E11Paper1.OriginalFinalReesNormalizationComparison
public import E11Paper1.OriginalSmoothAwayRoot

@[expose] public section

namespace E11Paper1
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace OriginalFinalAbsoluteNormalization
open OriginalFinalNormalizationCharts (Base targetOpen targetOpen_affine)
open OriginalFinalRelativeNormalization (Normalization toQuadratic)
open OriginalSmoothLaurentBase (sectionEmbedding sectionEmbedding_injective)

/-- The absolute normalization ring of an original target chart. -/
abbrev AbsoluteRing (i : OriginalReducedCoverIndex) :=
  CommRingCat.of (integralClosure (Base i) (FractionRing (Base i)))

abbrev baseMap (i : OriginalReducedCoverIndex) : Base i ⟶ AbsoluteRing i :=
  CommRingCat.ofHom (algebraMap (Base i) _)

/-- The smooth target rings already contain their integral total fractions. -/
theorem smooth_baseMap_isIso (i : Fin 10) : IsIso (baseMap (some i)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    exact IsFractionRing.injective (Base (some i)) (FractionRing (Base (some i)))
      (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha⟩ := OriginalSmoothTargetRootExtension.base_fraction_lifts i
      (OriginalSmoothAwayRoot.away_closed i) z hz
    exact ⟨a, Subtype.ext ha⟩

/-- The section comparison on every original chart, including the exceptional one. -/
def absoluteSections (i : OriginalReducedCoverIndex) :
    Γ(Normalization, toQuadratic ⁻¹ᵁ targetOpen i) ≅ AbsoluteRing i :=
  match i with
  | none => OriginalExceptionalIntegralLift.absoluteSections
  | some j => OriginalSmoothAwayRoot.absoluteSections j

theorem absoluteSections_over_base (i : OriginalReducedCoverIndex) :
    toQuadratic.app (targetOpen i) ≫ (absoluteSections i).hom = baseMap i := by
  cases i with
  | none => exact OriginalExceptionalIntegralLift.absoluteSections_over_base
  | some j =>
    exact OriginalFinalNormalizationCharts.absoluteSections_over_base (some j)
      (sectionEmbedding j) (sectionEmbedding_injective j)
      (OriginalSmoothTargetRootExtension.integral_fraction_lifts j
        (OriginalSmoothAwayRoot.away_closed j))

/-- The actual open of the glued normalization is the spectrum of the
absolute normalization ring. -/
def absoluteChart (i : OriginalReducedCoverIndex) :
    (toQuadratic ⁻¹ᵁ targetOpen i).toScheme ≅ Spec (AbsoluteRing i) :=
  ((targetOpen_affine i).preimage toQuadratic).isoSpec ≪≫
    Scheme.Spec.mapIso (absoluteSections i).symm.op

theorem absoluteChart_over_base (i : OriginalReducedCoverIndex) :
    (absoluteChart i).hom ≫ Spec.map (baseMap i) =
      (toQuadratic ∣_ targetOpen i) ≫ (targetOpen_affine i).isoSpec.hom := by
  rw [absoluteChart, Iso.trans_hom]
  change (toQuadratic ⁻¹ᵁ targetOpen i).toSpecΓ ≫
      Spec.map (absoluteSections i).inv ≫ Spec.map (baseMap i) =
      (toQuadratic ∣_ targetOpen i) ≫ (targetOpen i).toSpecΓ
  rw [← Spec.map_comp, ← absoluteSections_over_base, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact Scheme.Opens.toSpecΓ_naturality _ _

/-- Over each entire smooth chart the normalization map is an isomorphism. -/
theorem smooth_restrict_isIso (i : Fin 10) : IsIso (toQuadratic ∣_ targetOpen (some i)) := by
  letI := smooth_baseMap_isIso i
  rw [← isIso_comp_right_iff _ (targetOpen_affine (some i)).isoSpec.hom,
    ← absoluteChart_over_base]
  infer_instance

/-- The same holds on any open contained in an original smooth chart. -/
theorem restrict_isIso_of_le_smooth (i : Fin 10) {V : OriginalPencilGlobalQuadraticFamily.Opens}
    (hV : V ≤ targetOpen (some i)) : IsIso (toQuadratic ∣_ V) := by
  let U := targetOpen (some i)
  letI : IsIso (toQuadratic ∣_ U) := smooth_restrict_isIso i
  have h : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hV]
  let e := morphismRestrictRestrict toQuadratic U (U.ι ⁻¹ᵁ V) ≪≫
    morphismRestrictEq toQuadratic h
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (inferInstanceAs (IsIso ((toQuadratic ∣_ U) ∣_ (U.ι ⁻¹ᵁ V))))

/-- On each full overlap of distinct original charts, the common normalization
is canonically identified with the original overlap itself. -/
theorem overlap_restrict_isIso {i j : OriginalReducedCoverIndex} (h : i ≠ j) :
    IsIso (toQuadratic ∣_ (targetOpen i ⊓ targetOpen j)) := by
  cases i with
  | some k => exact restrict_isIso_of_le_smooth k inf_le_left
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some k => exact restrict_isIso_of_le_smooth k inf_le_right

/-- Two maps into an entire distinct-chart overlap of the normalization agree
as soon as their maps to the original overlap agree. -/
theorem overlap_hom_ext {i j : OriginalReducedCoverIndex} (h : i ≠ j)
    {X : Scheme} {f g : X ⟶ (toQuadratic ⁻¹ᵁ (targetOpen i ⊓ targetOpen j)).toScheme}
    (e : f ≫ (toQuadratic ∣_ (targetOpen i ⊓ targetOpen j)) =
      g ≫ (toQuadratic ∣_ (targetOpen i ⊓ targetOpen j))) : f = g := by
  letI := overlap_restrict_isIso h
  exact (cancel_mono _).mp e

/-- Each absolute chart embeds in the actual global normalization. -/
def chartι (i : OriginalReducedCoverIndex) : Spec (AbsoluteRing i) ⟶ Normalization :=
  (absoluteChart i).inv ≫ (toQuadratic ⁻¹ᵁ targetOpen i).ι

instance (i : OriginalReducedCoverIndex) : IsOpenImmersion (chartι i) := by
  unfold chartι
  infer_instance

theorem chart_cover (x : Normalization) : ∃ i y, chartι i y = x := by
  obtain ⟨i, y, hy⟩ := OriginalFinalNormalizationCharts.chart_cover (toQuadratic x)
  have hx : toQuadratic x ∈ targetOpen i := by
    change toQuadratic x ∈ OriginalFinalNormalizationCharts.chart i ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact ⟨y, hy⟩
  let z : toQuadratic ⁻¹ᵁ targetOpen i := ⟨x, hx⟩
  refine ⟨i, (absoluteChart i).hom z, ?_⟩
  change ((absoluteChart i).hom ≫ (absoluteChart i).inv ≫
    (toQuadratic ⁻¹ᵁ targetOpen i).ι) z = x
  rw [Iso.hom_inv_id_assoc]
  rfl

abbrev overlap (i j : OriginalReducedCoverIndex) :=
  (toQuadratic ⁻¹ᵁ targetOpen i) ⊓ (toQuadratic ⁻¹ᵁ targetOpen j)

/-- The legs to the absolute charts are the restrictions of the actual
normalization to the full intersection. -/
def overlapLeft (i j : OriginalReducedCoverIndex) :
    (overlap i j).toScheme ⟶ Spec (AbsoluteRing i) :=
  Normalization.homOfLE (show overlap i j ≤ toQuadratic ⁻¹ᵁ targetOpen i from inf_le_left) ≫
    (absoluteChart i).hom

def overlapRight (i j : OriginalReducedCoverIndex) :
    (overlap i j).toScheme ⟶ Spec (AbsoluteRing j) :=
  Normalization.homOfLE (show overlap i j ≤ toQuadratic ⁻¹ᵁ targetOpen j from inf_le_right) ≫
    (absoluteChart j).hom

/-- The overlap with these absolute legs is the actual product fiber of the
two affine charts over the global normalization. -/
theorem overlap_isPullback (i j : OriginalReducedCoverIndex) :
    IsPullback (overlapLeft i j) (overlapRight i j) (chartι i) (chartι j) := by
  refine (isPullback_opens_inf (toQuadratic ⁻¹ᵁ targetOpen i)
    (toQuadratic ⁻¹ᵁ targetOpen j)).of_iso (Iso.refl _) (absoluteChart i)
      (absoluteChart j) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [overlapLeft]
  · simp [overlapRight]
  · simp [chartι]
  · simp [chartι]

def sectorTarget (i : OriginalReducedCoverIndex) :
    OriginalFinalSectors.Model i ⟶ (targetOpen i).toScheme :=
  (OriginalFinalSectors.member i).toTarget ≫
    (OriginalFinalNormalizationCharts.specIso i).inv ≫
    IsOpenImmersion.lift (targetOpen i).ι (OriginalFinalNormalizationCharts.chart i)
      (by
        rw [← Scheme.Hom.coe_opensRange (targetOpen i).ι, Scheme.Opens.opensRange_ι,
          ← Scheme.Hom.coe_opensRange (OriginalFinalNormalizationCharts.chart i),
          ← Scheme.Hom.image_top_eq_opensRange])

@[reassoc] private theorem sectorTarget_ι (i : OriginalReducedCoverIndex) :
    sectorTarget i ≫ (targetOpen i).ι = OriginalFinalSectors.toGlobalQuadratic i := by
  simp [sectorTarget, Category.assoc, OriginalFinalSectors.toGlobalQuadratic, OriginalFinalNormalizationCharts.chart]

def sectorToOpen (i : OriginalReducedCoverIndex) :
    OriginalFinalSectors.Model i ⟶ (toQuadratic ⁻¹ᵁ targetOpen i).toScheme :=
  (isPullback_morphismRestrict toQuadratic (targetOpen i)).flip.lift
    (OriginalFinalGlobalGlue.ι i ≫ OriginalFinalRelativeNormalization.refinement)
    (sectorTarget i) (by
      rw [Category.assoc, OriginalFinalRelativeNormalization.refinement_factor,
        OriginalFinalGlobalGlue.ι_toGlobalQuadratic, sectorTarget_ι])

/-- The refinement on the actual exceptional, retained Rees and generic
toroidal sectors, with codomain the corresponding absolute chart. -/
def sectorRefinement (i : OriginalReducedCoverIndex) :
    OriginalFinalSectors.Model i ⟶ Spec (AbsoluteRing i) :=
  sectorToOpen i ≫ (absoluteChart i).hom

@[reassoc] theorem sectorRefinement_global (i : OriginalReducedCoverIndex) :
    sectorRefinement i ≫ chartι i =
      OriginalFinalGlobalGlue.ι i ≫ OriginalFinalRelativeNormalization.refinement := by
  simp only [sectorRefinement, chartι, Category.assoc, Iso.hom_inv_id_assoc]
  exact (isPullback_morphismRestrict toQuadratic (targetOpen i)).flip.lift_fst _ _ _

@[reassoc] theorem sectorRefinement_over_base (i : OriginalReducedCoverIndex) :
    sectorRefinement i ≫ Spec.map (baseMap i) = sectorTarget i ≫ (targetOpen_affine i).isoSpec.hom := by
  rw [sectorRefinement, Category.assoc, absoluteChart_over_base, ← Category.assoc]
  exact congrArg (fun f => f ≫ (targetOpen_affine i).isoSpec.hom)
    ((isPullback_morphismRestrict toQuadratic (targetOpen i)).flip.lift_snd _ _ _)

theorem sectorRefinement_parameter (i : OriginalReducedCoverIndex) :
    sectorRefinement i ≫ chartι i ≫ OriginalFinalRelativeNormalization.parameter =
      OriginalFinalSectors.parameter i := by
  rw [sectorRefinement_global_assoc,
    OriginalFinalRelativeNormalization.refinement_parameter, OriginalFinalGlobalGlue.ι_parameter]

/-- The certified refinements agree on the full intersections of their
actual source sectors. -/
theorem sectorRefinement_overlap (i j : OriginalReducedCoverIndex) :
    OriginalFinalGluePairs.leg i j ≫ sectorRefinement i ≫ chartι i =
      (OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i ≫
        sectorRefinement j ≫ chartι j := by
  simp only [sectorRefinement_global, ← Category.assoc]
  exact congrArg (fun f => f ≫ OriginalFinalRelativeNormalization.refinement)
    (OriginalFinalGlobalGlue.overlap_isPullback i j).w

/-- The full overlap identifies with the original overlap, over the base. -/
def overlapIso {i j : OriginalReducedCoverIndex} (h : i ≠ j) :
    (overlap i j).toScheme ≅ (targetOpen i ⊓ targetOpen j).toScheme :=
  let f : (overlap i j).toScheme ⟶ (targetOpen i ⊓ targetOpen j).toScheme :=
    toQuadratic ∣_ (targetOpen i ⊓ targetOpen j)
  letI : IsIso f := overlap_restrict_isIso h
  asIso f

/-- The source comparison on an actual overlap lifts to the same full
overlap of the absolute charts, with the two certified refinement legs. -/
def sectorOverlap (i j : OriginalReducedCoverIndex) :
    OriginalFinalGluePairs.Overlap i j ⟶ (overlap i j).toScheme :=
  (overlap_isPullback i j).lift
    (OriginalFinalGluePairs.leg i j ≫ sectorRefinement i)
    ((OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i ≫ sectorRefinement j)
    (by simpa only [Category.assoc] using sectorRefinement_overlap i j)

@[reassoc] theorem sectorOverlap_left (i j : OriginalReducedCoverIndex) :
    sectorOverlap i j ≫ overlapLeft i j = OriginalFinalGluePairs.leg i j ≫ sectorRefinement i :=
  (overlap_isPullback i j).lift_fst _ _ _

@[reassoc] theorem sectorOverlap_right (i j : OriginalReducedCoverIndex) :
    sectorOverlap i j ≫ overlapRight i j =
      (OriginalFinalGluePairs.pair i j).hom ≫ OriginalFinalGluePairs.leg j i ≫ sectorRefinement j :=
  (overlap_isPullback i j).lift_snd _ _ _

/-- The absolute-chart refinement retains the certified Rees comparison in sector 1. -/
theorem first_sectorRefinement :
    sectorRefinement (some 0) ≫ chartι (some 0) =
      OriginalFinalRetainedNormalization.firstRefinement ≫ OriginalFinalReesNormalizationComparison.first := by
  rw [sectorRefinement_global, OriginalFinalReesNormalizationComparison.first_refinement]

/-- The absolute-chart refinement retains the certified Rees comparison in sector 4. -/
theorem fourth_sectorRefinement :
    sectorRefinement (some 3) ≫ chartι (some 3) =
      OriginalFinalRetainedNormalization.fourthRefinement ≫ OriginalFinalReesNormalizationComparison.fourth := by
  rw [sectorRefinement_global, OriginalFinalReesNormalizationComparison.fourth_refinement]

/-- The map to the original pencil factors through the literal square base
change, with the same root parameter on the global normalization. -/
theorem literal_square :
    (toQuadratic ≫ originalPencilGlobalQuadraticProjection) ≫ originalPencilGlobalFamilyParameter =
      OriginalFinalRelativeNormalization.parameter ≫ bZeroIncidenceSquareParameter := by
  rw [OriginalFinalRelativeNormalization.parameter, Category.assoc, Category.assoc,
    originalPencilGlobalQuadratic_literal_square]

end OriginalFinalAbsoluteNormalization
end
end E11Paper1

module

public import E11Paper1.Chart4.BZeroSparseResolutionFiber
public import E11Paper1.SmoothPatternGlobalRayIdeals
public import E11Paper1.IdealSheafFiniteProducts

@[expose] public section

/-!
# SPARSE-GLOBAL-COMPONENT-DESCENT, part 1 (SG1): the ten global component ideal sheaves

On the EXISTING glued scheme `BZeroSparseResolved = bZeroSpGlueInput.glued` (the genuine
`KGlueInput.glueData` of the eight whole sparse charts), every ray `r : BZeroSpRay` gets an actual
global ideal-sheaf datum, defined as the finite intersection of the scheme-theoretic pushforwards of
the eight chart ideals `(bZeroSpComponentEq c r)` along the eight actual open embeddings `bZeroSpι c`.

* Ring-level transport on all 64 ordered overlaps (present/present, present/absent,
  absent/present, absent/absent), converted into equalities of ideal sheaves on the overlap schemes
  of the glue data and on the canonical pullbacks of the chart embeddings.
* Effective descent: the restriction to EVERY chart is exactly the chart ideal sheaf; for an absent
  label it is the top ideal sheaf.
* Uniqueness from the jointly covering chart embeddings.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-! ## Ring-level transport on every ordered overlap -/

/-- The chart component equation, viewed on the overlap `U_i ∩ U_j = U_i[1/g i j]`. -/
abbrev bZeroSpOverlapEq (i j : BZeroSpChart) (r : BZeroSpRay) : bZeroSpGlueInput.Ov i j :=
  algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j)) (bZeroSpComponentEq i r)

/-- The overlap equation of a ray absent from chart `i` is `1`. -/
theorem bZeroSpOverlapEq_absent (i j : BZeroSpChart) (r : BZeroSpRay)
    (hri : r ∉ bZeroSpLabels i) : bZeroSpOverlapEq i j r = 1 := by
  rw [bZeroSpOverlapEq, bZeroSpComponentEq_notMem i r hri, map_one] <;> rfl

/-- The overlap ideal of a ray is the unit ideal as soon as the ray is missing on ONE side. -/
theorem bZeroSpOverlapEq_span_top (i j : BZeroSpChart) (r : BZeroSpRay)
    (h : r ∉ bZeroSpLabels i ∨ r ∉ bZeroSpLabels j) :
    Ideal.span {bZeroSpOverlapEq i j r} = ⊤ := by
  rw [Ideal.span_singleton_eq_top]
  by_cases hri : r ∈ bZeroSpLabels i
  · exact bZeroSp_component_absent i j r hri (h.resolve_left (not_not.mpr hri))
  · rw [bZeroSpOverlapEq_absent i j r hri]; exact isUnit_one

/-- **Ring-ideal transport on every ordered overlap, for every ray** (all four cases). -/
theorem bZeroSpOverlapEq_transport (i j : BZeroSpChart) (r : BZeroSpRay) :
    (Ideal.span {bZeroSpOverlapEq j i r}).map (bZeroSpGlueInput.tau i j) =
      Ideal.span {bZeroSpOverlapEq i j r} := by
  by_cases hri : r ∈ bZeroSpLabels i
  · by_cases hrj : r ∈ bZeroSpLabels j
    · exact bZeroSp_component_transport i j r hri hrj
    · rw [bZeroSpOverlapEq_span_top j i r (Or.inl hrj), Ideal.map_top,
        bZeroSpOverlapEq_span_top i j r (Or.inr hrj)]
  · rw [bZeroSpOverlapEq_span_top i j r (Or.inl hri),
      bZeroSpOverlapEq_span_top j i r (Or.inr hri), Ideal.map_top]

/-! ## The chart ideal sheaves and their overlap compatibility -/

/-- The chart component ideal sheaf `(bZeroSpComponentEq c r)` on `Spec` of chart `c`. -/
abbrev bZeroSpChartComponentIdeal (c : BZeroSpChart) (r : BZeroSpRay) :
    (BZeroSpChartScheme c).IdealSheafData :=
  specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c r})

/-- Restriction of a chart ideal to an overlap scheme of the glue data. -/
theorem bZeroSpChartComponentIdeal_comap_f (i j : BZeroSpChart) (r : BZeroSpRay) :
    (bZeroSpChartComponentIdeal i r).comap (bZeroSpGlueInput.glueData.f i j) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpOverlapEq i j r}) := by
  change (specIdealSheafOfIdeal _).comap (Spec.map (CommRingCat.ofHom
    (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))))) = _
  erw [specIdealSheafOfIdeal_comap_specMap_any, Ideal.map_span, Set.image_singleton] <;> rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- **Ideal-sheaf compatibility on all 64 ordered overlaps of the genuine glue data, for every
ray** (present/present, present/absent, absent/present and absent/absent). -/
theorem bZeroSpChartComponentIdeal_overlapCompatible (r : BZeroSpRay) (i j : BZeroSpChart) :
    (bZeroSpChartComponentIdeal i r).comap (bZeroSpGlueInput.glueData.f i j) =
      (bZeroSpChartComponentIdeal j r).comap
        (bZeroSpGlueInput.glueData.t i j ≫ bZeroSpGlueInput.glueData.f j i) := by
  rw [Scheme.IdealSheafData.comap_comp]
  rw [bZeroSpChartComponentIdeal_comap_f, bZeroSpChartComponentIdeal_comap_f]
  change _ = (specIdealSheafOfIdeal _).comap
    (Spec.map (CommRingCat.ofHom (bZeroSpGlueInput.tau i j).toRingHom))
  erw [specIdealSheafOfIdeal_comap_specMap_any]
  exact congrArg specIdealSheafOfIdeal (bZeroSpOverlapEq_transport i j r).symm

/-- The same compatibility on the canonical pullback of the two actual chart embeddings. -/
theorem bZeroSpChartComponentIdeal_pullbackCompatible (r : BZeroSpRay) (i j : BZeroSpChart) :
    (bZeroSpChartComponentIdeal i r).comap (pullback.fst (bZeroSpι i) (bZeroSpι j)) =
      (bZeroSpChartComponentIdeal j r).comap (pullback.snd (bZeroSpι i) (bZeroSpι j)) :=
  idealSheaf_overlapCompatible_on_pullback bZeroSpGlueInput.glueData
    (fun c => bZeroSpChartComponentIdeal c r) (bZeroSpChartComponentIdeal_overlapCompatible r) i j

/-! ## The global component ideal sheaves -/

/-- The eight chart embeddings are quasi-compact (all charts and overlaps are affine). -/
theorem bZeroSpι_quasiCompact (c : BZeroSpChart) : QuasiCompact (bZeroSpι c) :=
  schemeGlueData_ι_quasiCompact_of_affine_overlaps bZeroSpGlueInput.glueData
    (fun _ => inferInstanceAs (IsAffine (Spec _)))
    (fun _ _ => inferInstanceAs (IsAffine (Spec _))) c

instance (c : BZeroSpChart) : QuasiCompact (bZeroSpι c) := bZeroSpι_quasiCompact c

/-- **The global component ideal sheaf of a ray** on the existing scheme `BZeroSparseResolved`:
the finite intersection over the eight charts of the pushforwards of the chart component ideals. -/
def bZeroSpGlobalComponentIdeal (r : BZeroSpRay) : BZeroSparseResolved.IdealSheafData :=
  ⨅ c : BZeroSpChart, (bZeroSpChartComponentIdeal c r).map (bZeroSpι c)

/-- **SG1, exact chart restriction**: on EVERY one of the eight charts, the global component ideal
restricts to the ideal sheaf of the local component equation. -/
theorem bZeroSpGlobalComponentIdeal_chart (r : BZeroSpRay) (c : BZeroSpChart) :
    (bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c r}) :=
  haveI : Finite bZeroSpGlueInput.glueData.J := inferInstanceAs (Finite BZeroSpChart)
  (idealSheaf_finiteDescent_chart_eq bZeroSpGlueInput.glueData
    (fun c => bZeroSpChartComponentIdeal c r) (bZeroSpChartComponentIdeal_overlapCompatible r)
    bZeroSpι_quasiCompact c).symm

/-- **Absent labels**: on a chart not containing the ray, the restriction is the top ideal. -/
theorem bZeroSpGlobalComponentIdeal_chart_absent (r : BZeroSpRay) (c : BZeroSpChart)
    (hr : r ∉ bZeroSpLabels c) :
    (bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) = ⊤ := by
  rw [bZeroSpGlobalComponentIdeal_chart, bZeroSpComponentEq_notMem c r hr,
    Ideal.span_singleton_one]
  exact specIdealSheafOfIdeal_top _

/-- **Present labels**: on a chart containing the ray, the restriction is cut out by the toric
coordinate of the ray. -/
theorem bZeroSpGlobalComponentIdeal_chart_present (r : BZeroSpRay) (c : BZeroSpChart)
    (hr : r ∈ bZeroSpLabels c) :
    (bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {(spX (bZeroSpComponentIdx c r) : BZeroSpChartRing c)}) := by
  rw [bZeroSpGlobalComponentIdeal_chart, bZeroSpComponentEq_eq c r hr]

/-- Ideal sheaves on `BZeroSparseResolved` are determined by their eight chart restrictions. -/
theorem bZeroSpIdealSheaf_ext {I J : BZeroSparseResolved.IdealSheafData}
    (h : ∀ c, I.comap (bZeroSpι c) = J.comap (bZeroSpι c)) : I = J :=
  idealSheaf_ext_of_glueData bZeroSpGlueInput.glueData
    (fun _ => inferInstanceAs (IsAffine (Spec _))) h

/-- **SG1, uniqueness**: any ideal sheaf on `BZeroSparseResolved` with the prescribed eight chart
restrictions is the global component ideal. -/
theorem bZeroSpGlobalComponentIdeal_unique (r : BZeroSpRay) (I : BZeroSparseResolved.IdealSheafData)
    (h : ∀ c, I.comap (bZeroSpι c) = specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c r})) :
    I = bZeroSpGlobalComponentIdeal r :=
  bZeroSpIdealSheaf_ext fun c => by rw [h c, bZeroSpGlobalComponentIdeal_chart]

/-- **Overlap compatibility of the global ideal on the actual intersections** `U_i ×_X U_j`. -/
theorem bZeroSpGlobalComponentIdeal_overlap (r : BZeroSpRay) (i j : BZeroSpChart) :
    ((bZeroSpGlobalComponentIdeal r).comap (bZeroSpι i)).comap
        (pullback.fst (bZeroSpι i) (bZeroSpι j)) =
      ((bZeroSpGlobalComponentIdeal r).comap (bZeroSpι j)).comap
        (pullback.snd (bZeroSpι i) (bZeroSpι j)) := by
  rw [bZeroSpGlobalComponentIdeal_chart, bZeroSpGlobalComponentIdeal_chart]
  exact bZeroSpChartComponentIdeal_pullbackCompatible r i j

end
end E11Paper1.Chart4

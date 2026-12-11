module

public import E11Paper1.Chart4.BZeroPQRComponentTransport
public import E11Paper1.SmoothPatternGlobalRayIdeals
public import E11Paper1.IdealSheafFiniteProducts

@[expose] public section

/-!
The GLOBAL quasi-coherent ideal of the literal central fibre on the SAME P/Q/R
family, with exact restrictions and reconstruction from all seven charts.
This is the whole fibre ideal, NOT a descent of its six individual components.
Neither sparse/four-type gluing nor normalization/refinement is identified.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroPQRAffineOpenCover : BZeroResolvedPQRFamily.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroPQRChart
    (fun c => Spec (CommRingCat.of (BZeroPQRChartRing c)))
    bZeroPQRChartι bZeroPQRChart_cover

set_option backward.isDefEq.respectTransparency false in
instance (c : bZeroPQRAffineOpenCover.I₀) : IsAffine (bZeroPQRAffineOpenCover.X c) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (BZeroPQRChartRing c))))

abbrev bZeroPQRLiteralFiberι : BZeroResolvedPQRZeroFiber ⟶ BZeroResolvedPQRFamily :=
  pullback.fst bZeroResolvedPQRParameter (polynomialZeroLocusι ℂ)

instance : IsClosedImmersion bZeroPQRLiteralFiberι := by
  unfold bZeroPQRLiteralFiberι
  infer_instance

def bZeroPQRLiteralFiberIdeal : BZeroResolvedPQRFamily.IdealSheafData :=
  bZeroPQRLiteralFiberι.ker

/-- EXACT restriction of the global fibre ideal, obtained from the ACTUAL
parameter map and closed-immersion base change, not assumed ideal descent. -/
theorem bZeroPQRLiteralFiberIdeal_chart (c : BZeroPQRChart) :
    bZeroPQRLiteralFiberIdeal.comap (bZeroPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroPQRFiberEq c}) := by
  rw [bZeroPQRLiteralFiberIdeal, bZeroPQRLiteralFiberι,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.comap_comp, bZeroPQRChartι_parameter,
    polynomialZeroLocusι_ker, specIdealSheafOfIdeal_comap_specMap_any,
    Ideal.map_span, Set.image_singleton]
  congr 2
  simp [principalParameterHom]

theorem bZeroPQRLiteralFiberIdeal_chart_product (c : BZeroPQRChart) :
    bZeroPQRLiteralFiberIdeal.comap (bZeroPQRChartι c) =
      ∏ r ∈ bZeroPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroPQRCommonEq c r}) := by
  rw [bZeroPQRLiteralFiberIdeal_chart, bZeroPQRCommonFiber_span,
    ideal_span_singleton_finset_prod, specIdealSheafOfIdeal_finset_prod]

/-- UNIQUE global quasi-coherent ideal with these literal chart restrictions. -/
theorem bZeroPQRLiteralFiberIdeal_unique (I : BZeroResolvedPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroPQRFiberEq c})) :
    I = bZeroPQRLiteralFiberIdeal := by
  apply idealSheaf_eq_of_comap_openCover bZeroPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroPQRLiteralFiberIdeal_chart c).symm

theorem bZeroPQRLiteralFiberIdeal_unique_product (I : BZeroResolvedPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroPQRChartι c) =
      ∏ r ∈ bZeroPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroPQRCommonEq c r})) :
    I = bZeroPQRLiteralFiberIdeal := by
  apply idealSheaf_eq_of_comap_openCover bZeroPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroPQRLiteralFiberIdeal_chart_product c).symm

/-- Effective reconstruction on the SAME scheme, not just comparison of
chart rings or supports. The finite intersection uses all seven charts. -/
theorem bZeroPQRLiteralFiberIdeal_descent :
    bZeroPQRLiteralFiberIdeal =
      ⨅ c : BZeroPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroPQRFiberEq c})).map (bZeroPQRChartι c) := by
  apply le_antisymm
  · apply le_iInf
    intro c
    rw [← bZeroPQRLiteralFiberIdeal_chart c]
    exact Scheme.IdealSheafData.le_map_comap _ _
  · apply idealSheaf_le_of_comap_openCover bZeroPQRAffineOpenCover (fun _ => inferInstance)
    intro c
    change (⨅ j : BZeroPQRChart,
      (specIdealSheafOfIdeal (Ideal.span {bZeroPQRFiberEq j})).map (bZeroPQRChartι j)).comap
      (bZeroPQRChartι c) ≤ bZeroPQRLiteralFiberIdeal.comap (bZeroPQRChartι c)
    erw [bZeroPQRLiteralFiberIdeal_chart]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mp (iInf_le _ c)

theorem bZeroPQRLiteralFiberIdeal_descent_product :
    bZeroPQRLiteralFiberIdeal =
      ⨅ c : BZeroPQRChart,
        (∏ r ∈ bZeroPQRCommonLabels c,
          specIdealSheafOfIdeal (Ideal.span {bZeroPQRCommonEq c r})).map (bZeroPQRChartι c) := by
  simpa only [← bZeroPQRLiteralFiberIdeal_chart_product,
    bZeroPQRLiteralFiberIdeal_chart] using bZeroPQRLiteralFiberIdeal_descent

/-- No hidden thickening: the actual global fibre ideal is radical. -/
theorem bZeroPQRLiteralFiberIdeal_radical :
    bZeroPQRLiteralFiberIdeal.radical = bZeroPQRLiteralFiberIdeal := by
  haveI := bZeroResolvedPQRZeroFiber_isReduced
  apply Scheme.IdealSheafData.ext
  funext U
  change (bZeroPQRLiteralFiberι.ker.ideal U).radical = bZeroPQRLiteralFiberι.ker.ideal U
  rw [Scheme.Hom.ker_apply, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical,
    Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]

theorem bZeroPQRLiteralFiberIdeal_vanishingIdeal :
    Scheme.IdealSheafData.vanishingIdeal bZeroPQRLiteralFiberIdeal.support =
      bZeroPQRLiteralFiberIdeal := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support, bZeroPQRLiteralFiberIdeal_radical]

theorem bZeroPQRLiteralFiberIdeal_support :
    (bZeroPQRLiteralFiberIdeal.support : Set BZeroResolvedPQRFamily) =
      Set.range bZeroPQRLiteralFiberι := by
  rw [bZeroPQRLiteralFiberIdeal, Scheme.Hom.support_ker,
    bZeroPQRLiteralFiberι.isClosedEmbedding.isClosed_range.closure_eq]

/-- Its closed subscheme is isomorphic to the ACTUAL pullback(s,0), over
the SAME family, not an abstract reduced scheme with the same point set. -/
def bZeroPQRLiteralFiberIdealIso :
    bZeroPQRLiteralFiberIdeal.subscheme ≅ BZeroResolvedPQRZeroFiber :=
  (asIso bZeroPQRLiteralFiberι.toImage).symm

theorem bZeroPQRLiteralFiberIdealIso_toFamily :
    bZeroPQRLiteralFiberIdealIso.hom ≫ bZeroPQRLiteralFiberι =
      bZeroPQRLiteralFiberIdeal.subschemeι := by
  change inv bZeroPQRLiteralFiberι.toImage ≫ bZeroPQRLiteralFiberι =
    bZeroPQRLiteralFiberι.imageι
  apply (cancel_epi bZeroPQRLiteralFiberι.toImage).mp
  simp

theorem bZeroResolvedPQRFamily_locallyNoetherian :
    IsLocallyNoetherian BZeroResolvedPQRFamily := by
  haveI := bZeroResolvedPQRFamily_smooth
  exact LocallyOfFiniteType.isLocallyNoetherian bZeroResolvedPQRStructureMap

/-- The quasi-compactness needed by subsequent individual-component
descent is now certified for every open immersion into this family. -/
theorem bZeroPQR_openImmersion_quasiCompact {Z : Scheme}
    (f : Z ⟶ BZeroResolvedPQRFamily) [IsOpenImmersion f] : QuasiCompact f := by
  haveI := bZeroResolvedPQRFamily_locallyNoetherian
  infer_instance

theorem bZeroPQRLiteralFiberIdeal_complete :
    IsClosedImmersion bZeroPQRLiteralFiberι ∧
    (∀ c, bZeroPQRLiteralFiberIdeal.comap (bZeroPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroPQRFiberEq c})) ∧
    (∀ c, bZeroPQRLiteralFiberIdeal.comap (bZeroPQRChartι c) =
      ∏ r ∈ bZeroPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroPQRCommonEq c r})) ∧
    bZeroPQRLiteralFiberIdeal.radical = bZeroPQRLiteralFiberIdeal ∧
    (bZeroPQRLiteralFiberIdealIso.hom ≫ bZeroPQRLiteralFiberι =
      bZeroPQRLiteralFiberIdeal.subschemeι) ∧
    IsLocallyNoetherian BZeroResolvedPQRFamily :=
  ⟨inferInstance, bZeroPQRLiteralFiberIdeal_chart, bZeroPQRLiteralFiberIdeal_chart_product,
    bZeroPQRLiteralFiberIdeal_radical, bZeroPQRLiteralFiberIdealIso_toFamily,
    bZeroResolvedPQRFamily_locallyNoetherian⟩

end
end E11Paper1.Chart4

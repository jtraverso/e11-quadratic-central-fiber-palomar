module

public import E11Paper1.Chart4.BZeroSPQRComponentTransport
public import E11Paper1.SmoothPatternGlobalRayIdeals
public import E11Paper1.IdealSheafFiniteProducts

@[expose] public section

/-!
The GLOBAL quasi-coherent ideal of the literal central fibre on the SAME S/P/Q/R
family, with exact restrictions and reconstruction from all fifteen charts.
This is the whole fibre ideal, NOT a descent of its ten individual components.
The four-type gluing is already constructed; normalization/refinement is NOT identified.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

def bZeroSPQRAffineOpenCover : BZeroResolvedSPQRFamily.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroSPQRChart
    (fun c => Spec (CommRingCat.of (BZeroSPQRChartRing c)))
    bZeroSPQRChartι bZeroSPQRChart_cover

set_option backward.isDefEq.respectTransparency false in
instance (c : bZeroSPQRAffineOpenCover.I₀) : IsAffine (bZeroSPQRAffineOpenCover.X c) :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (BZeroSPQRChartRing c))))

abbrev bZeroSPQRLiteralFiberι : BZeroResolvedSPQRZeroFiber ⟶ BZeroResolvedSPQRFamily :=
  pullback.fst bZeroResolvedSPQRParameter (polynomialZeroLocusι ℂ)

instance : IsClosedImmersion bZeroSPQRLiteralFiberι := by
  unfold bZeroSPQRLiteralFiberι
  infer_instance

def bZeroSPQRLiteralFiberIdeal : BZeroResolvedSPQRFamily.IdealSheafData :=
  bZeroSPQRLiteralFiberι.ker

/-- EXACT restriction of the global fibre ideal, obtained from the ACTUAL
parameter map and closed-immersion base change, not assumed ideal descent. -/
theorem bZeroSPQRLiteralFiberIdeal_chart (c : BZeroSPQRChart) :
    bZeroSPQRLiteralFiberIdeal.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c}) := by
  rw [bZeroSPQRLiteralFiberIdeal, bZeroSPQRLiteralFiberι,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.comap_comp, bZeroSPQRChartι_parameter,
    polynomialZeroLocusι_ker, specIdealSheafOfIdeal_comap_specMap_any,
    Ideal.map_span, Set.image_singleton]
  congr 2
  simp [principalParameterHom]

theorem bZeroSPQRLiteralFiberIdeal_chart_product (c : BZeroSPQRChart) :
    bZeroSPQRLiteralFiberIdeal.comap (bZeroSPQRChartι c) =
      ∏ r ∈ bZeroSPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r}) := by
  rw [bZeroSPQRLiteralFiberIdeal_chart, bZeroSPQRCommonFiber_span,
    ideal_span_singleton_finset_prod, specIdealSheafOfIdeal_finset_prod]

/-- UNIQUE global quasi-coherent ideal with these literal chart restrictions. -/
theorem bZeroSPQRLiteralFiberIdeal_unique (I : BZeroResolvedSPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})) :
    I = bZeroSPQRLiteralFiberIdeal := by
  apply idealSheaf_eq_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroSPQRLiteralFiberIdeal_chart c).symm

theorem bZeroSPQRLiteralFiberIdeal_unique_product (I : BZeroResolvedSPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroSPQRChartι c) =
      ∏ r ∈ bZeroSPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})) :
    I = bZeroSPQRLiteralFiberIdeal := by
  apply idealSheaf_eq_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroSPQRLiteralFiberIdeal_chart_product c).symm

/-- Effective reconstruction on the SAME scheme, not just comparison of
chart rings or supports. The finite intersection uses all fifteen charts. -/
theorem bZeroSPQRLiteralFiberIdeal_descent :
    bZeroSPQRLiteralFiberIdeal =
      ⨅ c : BZeroSPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})).map (bZeroSPQRChartι c) := by
  apply le_antisymm
  · apply le_iInf
    intro c
    rw [← bZeroSPQRLiteralFiberIdeal_chart c]
    exact Scheme.IdealSheafData.le_map_comap _ _
  · apply idealSheaf_le_of_comap_openCover bZeroSPQRAffineOpenCover (fun _ => inferInstance)
    intro c
    change (⨅ j : BZeroSPQRChart,
      (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq j})).map (bZeroSPQRChartι j)).comap
      (bZeroSPQRChartι c) ≤ bZeroSPQRLiteralFiberIdeal.comap (bZeroSPQRChartι c)
    erw [bZeroSPQRLiteralFiberIdeal_chart]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.mp (iInf_le _ c)

theorem bZeroSPQRLiteralFiberIdeal_descent_product :
    bZeroSPQRLiteralFiberIdeal =
      ⨅ c : BZeroSPQRChart,
        (∏ r ∈ bZeroSPQRCommonLabels c,
          specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})).map (bZeroSPQRChartι c) := by
  simpa only [← bZeroSPQRLiteralFiberIdeal_chart_product,
    bZeroSPQRLiteralFiberIdeal_chart] using bZeroSPQRLiteralFiberIdeal_descent

/-- No hidden thickening: the actual global fibre ideal is radical. -/
theorem bZeroSPQRLiteralFiberIdeal_radical :
    bZeroSPQRLiteralFiberIdeal.radical = bZeroSPQRLiteralFiberIdeal := by
  haveI := bZeroResolvedSPQRZeroFiber_isReduced
  apply Scheme.IdealSheafData.ext
  funext U
  change (bZeroSPQRLiteralFiberι.ker.ideal U).radical = bZeroSPQRLiteralFiberι.ker.ideal U
  rw [Scheme.Hom.ker_apply, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical,
    Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]

theorem bZeroSPQRLiteralFiberIdeal_vanishingIdeal :
    Scheme.IdealSheafData.vanishingIdeal bZeroSPQRLiteralFiberIdeal.support =
      bZeroSPQRLiteralFiberIdeal := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support, bZeroSPQRLiteralFiberIdeal_radical]

theorem bZeroSPQRLiteralFiberIdeal_support :
    (bZeroSPQRLiteralFiberIdeal.support : Set BZeroResolvedSPQRFamily) =
      Set.range bZeroSPQRLiteralFiberι := by
  rw [bZeroSPQRLiteralFiberIdeal, Scheme.Hom.support_ker,
    bZeroSPQRLiteralFiberι.isClosedEmbedding.isClosed_range.closure_eq]

/-- Its closed subscheme is isomorphic to the ACTUAL pullback(s,0), over
the SAME family, not an abstract reduced scheme with the same point set. -/
def bZeroSPQRLiteralFiberIdealIso :
    bZeroSPQRLiteralFiberIdeal.subscheme ≅ BZeroResolvedSPQRZeroFiber :=
  (asIso bZeroSPQRLiteralFiberι.toImage).symm

theorem bZeroSPQRLiteralFiberIdealIso_toFamily :
    bZeroSPQRLiteralFiberIdealIso.hom ≫ bZeroSPQRLiteralFiberι =
      bZeroSPQRLiteralFiberIdeal.subschemeι := by
  change inv bZeroSPQRLiteralFiberι.toImage ≫ bZeroSPQRLiteralFiberι =
    bZeroSPQRLiteralFiberι.imageι
  apply (cancel_epi bZeroSPQRLiteralFiberι.toImage).mp
  simp

theorem bZeroResolvedSPQRFamily_locallyNoetherian :
    IsLocallyNoetherian BZeroResolvedSPQRFamily := by
  haveI := bZeroResolvedSPQRFamily_smooth
  exact LocallyOfFiniteType.isLocallyNoetherian bZeroResolvedSPQRStructureMap

/-- The quasi-compactness needed by subsequent individual-component
descent is now certified for every open immersion into this family. -/
theorem bZeroSPQR_openImmersion_quasiCompact {Z : Scheme}
    (f : Z ⟶ BZeroResolvedSPQRFamily) [IsOpenImmersion f] : QuasiCompact f := by
  haveI := bZeroResolvedSPQRFamily_locallyNoetherian
  infer_instance

theorem bZeroSPQRLiteralFiberIdeal_complete :
    IsClosedImmersion bZeroSPQRLiteralFiberι ∧
    (∀ c, bZeroSPQRLiteralFiberIdeal.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})) ∧
    (∀ c, bZeroSPQRLiteralFiberIdeal.comap (bZeroSPQRChartι c) =
      ∏ r ∈ bZeroSPQRCommonLabels c,
        specIdealSheafOfIdeal (Ideal.span {bZeroSPQRCommonEq c r})) ∧
    bZeroSPQRLiteralFiberIdeal.radical = bZeroSPQRLiteralFiberIdeal ∧
    (bZeroSPQRLiteralFiberIdealIso.hom ≫ bZeroSPQRLiteralFiberι =
      bZeroSPQRLiteralFiberIdeal.subschemeι) ∧
    IsLocallyNoetherian BZeroResolvedSPQRFamily :=
  ⟨inferInstance, bZeroSPQRLiteralFiberIdeal_chart, bZeroSPQRLiteralFiberIdeal_chart_product,
    bZeroSPQRLiteralFiberIdeal_radical, bZeroSPQRLiteralFiberIdealIso_toFamily,
    bZeroResolvedSPQRFamily_locallyNoetherian⟩

end
end E11Paper1.Chart4


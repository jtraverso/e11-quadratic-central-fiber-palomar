module

public import E11Paper1.Chart4.BZeroPQRLiteralFiberIdeal

@[expose] public section

/-! Effective descent of the SIX components on the EXISTING P resolution.
This is disjoint from Aristotle's ten-component sparse descent. It does not
claim individual-component descent on the final SPQR family or normalization.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

instance : Fintype BZeroSSComponent :=
  ⟨{.Da, .Db, .Dc, .Eab, .Eac, .Ebc}, by intro r; cases r <;> simp⟩

instance : Fintype BZeroSSChart :=
  ⟨{.u1, .u2, .u3, .u4}, by intro c; cases c <;> simp⟩

/-- Radical commutes with actual open restriction, not arbitrary base change. -/
theorem idealSheaf_radical_comap_open {X Y : Scheme}
    (f : X ⟶ Y) [IsOpenImmersion f] (I : Y.IdealSheafData) :
    I.radical.comap f = (I.comap f).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.radical_ideal]
  exact Ideal.comap_radical _ _

theorem specIdealSheafOfIdeal_radical_eq {A : Type} [CommRing A]
    (I : Ideal A) (hI : I.IsRadical) :
    (specIdealSheafOfIdeal I).radical = specIdealSheafOfIdeal I := by
  haveI : _root_.IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  rw [← specQuotientKer_eq_specIdealSheafOfIdeal]
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply,
    RingHom.ker_eq_comap_bot, ← Ideal.comap_radical,
    Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]

theorem bZeroSSComponent_isRadical (c : BZeroSSChart) (r : BZeroSSComponent) :
    (Ideal.span {bZeroSSComponentEq c r}).IsRadical := by
  by_cases hr : r ∈ bZeroSSLabels c
  · rw [bZeroSSComponentEq_mem c r hr]
    exact hyp_component_isRadical _ (bZeroSS_logNondeg c) _
      (bZeroSSComponentIdx_toric c r hr).1 (bZeroSSComponentIdx_toric c r hr).2
  · rw [bZeroSSComponentEq_notMem c r hr, Ideal.span_singleton_one]
    exact Ideal.radical_eq_iff.mp (Ideal.radical_top _)

set_option backward.isDefEq.respectTransparency false in
def bZeroSSLocalComponentIdeal (r : BZeroSSComponent) (c : BZeroSSChart) :
    (BZeroSSChartScheme c).IdealSheafData :=
  specIdealSheafOfIdeal (A := BZeroSSChartRing c) (Ideal.span {bZeroSSComponentEq c r})

set_option backward.isDefEq.respectTransparency false in
/-- All sixteen actual overlaps, for all six labels including absent ones. -/
theorem bZeroSSLocalComponentIdeal_overlap (r : BZeroSSComponent) (i j : BZeroSSChart) :
    (bZeroSSLocalComponentIdeal r i).comap (bZeroSSFullGlueData.f i j) =
      (bZeroSSLocalComponentIdeal r j).comap
        (bZeroSSFullGlueData.t i j ≫ bZeroSSFullGlueData.f j i) := by
  change (specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq i r})).comap
      (Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing i)
        (Localization.Away (ssG i j))))) =
    (specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq j r})).comap
      (Spec.map (CommRingCat.ofHom (bZeroSSFullRingTransition i j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (BZeroSSChartRing j)
          (Localization.Away (ssG j i)))))
  rw [Scheme.IdealSheafData.comap_comp]
  rw [specIdealSheafOfIdeal_comap_specMap_any, specIdealSheafOfIdeal_comap_specMap_any,
    specIdealSheafOfIdeal_comap_specMap_any]
  apply congrArg (fun I : Ideal (Localization.Away (ssG i j)) => specIdealSheafOfIdeal I)
  let f := algebraMap (BZeroSSChartRing i) (Localization.Away (ssG i j))
  let g := algebraMap (BZeroSSChartRing j) (Localization.Away (ssG j i))
  let t := (bZeroSSFullRingTransition i j).toRingHom
  let x := bZeroSSComponentEq i r
  let y := bZeroSSComponentEq j r
  have hf : (Ideal.span {x}).map f = Ideal.span {f x} :=
    (Ideal.map_span f {x}).trans (congrArg Ideal.span Set.image_singleton)
  have hg : (Ideal.span {y}).map g = Ideal.span {g y} :=
    (Ideal.map_span g {y}).trans (congrArg Ideal.span Set.image_singleton)
  change (Ideal.span {x}).map f = ((Ideal.span {y}).map g).map t
  exact hf.trans ((bZeroSSFull_componentIdeals i j r).symm.trans
    (congrArg (Ideal.map t) hg).symm)

theorem bZeroSSFullι_quasiCompact (c : BZeroSSChart) :
    QuasiCompact (bZeroSSFullGlueData.ι c) :=
  schemeGlueData_ι_quasiCompact_of_affine_overlaps bZeroSSFullGlueData
    (fun _ => inferInstanceAs (IsAffine (Spec _)))
    (fun _ _ => inferInstanceAs (IsAffine (Spec _))) c

def bZeroSSFullGlobalComponentIdeal (r : BZeroSSComponent) :
    BZeroSSFullGlued.IdealSheafData :=
  ⨅ c : BZeroSSChart, (bZeroSSLocalComponentIdeal r c).map (bZeroSSFullι c)

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSSFullGlobalComponentIdeal_chart (r : BZeroSSComponent) (c : BZeroSSChart) :
    (bZeroSSFullGlobalComponentIdeal r).comap (bZeroSSFullι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq c r}) := by
  haveI : Finite bZeroSSFullGlueData.J := inferInstanceAs (Finite BZeroSSChart)
  exact (idealSheaf_finiteDescent_chart_eq bZeroSSFullGlueData (bZeroSSLocalComponentIdeal r)
    (bZeroSSLocalComponentIdeal_overlap r) bZeroSSFullι_quasiCompact c).symm

/-- Transport the genuinely descended ideal to the EXISTING P scheme. -/
def bZeroSSGlobalComponentIdeal (r : BZeroSSComponent) :
    BZeroSecondSlopeResolved.IdealSheafData :=
  (bZeroSSFullGlobalComponentIdeal r).comap bZeroSSFullIso.inv

theorem bZeroSSGlobalComponentIdeal_chart (r : BZeroSSComponent) (c : BZeroSSChart) :
    (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq c r}) := by
  rw [bZeroSSGlobalComponentIdeal, ← Scheme.IdealSheafData.comap_comp,
    bZeroSSFullIso_inv_ι, bZeroSSFullGlobalComponentIdeal_chart]

theorem bZeroSSGlobalComponentIdeal_absent (r : BZeroSSComponent) (c : BZeroSSChart)
    (hr : r ∉ bZeroSSLabels c) :
    (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c) = ⊤ := by
  rw [bZeroSSGlobalComponentIdeal_chart, bZeroSSComponentEq_notMem c r hr,
    Ideal.span_singleton_one, specIdealSheafOfIdeal_top]

def bZeroSSAffineOpenCover : BZeroSecondSlopeResolved.OpenCover :=
  Scheme.Cover.mkOfCovers BZeroSSChart BZeroSSChartScheme bZeroSSι bZeroSS_chart_cover

instance (c : bZeroSSAffineOpenCover.I₀) : IsAffine (bZeroSSAffineOpenCover.X c) :=
  inferInstanceAs (IsAffine (BZeroSSChartScheme c))

theorem bZeroSSGlobalComponentIdeal_unique (r : BZeroSSComponent)
    (I : BZeroSecondSlopeResolved.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroSSι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq c r})) :
    I = bZeroSSGlobalComponentIdeal r := by
  apply idealSheaf_eq_of_comap_openCover bZeroSSAffineOpenCover (fun _ => inferInstance)
  intro c
  exact (hI c).trans (bZeroSSGlobalComponentIdeal_chart r c).symm

theorem bZeroSSGlobalComponentIdeal_descent (r : BZeroSSComponent) :
    bZeroSSGlobalComponentIdeal r =
      ⨅ c : BZeroSSChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq c r})).map (bZeroSSι c) := by
  apply le_antisymm
  · apply le_iInf
    intro c
    rw [← bZeroSSGlobalComponentIdeal_chart r c]
    exact Scheme.IdealSheafData.le_map_comap _ _
  · apply idealSheaf_le_of_comap_openCover bZeroSSAffineOpenCover (fun _ => inferInstance)
    intro c
    change (⨅ j : BZeroSSChart,
      (specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq j r})).map (bZeroSSι j)).comap
      (bZeroSSι c) ≤ (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c)
    exact (Scheme.IdealSheafData.le_map_iff_comap_le.mp (iInf_le _ c)).trans_eq
      (bZeroSSGlobalComponentIdeal_chart r c).symm

set_option backward.isDefEq.respectTransparency false in
theorem bZeroSSGlobalComponentIdeal_radical (r : BZeroSSComponent) :
    (bZeroSSGlobalComponentIdeal r).radical = bZeroSSGlobalComponentIdeal r := by
  apply idealSheaf_eq_of_comap_openCover bZeroSSAffineOpenCover (fun _ => inferInstance)
  intro c
  change (bZeroSSGlobalComponentIdeal r).radical.comap (bZeroSSι c) =
    (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c)
  erw [idealSheaf_radical_comap_open, bZeroSSGlobalComponentIdeal_chart,
    specIdealSheafOfIdeal_radical_eq _ (bZeroSSComponent_isRadical c r)]

abbrev bZeroSSGlobalComponentι (r : BZeroSSComponent) :
    (bZeroSSGlobalComponentIdeal r).subscheme ⟶ BZeroSecondSlopeResolved :=
  (bZeroSSGlobalComponentIdeal r).subschemeι

theorem bZeroSSGlobalComponentι_isClosedImmersion (r : BZeroSSComponent) :
    IsClosedImmersion (bZeroSSGlobalComponentι r) := inferInstance

/-- Exact chart pullback of each component closed subscheme, over the chart. -/
def bZeroSSGlobalComponentChartIso (r : BZeroSSComponent) (c : BZeroSSChart) :
    ((bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c)).subscheme ≅
      pullback (bZeroSSι c) (bZeroSSGlobalComponentι r) :=
  (bZeroSSGlobalComponentIdeal r).comapIso (bZeroSSι c)

theorem bZeroSSGlobalComponentChartIso_toChart (r : BZeroSSComponent) (c : BZeroSSChart) :
    (bZeroSSGlobalComponentChartIso r c).hom ≫
      pullback.fst (bZeroSSι c) (bZeroSSGlobalComponentι r) =
      ((bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c)).subschemeι :=
  Scheme.IdealSheafData.comapIso_hom_fst _ _

theorem bZeroSS_all_components_fiber_span (c : BZeroSSChart) :
    Ideal.span {bZeroSSFiberEq c} =
      ∏ r : BZeroSSComponent, Ideal.span {bZeroSSComponentEq c r} := by
  rw [(bZeroSSFiberEq_span c).1, ideal_span_singleton_finset_prod]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro r _ hr
  rw [bZeroSSComponentEq_notMem c r hr, Ideal.span_singleton_one]
  exact Ideal.one_eq_top.symm

abbrev bZeroSSLiteralFiberι : BZeroSSZeroFiber ⟶ BZeroSecondSlopeResolved :=
  pullback.fst bZeroSSParameter (polynomialZeroLocusι ℂ)

instance : IsClosedImmersion bZeroSSLiteralFiberι := inferInstance

def bZeroSSLiteralFiberIdeal : BZeroSecondSlopeResolved.IdealSheafData :=
  bZeroSSLiteralFiberι.ker

theorem bZeroSSLiteralFiberIdeal_chart (c : BZeroSSChart) :
    bZeroSSLiteralFiberIdeal.comap (bZeroSSι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSSFiberEq c}) := by
  rw [bZeroSSLiteralFiberIdeal, bZeroSSLiteralFiberι,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.IdealSheafData.comap_comp, bZeroSSι_parameter,
    polynomialZeroLocusι_ker, specIdealSheafOfIdeal_comap_specMap_any,
    Ideal.map_span, Set.image_singleton]
  congr 2
  simp [principalParameterHom, bZeroSSFiberEq]

set_option backward.isDefEq.respectTransparency false in
/-- Product of the SIX genuinely global ideals is the ACTUAL fibre kernel. -/
theorem bZeroSSLiteralFiberIdeal_eq_product :
    bZeroSSLiteralFiberIdeal = ∏ r : BZeroSSComponent, bZeroSSGlobalComponentIdeal r := by
  apply idealSheaf_eq_of_comap_openCover bZeroSSAffineOpenCover (fun _ => inferInstance)
  intro c
  change bZeroSSLiteralFiberIdeal.comap (bZeroSSι c) =
    (∏ r : BZeroSSComponent, bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c)
  let chart : BZeroSSChart := c
  letI : IsOpenImmersion (bZeroSSι chart) := bZeroSSι_isOpenImmersion chart
  have hproduct := idealSheaf_comap_finset_prod_of_isOpenImmersion (bZeroSSι chart)
    Finset.univ bZeroSSGlobalComponentIdeal
  have hcharts : (∏ r : BZeroSSComponent, (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι chart)) =
      ∏ r : BZeroSSComponent, specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq chart r}) :=
    Finset.prod_congr rfl (fun r _ => bZeroSSGlobalComponentIdeal_chart r chart)
  exact (bZeroSSLiteralFiberIdeal_chart chart).trans
    ((congrArg (fun I : Ideal (BZeroSSChartRing chart) => specIdealSheafOfIdeal I)
      (bZeroSS_all_components_fiber_span chart)).trans
      ((specIdealSheafOfIdeal_finset_prod _ _).trans (hcharts.symm.trans hproduct.symm)))

theorem bZeroSSLiteralFiberIdeal_radical :
    bZeroSSLiteralFiberIdeal.radical = bZeroSSLiteralFiberIdeal := by
  haveI := bZeroSSZeroFiber_isReduced
  apply Scheme.IdealSheafData.ext
  funext U
  change (bZeroSSLiteralFiberι.ker.ideal U).radical = bZeroSSLiteralFiberι.ker.ideal U
  rw [Scheme.Hom.ker_apply, RingHom.ker_eq_comap_bot, ← Ideal.comap_radical,
    Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]

theorem bZeroSSGlobalComponentProduct_radical :
    (∏ r : BZeroSSComponent, bZeroSSGlobalComponentIdeal r).radical =
      ∏ r : BZeroSSComponent, bZeroSSGlobalComponentIdeal r := by
  rw [← bZeroSSLiteralFiberIdeal_eq_product]
  exact bZeroSSLiteralFiberIdeal_radical

def bZeroSSLiteralFiberIdealIso : bZeroSSLiteralFiberIdeal.subscheme ≅ BZeroSSZeroFiber :=
  (asIso bZeroSSLiteralFiberι.toImage).symm

theorem bZeroSSLiteralFiberIdealIso_toFamily :
    bZeroSSLiteralFiberIdealIso.hom ≫ bZeroSSLiteralFiberι =
      bZeroSSLiteralFiberIdeal.subschemeι := by
  change inv bZeroSSLiteralFiberι.toImage ≫ bZeroSSLiteralFiberι = bZeroSSLiteralFiberι.imageι
  apply (cancel_epi bZeroSSLiteralFiberι.toImage).mp
  simp

theorem bZeroPGlobalComponents_complete :
    (∀ r c, (bZeroSSGlobalComponentIdeal r).comap (bZeroSSι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSSComponentEq c r})) ∧
    (∀ r, (bZeroSSGlobalComponentIdeal r).radical = bZeroSSGlobalComponentIdeal r) ∧
    (∀ r, IsClosedImmersion (bZeroSSGlobalComponentι r)) ∧
    bZeroSSLiteralFiberIdeal = ∏ r : BZeroSSComponent, bZeroSSGlobalComponentIdeal r ∧
    bZeroSSLiteralFiberIdeal.radical = bZeroSSLiteralFiberIdeal ∧
    (bZeroSSLiteralFiberIdealIso.hom ≫ bZeroSSLiteralFiberι =
      bZeroSSLiteralFiberIdeal.subschemeι) :=
  ⟨bZeroSSGlobalComponentIdeal_chart, bZeroSSGlobalComponentIdeal_radical,
    bZeroSSGlobalComponentι_isClosedImmersion, bZeroSSLiteralFiberIdeal_eq_product,
    bZeroSSLiteralFiberIdeal_radical, bZeroSSLiteralFiberIdealIso_toFamily⟩

end
end E11Paper1.Chart4

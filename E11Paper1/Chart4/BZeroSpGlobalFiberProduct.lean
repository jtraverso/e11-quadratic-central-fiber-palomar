module

public import E11Paper1.Chart4.BZeroSpGlobalComponentSubschemes

@[expose] public section

/-!
# SPARSE-GLOBAL-COMPONENT-DESCENT, part 3 (SG3): the actual central fibre as the product of the ten
global component ideals

For the ACTUAL central fibre `BZeroSpZeroFiber = pullback bZeroSpParameter (polynomialZeroLocusι ℂ)`
of the existing sparse resolution:

* the kernel of its inclusion `pullback.fst` restricts on EVERY chart to `(bZeroSpFiberEq c)`;
* it equals the finite product over ALL TEN global component ideals (absent labels contribute unit
  equations on each chart; `bZeroSp_labels_prod`, `bZeroSpFiberEq_span`);
* this product is radical;
* the canonical isomorphism over `BZeroSparseResolved` from the product-ideal closed subscheme to
  the actual central fibre;
* finite-descent reconstruction and uniqueness.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-! ## Finite-descent reconstruction of any ideal sheaf on the sparse resolution -/

set_option backward.isDefEq.respectTransparency false in
/-- **Finite-descent reconstruction**: every ideal sheaf on `BZeroSparseResolved` is the finite
intersection of the pushforwards of its eight chart restrictions. -/
theorem bZeroSpIdealSheaf_eq_iInf_map (K : BZeroSparseResolved.IdealSheafData) :
    K = ⨅ c : BZeroSpChart, (K.comap (bZeroSpι c)).map (bZeroSpι c) := by
  let L : BZeroSparseResolved.IdealSheafData :=
    ⨅ c : BZeroSpChart, (K.comap (bZeroSpι c)).map (bZeroSpι c)
  have hKL : K ≤ L := le_iInf fun c => Scheme.IdealSheafData.le_map_comap K (bZeroSpι c)
  apply bZeroSpIdealSheaf_ext
  intro c
  have hL : L ≤ (K.comap (bZeroSpι c)).map (bZeroSpι c) := iInf_le _ c
  exact le_antisymm (Scheme.IdealSheafData.comap_mono (bZeroSpι c) hKL)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mp hL)

/-! ## The kernel of the actual central fibre inclusion -/

/-- The closed inclusion of the ACTUAL central fibre into the sparse resolution. -/
abbrev bZeroSpZeroFiberIncl : BZeroSpZeroFiber ⟶ BZeroSparseResolved :=
  pullback.fst bZeroSpParameter (polynomialZeroLocusι ℂ)

instance bZeroSpZeroFiberIncl_isClosedImmersion : IsClosedImmersion bZeroSpZeroFiberIncl := by
  infer_instance

/-- **The fibre kernel on every chart is the actual chart fibre ideal** `(s) = (y1 y2 y3 y4)`. -/
theorem bZeroSpZeroFiberKer_chart (c : BZeroSpChart) :
    bZeroSpZeroFiberIncl.ker.comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c}) := by
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_comp,
    bZeroSpι_parameter, polynomialZeroLocusι_ker, specIdealSheafOfIdeal_comap_specMap_any,
    Ideal.map_span, Set.image_singleton]
  congr 2
  simp [principalParameterHom, bZeroSpFiberEq]

/-! ## The product of the ten global component ideals -/

/-- **The global fibre ideal**: the product of ALL TEN global component ideals. -/
def bZeroSpGlobalFiberIdeal : BZeroSparseResolved.IdealSheafData :=
  ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r

/-- The product over all ten rays of the chart equations is the product over the four present
labels (absent labels have unit equation `1`). -/
theorem bZeroSpComponentEq_prod_univ (c : BZeroSpChart) :
    ∏ r : BZeroSpRay, bZeroSpComponentEq c r = bZeroSpFiberEq c := by
  rw [← bZeroSp_labels_prod c]
  exact (Finset.prod_subset (Finset.subset_univ _)
    (fun r _ hr => bZeroSpComponentEq_notMem c r hr)).symm

/-- **The product restricts on EVERY chart to the actual chart fibre ideal.** -/
theorem bZeroSpGlobalFiberIdeal_chart (c : BZeroSpChart) :
    bZeroSpGlobalFiberIdeal.comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c}) := by
  rw [bZeroSpGlobalFiberIdeal, idealSheaf_comap_finset_prod_of_isOpenImmersion]
  simp only [bZeroSpGlobalComponentIdeal_chart]
  rw [← specIdealSheafOfIdeal_finset_prod, ← ideal_span_singleton_finset_prod,
    bZeroSpComponentEq_prod_univ]

/-- **SG3, product kernel**: the kernel of the inclusion of the ACTUAL central fibre is the
product over all ten global component ideals. -/
theorem bZeroSpGlobalFiberIdeal_eq_product :
    bZeroSpZeroFiberIncl.ker = ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r :=
  bZeroSpIdealSheaf_ext fun c => by
    rw [bZeroSpZeroFiberKer_chart, ← bZeroSpGlobalFiberIdeal, bZeroSpGlobalFiberIdeal_chart]

/-- The chart fibre ideals are radical (reducedness of the actual chart fibres). -/
theorem bZeroSpFiberEq_span_isRadical (c : BZeroSpChart) :
    (Ideal.span {bZeroSpFiberEq c}).IsRadical :=
  (Ideal.isRadical_iff_quotient_reduced _).mpr (bZeroSpFiberChart_isReduced c)

/-- **SG3, radicality of the product** of the ten global component ideals. -/
theorem bZeroSpGlobalFiberIdeal_isRadical :
    bZeroSpGlobalFiberIdeal.radical = bZeroSpGlobalFiberIdeal :=
  bZeroSpIdealSheaf_radical_eq_of_charts _ fun c => by
    rw [bZeroSpGlobalFiberIdeal_chart]
    exact specIdealSheafOfIdeal_radical_of_isRadical (bZeroSpFiberEq_span_isRadical c)

/-- The fibre kernel is radical. -/
theorem bZeroSpZeroFiberKer_isRadical :
    bZeroSpZeroFiberIncl.ker.radical = bZeroSpZeroFiberIncl.ker := by
  rw [bZeroSpGlobalFiberIdeal_eq_product]
  exact bZeroSpGlobalFiberIdeal_isRadical

/-! ## The canonical isomorphism with the actual central fibre -/

/-- **SG3, the canonical isomorphism over `BZeroSparseResolved`** from the closed subscheme of the
product of the ten global component ideals to the ACTUAL central fibre `BZeroSpZeroFiber`. -/
def bZeroSpGlobalFiberIdealIso : bZeroSpGlobalFiberIdeal.subscheme ≅ BZeroSpZeroFiber :=
  closedImmersionIsoOfKerEq bZeroSpGlobalFiberIdeal.subschemeι bZeroSpZeroFiberIncl
    (by rw [Scheme.IdealSheafData.ker_subschemeι, bZeroSpGlobalFiberIdeal_eq_product]; rfl)

/-- The isomorphism lies OVER `BZeroSparseResolved`. -/
@[reassoc]
theorem bZeroSpGlobalFiberIdealIso_hom_fst :
    bZeroSpGlobalFiberIdealIso.hom ≫ bZeroSpZeroFiberIncl = bZeroSpGlobalFiberIdeal.subschemeι :=
  closedImmersionIsoOfKerEq_hom_comp _ _ _

@[reassoc]
theorem bZeroSpGlobalFiberIdealIso_inv_subschemeι :
    bZeroSpGlobalFiberIdealIso.inv ≫ bZeroSpGlobalFiberIdeal.subschemeι = bZeroSpZeroFiberIncl := by
  rw [← bZeroSpGlobalFiberIdealIso_hom_fst, Iso.inv_hom_id_assoc]

/-- The isomorphism is compatible with the parameter: the product-ideal subscheme maps to `s = 0`. -/
theorem bZeroSpGlobalFiberIdealIso_parameter :
    bZeroSpGlobalFiberIdealIso.hom ≫ pullback.snd bZeroSpParameter (polynomialZeroLocusι ℂ) ≫
        polynomialZeroLocusι ℂ =
      bZeroSpGlobalFiberIdeal.subschemeι ≫ bZeroSpParameter := by
  rw [← pullback.condition, ← Category.assoc, bZeroSpGlobalFiberIdealIso_hom_fst]

/-! ## Finite-descent reconstruction and uniqueness of the fibre ideal -/

/-- **Reconstruction**: the fibre kernel is the finite intersection of the pushforwards of the eight
actual chart fibre ideals. -/
theorem bZeroSpZeroFiberKer_finiteDescent :
    bZeroSpZeroFiberIncl.ker =
      ⨅ c : BZeroSpChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})).map (bZeroSpι c) := by
  conv_lhs => rw [bZeroSpIdealSheaf_eq_iInf_map bZeroSpZeroFiberIncl.ker]
  simp only [bZeroSpZeroFiberKer_chart]

/-- **Uniqueness**: an ideal sheaf on `BZeroSparseResolved` restricting on every chart to the
actual chart fibre ideal is the product of the ten global component ideals (= the fibre kernel). -/
theorem bZeroSpGlobalFiberIdeal_unique (I : BZeroSparseResolved.IdealSheafData)
    (h : ∀ c, I.comap (bZeroSpι c) = specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})) :
    I = ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r :=
  bZeroSpIdealSheaf_ext fun c => by
    rw [h c, ← bZeroSpGlobalFiberIdeal, bZeroSpGlobalFiberIdeal_chart]

end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroSPQRGlobalComponents

@[expose] public section

/-! Point 2: the product of the SAME ten descended components is the ideal
of the ACTUAL literal central fibre on the existing fifteen-chart SPQR family.
No integral normalization or toroidal modification identification is asserted. -/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

def bZeroSPQRGlobalFiberProductIdeal : BZeroResolvedSPQRFamily.IdealSheafData :=
  ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r

theorem bZeroSPQRCommonEq_prod_univ (c : BZeroSPQRChart) :
    ∏ r : BZeroSpRay, bZeroSPQRCommonEq c r =
      ∏ r ∈ bZeroSPQRCommonLabels c, bZeroSPQRCommonEq c r :=
  Finset.prod_subset (Finset.subset_univ _)
    (fun r _ hr => bZeroSPQRCommonEq_notMem c r hr) |>.symm

theorem bZeroSPQRGlobalFiberProductIdeal_chart (c : BZeroSPQRChart) :
    bZeroSPQRGlobalFiberProductIdeal.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c}) := by
  rw [bZeroSPQRGlobalFiberProductIdeal, idealSheaf_comap_finset_prod_of_isOpenImmersion]
  simp only [bZeroSPQRGlobalComponentIdeal_chart]
  rw [← specIdealSheafOfIdeal_finset_prod, ← ideal_span_singleton_finset_prod,
    bZeroSPQRCommonEq_prod_univ, ← bZeroSPQRCommonFiber_span]

/-- Scheme-theoretic equality, not equality of supports alone. -/
theorem bZeroSPQRGlobalFiberProductIdeal_eq_literal :
    bZeroSPQRGlobalFiberProductIdeal = bZeroSPQRLiteralFiberIdeal :=
  bZeroSPQRLiteralFiberIdeal_unique _ bZeroSPQRGlobalFiberProductIdeal_chart

theorem bZeroSPQRLiteralFiberKer_eq_product :
    bZeroSPQRLiteralFiberι.ker = ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r :=
  bZeroSPQRGlobalFiberProductIdeal_eq_literal.symm

theorem bZeroSPQRGlobalFiberProductIdeal_radical :
    bZeroSPQRGlobalFiberProductIdeal.radical = bZeroSPQRGlobalFiberProductIdeal := by
  rw [bZeroSPQRGlobalFiberProductIdeal_eq_literal, bZeroSPQRLiteralFiberIdeal_radical]

theorem bZeroSPQRGlobalFiberProductIdeal_descent :
    bZeroSPQRGlobalFiberProductIdeal =
      ⨅ c : BZeroSPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})).map (bZeroSPQRChartι c) := by
  rw [bZeroSPQRGlobalFiberProductIdeal_eq_literal, bZeroSPQRLiteralFiberIdeal_descent]

theorem bZeroSPQRGlobalFiberProductIdeal_unique (I : BZeroResolvedSPQRFamily.IdealSheafData)
    (hI : ∀ c, I.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})) :
    I = ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r := by
  rw [← bZeroSPQRGlobalFiberProductIdeal, bZeroSPQRGlobalFiberProductIdeal_eq_literal]
  exact bZeroSPQRLiteralFiberIdeal_unique I hI

def bZeroSPQRGlobalFiberProductIso :
    bZeroSPQRGlobalFiberProductIdeal.subscheme ≅ BZeroResolvedSPQRZeroFiber :=
  closedImmersionIsoOfKerEq bZeroSPQRGlobalFiberProductIdeal.subschemeι
    bZeroSPQRLiteralFiberι
    (by rw [Scheme.IdealSheafData.ker_subschemeι];
        exact bZeroSPQRGlobalFiberProductIdeal_eq_literal)

@[reassoc]
theorem bZeroSPQRGlobalFiberProductIso_toFamily :
    bZeroSPQRGlobalFiberProductIso.hom ≫ bZeroSPQRLiteralFiberι =
      bZeroSPQRGlobalFiberProductIdeal.subschemeι :=
  closedImmersionIsoOfKerEq_hom_comp _ _ _

@[reassoc]
theorem bZeroSPQRGlobalFiberProductIso_inv_toFamily :
    bZeroSPQRGlobalFiberProductIso.inv ≫ bZeroSPQRGlobalFiberProductIdeal.subschemeι =
      bZeroSPQRLiteralFiberι := by
  rw [← bZeroSPQRGlobalFiberProductIso_toFamily, Iso.inv_hom_id_assoc]

theorem bZeroSPQRGlobalFiberProductIso_parameter :
    bZeroSPQRGlobalFiberProductIso.hom ≫
        pullback.snd bZeroResolvedSPQRParameter (polynomialZeroLocusι ℂ) ≫
        polynomialZeroLocusι ℂ =
      bZeroSPQRGlobalFiberProductIdeal.subschemeι ≫ bZeroResolvedSPQRParameter := by
  rw [← pullback.condition, ← Category.assoc, bZeroSPQRGlobalFiberProductIso_toFamily]

/-- Closed point-2 consumer with no extra geometric hypotheses. -/
theorem bZeroSPQRGlobalFiberProduct_complete :
    bZeroSPQRLiteralFiberι.ker = ∏ r : BZeroSpRay, bZeroSPQRGlobalComponentIdeal r ∧
    (∀ c, bZeroSPQRGlobalFiberProductIdeal.comap (bZeroSPQRChartι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})) ∧
    bZeroSPQRGlobalFiberProductIdeal.radical = bZeroSPQRGlobalFiberProductIdeal ∧
    bZeroSPQRGlobalFiberProductIdeal =
      ⨅ c : BZeroSPQRChart,
        (specIdealSheafOfIdeal (Ideal.span {bZeroSPQRFiberEq c})).map (bZeroSPQRChartι c) ∧
    bZeroSPQRGlobalFiberProductIso.hom ≫ bZeroSPQRLiteralFiberι =
      bZeroSPQRGlobalFiberProductIdeal.subschemeι :=
  ⟨bZeroSPQRLiteralFiberKer_eq_product, bZeroSPQRGlobalFiberProductIdeal_chart,
    bZeroSPQRGlobalFiberProductIdeal_radical, bZeroSPQRGlobalFiberProductIdeal_descent,
    bZeroSPQRGlobalFiberProductIso_toFamily⟩

end
end E11Paper1.Chart4

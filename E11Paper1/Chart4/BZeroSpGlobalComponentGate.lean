module

public import E11Paper1.Chart4.BZeroSpGlobalFiberProduct

@[expose] public section

/-!
# SPARSE-GLOBAL-COMPONENT-DESCENT, part 4 (SG4): the hypothesis-free gate consumer

Bundles SG1–SG3 on the EXISTING scheme `BZeroSparseResolved`, its eight actual chart embeddings
`bZeroSpι` and all ten labels `BZeroSpRay`. This is a local sparse component-descent result; it is
not T1-F closure and makes no global normalization/projectivity/crepancy claim.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- **SPARSE-GLOBAL-COMPONENT-DESCENT gate (SG1–SG3), no hypotheses.** -/
theorem bZeroSparseGlobalComponents_completeGate :
    -- SG1: exact chart restriction on every chart, for every ray
    (∀ r c, (bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c r})) ∧
    -- SG1: absent labels give the top ideal
    (∀ r c, r ∉ bZeroSpLabels c → (bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) = ⊤) ∧
    -- SG1: ring-ideal transport on all 64 ordered overlaps (all four presence cases)
    (∀ (r : BZeroSpRay) (i j : BZeroSpChart),
      (Ideal.span {bZeroSpOverlapEq j i r}).map (bZeroSpGlueInput.tau i j) =
        Ideal.span {bZeroSpOverlapEq i j r}) ∧
    -- SG1: the same as ideal-sheaf equalities on the overlaps of the genuine glue data
    (∀ (r : BZeroSpRay) (i j : BZeroSpChart),
      (bZeroSpChartComponentIdeal i r).comap (bZeroSpGlueInput.glueData.f i j) =
        (bZeroSpChartComponentIdeal j r).comap
          (bZeroSpGlueInput.glueData.t i j ≫ bZeroSpGlueInput.glueData.f j i)) ∧
    -- SG1: and on the actual intersections `U_i ×_X U_j`
    (∀ (r : BZeroSpRay) (i j : BZeroSpChart),
      (bZeroSpChartComponentIdeal i r).comap (pullback.fst (bZeroSpι i) (bZeroSpι j)) =
        (bZeroSpChartComponentIdeal j r).comap (pullback.snd (bZeroSpι i) (bZeroSpι j))) ∧
    -- SG1: uniqueness
    (∀ r (I : BZeroSparseResolved.IdealSheafData),
      (∀ c, I.comap (bZeroSpι c) = specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c r})) →
        I = bZeroSpGlobalComponentIdeal r) ∧
    -- SG2: quasi-coherence condition and radicality
    (∀ r (U : BZeroSparseResolved.affineOpens) (f : Γ(BZeroSparseResolved, U)),
      ((bZeroSpGlobalComponentIdeal r).ideal U).map
          (BZeroSparseResolved.presheaf.map (homOfLE (BZeroSparseResolved.basicOpen_le f)).op).hom =
        (bZeroSpGlobalComponentIdeal r).ideal (BZeroSparseResolved.affineBasicOpen f)) ∧
    (∀ r, (bZeroSpGlobalComponentIdeal r).radical = bZeroSpGlobalComponentIdeal r) ∧
    -- SG2: closed immersions into the same sparse resolution, with kernel the global ideal
    (∀ r, IsClosedImmersion (bZeroSpComponentι r) ∧
      (bZeroSpComponentι r).ker = bZeroSpGlobalComponentIdeal r) ∧
    -- SG2: precise chart restriction of the immersions
    (∀ r c, (bZeroSpComponentChartIso r c).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSpComponentEq c r}))) =
      pullback.fst (bZeroSpι c) (bZeroSpComponentι r)) ∧
    (∀ r c, bZeroSpComponentChartι r c ≫ bZeroSpComponentι r =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {bZeroSpComponentEq c r}))) ≫
        bZeroSpι c) ∧
    (∀ r (z : BZeroSpComponentSubscheme r), ∃ c y, bZeroSpComponentChartι r c y = z) ∧
    -- SG3: the fibre kernel on every chart, the product, its chart restriction and radicality
    (∀ c, bZeroSpZeroFiberIncl.ker.comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})) ∧
    (bZeroSpZeroFiberIncl.ker = ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r) ∧
    (∀ c, (∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r).comap (bZeroSpι c) =
      specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})) ∧
    ((∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r).radical =
      ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r) ∧
    -- SG3: the canonical isomorphism over the sparse resolution with the ACTUAL central fibre
    (bZeroSpGlobalFiberIdealIso.hom ≫ bZeroSpZeroFiberIncl = bZeroSpGlobalFiberIdeal.subschemeι) ∧
    -- SG3: finite-descent reconstruction and uniqueness
    (bZeroSpZeroFiberIncl.ker = ⨅ c : BZeroSpChart,
      (specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})).map (bZeroSpι c)) ∧
    (∀ I : BZeroSparseResolved.IdealSheafData,
      (∀ c, I.comap (bZeroSpι c) = specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq c})) →
        I = ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r) :=
  ⟨bZeroSpGlobalComponentIdeal_chart, bZeroSpGlobalComponentIdeal_chart_absent,
    fun r i j => bZeroSpOverlapEq_transport i j r,
    bZeroSpChartComponentIdeal_overlapCompatible, bZeroSpChartComponentIdeal_pullbackCompatible,
    bZeroSpGlobalComponentIdeal_unique, bZeroSpGlobalComponentIdeal_quasiCoherent,
    bZeroSpGlobalComponentIdeal_isRadical,
    fun r => ⟨inferInstance, bZeroSpComponentι_ker r⟩,
    bZeroSpComponentChartIso_hom_comp, bZeroSpComponentChartι_comp,
    bZeroSpComponentSubscheme_cover, bZeroSpZeroFiberKer_chart,
    bZeroSpGlobalFiberIdeal_eq_product, bZeroSpGlobalFiberIdeal_chart,
    bZeroSpGlobalFiberIdeal_isRadical, bZeroSpGlobalFiberIdealIso_hom_fst,
    bZeroSpZeroFiberKer_finiteDescent, bZeroSpGlobalFiberIdeal_unique⟩

/-! ## Independently typed examples -/

/-- Exact chart restriction: the exceptional ray `AB` on the midpoint chart `m1`. -/
example : (bZeroSpGlobalComponentIdeal .AB).comap (bZeroSpι .m1) =
    specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq .m1 .AB}) :=
  bZeroSpGlobalComponentIdeal_chart .AB .m1

/-- Exact chart restriction for a present label, as the toric coordinate: `A` on `cA`. -/
example : (bZeroSpGlobalComponentIdeal .A).comap (bZeroSpι .cA) =
    specIdealSheafOfIdeal (Ideal.span {(spX 1 : BZeroSpChartRing .cA)}) :=
  bZeroSpGlobalComponentIdeal_chart_present .A .cA (by decide)

/-- Absent label: the corner ray `A` does not meet chart `cB`, so the restriction is top. -/
example : (bZeroSpGlobalComponentIdeal .A).comap (bZeroSpι .cB) = ⊤ :=
  bZeroSpGlobalComponentIdeal_chart_absent .A .cB (by decide)

/-- Absent label: its local equation is `1`. -/
example : bZeroSpComponentEq .cB .A = 1 := bZeroSpComponentEq_notMem .cB .A (by decide)

/-- Absent label: the chart preimage of the component subscheme is empty. -/
example : IsEmpty (pullback (bZeroSpι .cB) (bZeroSpComponentι .A) : Scheme) :=
  bZeroSpComponentChart_absent_isEmpty .A .cB (by decide)

/-- Present/absent overlap compatibility (`A` on `cA`, absent on `cB`). -/
example : (bZeroSpChartComponentIdeal .cA .A).comap (bZeroSpGlueInput.glueData.f .cA .cB) =
    (bZeroSpChartComponentIdeal .cB .A).comap
      (bZeroSpGlueInput.glueData.t .cA .cB ≫ bZeroSpGlueInput.glueData.f .cB .cA) :=
  bZeroSpChartComponentIdeal_overlapCompatible .A .cA .cB

/-- Absent/present overlap compatibility (`A` absent on `cB`, present on `cA`). -/
example : (bZeroSpChartComponentIdeal .cB .A).comap (bZeroSpGlueInput.glueData.f .cB .cA) =
    (bZeroSpChartComponentIdeal .cA .A).comap
      (bZeroSpGlueInput.glueData.t .cB .cA ≫ bZeroSpGlueInput.glueData.f .cA .cB) :=
  bZeroSpChartComponentIdeal_overlapCompatible .A .cB .cA

/-- Present/present overlap compatibility on the actual intersection (`AB` on `cA` and `m3`). -/
example : (bZeroSpChartComponentIdeal .cA .AB).comap (pullback.fst (bZeroSpι .cA) (bZeroSpι .m3)) =
    (bZeroSpChartComponentIdeal .m3 .AB).comap (pullback.snd (bZeroSpι .cA) (bZeroSpι .m3)) :=
  bZeroSpChartComponentIdeal_pullbackCompatible .AB .cA .m3

/-- Uniqueness. -/
example (I : BZeroSparseResolved.IdealSheafData)
    (h : ∀ c, I.comap (bZeroSpι c) = specIdealSheafOfIdeal (Ideal.span {bZeroSpComponentEq c .CD})) :
    I = bZeroSpGlobalComponentIdeal .CD :=
  bZeroSpGlobalComponentIdeal_unique .CD I h

/-- Radicality of a component ideal and of the product. -/
example : (bZeroSpGlobalComponentIdeal .BD).radical = bZeroSpGlobalComponentIdeal .BD :=
  bZeroSpGlobalComponentIdeal_isRadical .BD

example : bZeroSpGlobalFiberIdeal.radical = bZeroSpGlobalFiberIdeal :=
  bZeroSpGlobalFiberIdeal_isRadical

/-- Product kernel of the ACTUAL central fibre inclusion. -/
example : (pullback.fst bZeroSpParameter (polynomialZeroLocusι ℂ)).ker =
    ∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r :=
  bZeroSpGlobalFiberIdeal_eq_product

/-- The product restricted to chart `m2` is the actual fibre ideal `(y1 y2 y3 y4)`. -/
example : (∏ r : BZeroSpRay, bZeroSpGlobalComponentIdeal r).comap (bZeroSpι .m2) =
    specIdealSheafOfIdeal (Ideal.span {bZeroSpFiberEq .m2}) :=
  bZeroSpGlobalFiberIdeal_chart .m2

/-- The isomorphism with the actual central fibre lies over the sparse resolution. -/
example : bZeroSpGlobalFiberIdealIso.hom ≫ pullback.fst bZeroSpParameter (polynomialZeroLocusι ℂ) =
    bZeroSpGlobalFiberIdeal.subschemeι :=
  bZeroSpGlobalFiberIdealIso_hom_fst

example : bZeroSpGlobalFiberIdeal.subscheme ≅ BZeroSpZeroFiber := bZeroSpGlobalFiberIdealIso

end
end E11Paper1.Chart4

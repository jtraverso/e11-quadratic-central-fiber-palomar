module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Quadratic

@[expose] public section

/-!
# BZERO-CHART1-LITERAL-QUADRATIC: the complete bounded gate

`bZeroChart1LiteralQuadratic_completeGate` combines Q1–Q5 on the ONE literal pullback
`BZeroChart1QuadraticFamily` of the NEW glued family `BZeroChart1OrderedModifiedFamily` along
`Spec.map (squareParameterRingHom ℂ)`.  It has no hypotheses.

Scope: only the third x2 quadratic chart is proved smooth; the whole quadratic family is NOT
claimed smooth and its `s = 0` fibre is NOT claimed strict SNC.  No normalization, refinement,
blow-up universal property, other original charts or global T1-F.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- **BZERO-CHART1-LITERAL-QUADRATIC, complete gate (Q1–Q5).** -/
theorem bZeroChart1LiteralQuadratic_completeGate :
    -- Q1: the literal pullback along `t = s²`, its parameters and maps
    IsPullback bZeroChart1QuadToModified bZeroChart1QuadParameter bZeroChart1Parameter
      bZeroIncidenceSquareParameter ∧
    bZeroIncidenceSquareParameter =
      Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ)) ∧
    bZeroChart1QuadOriginalParameter =
      bZeroChart1QuadParameter ≫ bZeroIncidenceSquareParameter ∧
    bZeroChart1QuadToGlobal ≫ originalPencilGlobalFamilyParameter =
      bZeroChart1QuadParameter ≫ bZeroIncidenceSquareParameter ∧
    bZeroChart1QuadToGlobal = bZeroChart1QuadToIncidence ≫ bZeroIncidenceGluedToGlobal ∧
    bZeroChart1Parameter = bZeroChart1ToGlobal ≫ originalPencilGlobalFamilyParameter ∧
    -- Q2: four actual affine chart pullback isomorphisms, open embeddings, all-point cover
    (∀ c, bZeroChart1QuadChartι c =
      (bZeroChart1QuadChartIso c).inv ≫ pullback.snd (bZeroChart1RawChartι c) _) ∧
    (∀ c, IsOpenImmersion (bZeroChart1QuadChartι c)) ∧
    (∀ z : BZeroChart1QuadraticFamily, ∃ c w, bZeroChart1QuadChartι c w = z) ∧
    (∀ c, IsOpenImmersion (bZeroChart1RawChartι c)) ∧
    -- Q2: on each chart: map to the modified family, `s`, `t`, the original global family
    (∀ c, bZeroChart1QuadChartι c ≫ bZeroChart1QuadToModified =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1RawChartι c) ∧
    (∀ c, bZeroChart1QuadChartι c ≫ bZeroChart1QuadParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.root _ : BZeroChart1QuadChartRing c)))) ∧
    (∀ c, bZeroChart1QuadChartι c ≫ bZeroChart1QuadOriginalParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ)
        (AdjoinRoot.of _ (chartX 4) : BZeroChart1QuadChartRing c)))) ∧
    (∀ c, bZeroChart1QuadChartι c ≫ bZeroChart1QuadToGlobal =
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of _)) ≫ bZeroChart1RawChartι c ≫
        bZeroChart1ToGlobal) ∧
    (bZeroChart1RawChartι .sparse ≫ bZeroChart1ToGlobal = bZeroIncidenceChartToGlobal .sparse ∧
      bZeroChart1RawChartι .secondSlope ≫ bZeroChart1ToGlobal = bZeroSecondChartToGlobal .slope ∧
      bZeroChart1RawChartι .thirdX2 ≫ bZeroChart1ToGlobal = bZeroThirdChartToGlobal .x2 ∧
      bZeroChart1RawChartι .thirdSlope ≫ bZeroChart1ToGlobal =
        bZeroThirdChartToGlobal .slope) ∧
    -- Q2: explicit quotient-algebra identification after `x4 ↦ s²`
    (∀ rels : Fin 2 → BZeroIncidenceAmbient,
      bZeroQuadSubstEquiv rels (AdjoinRoot.root _) = Ideal.Quotient.mk _ (MvPolynomial.X 4) ∧
      ∀ p, bZeroQuadSubstEquiv rels (AdjoinRoot.of _ (Ideal.Quotient.mk _ p)) =
        Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (MvPolynomial.X 4 ^ 2) p)) ∧
    (bZeroQuadSubstRelations (bZeroChart1ChartRels .thirdX2) = bZeroThirdX2QuadRelations ∧
      ∀ c j, bZeroQuadSubstRelations (bZeroChart1ChartRels c) j =
        BZeroSaturationTask.substVar 4 (MvPolynomial.X 4 ^ 2) (bZeroChart1ChartRels c j)) ∧
    -- Q3: base change of the six existing pair-intersection squares
    (IsPullback (bZeroChart1QuadOverlapFst (c := .thirdX2) bZeroQRInclQ)
        (bZeroChart1QuadOverlapSnd (c := .thirdX2) (c' := .thirdSlope) bZeroQRInclQ
          bZeroQRInclR bZeroChart1Raw_pullback_QR.w)
        (bZeroChart1QuadChartι .thirdX2) (bZeroChart1QuadChartι .thirdSlope) ∧
      IsPullback (bZeroChart1QuadOverlapFst (c := .secondSlope) bZeroPRInclP)
        (bZeroChart1QuadOverlapSnd (c := .secondSlope) (c' := .thirdSlope) bZeroPRInclP
          bZeroPRInclR bZeroChart1Raw_pullback_PR.w)
        (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdSlope) ∧
      IsPullback (bZeroChart1QuadOverlapFst (c := .sparse) (bZeroIncidenceOverlapInclusion .sparse))
        (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .secondSlope)
          (bZeroIncidenceOverlapInclusion .sparse) bZeroSPInclP bZeroChart1Raw_pullback_SP.w)
        (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .secondSlope) ∧
      IsPullback (bZeroChart1QuadOverlapFst (c := .secondSlope)
          (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP))
        (bZeroChart1QuadOverlapSnd (c := .secondSlope) (c' := .thirdX2)
          (pullback.fst bZeroPRInclR bZeroQRInclR ≫ bZeroPRInclP)
          (pullback.snd bZeroPRInclR bZeroQRInclR ≫ bZeroQRInclQ) bZeroChart1Raw_pullback_PQ.w)
        (bZeroChart1QuadChartι .secondSlope) (bZeroChart1QuadChartι .thirdX2) ∧
      IsPullback (bZeroChart1QuadOverlapFst (c := .sparse)
          (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
        (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .thirdSlope)
          (pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
          (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroChart1Raw_pullback_SR.w)
        (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .thirdSlope) ∧
      IsPullback (bZeroChart1QuadOverlapFst (c := .sparse)
          (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
            pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse))
        (bZeroChart1QuadOverlapSnd (c := .sparse) (c' := .thirdX2)
          (pullback.fst (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
            pullback.fst bZeroSPInclP bZeroPRInclP ≫ bZeroIncidenceOverlapInclusion .sparse)
          (pullback.snd (pullback.snd bZeroSPInclP bZeroPRInclP ≫ bZeroPRInclR) bZeroQRInclR ≫
            bZeroQRInclQ) bZeroChart1Raw_pullback_SQ.w)
        (bZeroChart1QuadChartι .sparse) (bZeroChart1QuadChartι .thirdX2)) ∧
    -- Q3: effective overlap coherence (quadratic family, original global family, `t`, `s`)
    (∀ {V : Scheme} {c c' : BZeroChart1Chart}
      {fst : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c)))}
      {snd : V ⟶ Spec (CommRingCat.of (BZeroRawChartRing (bZeroChart1ChartRels c')))}
      (h : IsPullback fst snd (bZeroChart1RawChartι c) (bZeroChart1RawChartι c')),
      IsPullback (bZeroChart1QuadOverlapFst fst) (bZeroChart1QuadOverlapSnd fst snd h.w)
        (bZeroChart1QuadChartι c) (bZeroChart1QuadChartι c') ∧
      bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫ bZeroChart1QuadToGlobal =
        bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
          bZeroChart1QuadToGlobal ∧
      bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫
          bZeroChart1QuadOriginalParameter =
        bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
          bZeroChart1QuadOriginalParameter ∧
      bZeroChart1QuadOverlapFst fst ≫ bZeroChart1QuadChartι c ≫ bZeroChart1QuadParameter =
        bZeroChart1QuadOverlapSnd fst snd h.w ≫ bZeroChart1QuadChartι c' ≫
          bZeroChart1QuadParameter) ∧
    -- Q4: the literal `s = 0` fibre: quotient charts, open embeddings, all-point cover
    (∀ c, IsOpenImmersion (bZeroChart1QuadZeroFiberι c)) ∧
    (∀ z : BZeroChart1QuadZeroFiber, ∃ c w, bZeroChart1QuadZeroFiberι c w = z) ∧
    -- Q4: scheme isomorphism with the old literal `t = 0` fibre, commuting with the maps
    polynomialZeroLocusι ℂ ≫ bZeroIncidenceSquareParameter = polynomialZeroLocusι ℂ ∧
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ) =
      pullback.fst bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) ≫
        bZeroChart1QuadToModified ∧
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.snd bZeroChart1Parameter (polynomialZeroLocusι ℂ) =
      pullback.snd bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) ∧
    bZeroChart1QuadZeroFiberComparison.hom ≫
        pullback.fst bZeroChart1Parameter (polynomialZeroLocusι ℂ) ≫ bZeroChart1ToGlobal =
      pullback.fst bZeroChart1QuadParameter (polynomialZeroLocusι ℂ) ≫
        bZeroChart1QuadToGlobal ∧
    -- Q5: the third x2 quadratic chart is smooth (transported through the Q2 identification)
    Algebra.Smooth ℂ (BZeroChart1QuadChartRing .thirdX2) ∧
    Smooth (bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadStructureMap) :=
  ⟨bZeroChart1Quad_isPullback, rfl, bZeroChart1Quad_t_eq_s_sq, bZeroChart1Quad_literal_square,
    bZeroChart1QuadToGlobal_eq, bZeroChart1Parameter_eq_global,
    bZeroChart1QuadChartι_eq, fun _ => inferInstance, bZeroChart1QuadChart_cover,
    fun _ => inferInstance,
    bZeroChart1QuadChartι_toModified, bZeroChart1QuadChartι_parameter,
    bZeroChart1QuadChartι_originalParameter, bZeroChart1QuadChartι_toGlobal,
    bZeroChart1RawChartι_toGlobal,
    fun rels => ⟨bZeroQuadSubstEquiv_root rels, bZeroQuadSubstEquiv_of rels⟩,
    bZeroChart1ChartRels_subst,
    ⟨bZeroChart1Quad_pullback_QR, bZeroChart1Quad_pullback_PR, bZeroChart1Quad_pullback_SP,
      bZeroChart1Quad_pullback_PQ, bZeroChart1Quad_pullback_SR, bZeroChart1Quad_pullback_SQ⟩,
    fun h => ⟨bZeroChart1Quad_baseChange_square h, (bZeroChart1Quad_overlap_coherence h).2⟩,
    fun _ => inferInstance, bZeroChart1QuadZeroFiber_cover,
    polynomialZeroLocusι_squareParameter, bZeroChart1QuadZeroFiberComparison_fst,
    bZeroChart1QuadZeroFiberComparison_snd, bZeroChart1QuadZeroFiberComparison_toGlobal,
    bZeroChart1QuadChart_thirdX2_algebraSmooth, bZeroChart1QuadChart_thirdX2_smooth⟩

/-! ## Concrete consumer examples -/

/-- Consumer: `t = s²` on the quadratic family, through the original global family. -/
example : bZeroChart1QuadToGlobal ≫ originalPencilGlobalFamilyParameter =
    bZeroChart1QuadParameter ≫ Spec.map (CommRingCat.ofHom (squareParameterRingHom ℂ)) :=
  bZeroChart1LiteralQuadratic_completeGate.2.2.2.1

/-- Consumer: every scheme point of the quadratic family lies in a quadratic chart. -/
example (z : BZeroChart1QuadraticFamily) : ∃ c w, bZeroChart1QuadChartι c w = z :=
  bZeroChart1LiteralQuadratic_completeGate.2.2.2.2.2.2.2.2.1 z

/-- Consumer: the literal `s = 0` fibre is isomorphic to the old literal `t = 0` fibre. -/
example : Nonempty (BZeroChart1QuadZeroFiber ≅ BZeroChart1ZeroFiber) :=
  ⟨bZeroChart1QuadZeroFiberComparison⟩

/-- Consumer: smoothness of the open third x2 quadratic chart over `Spec ℂ`. -/
example : Smooth (bZeroChart1QuadChartι .thirdX2 ≫ bZeroChart1QuadStructureMap) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    bZeroChart1LiteralQuadratic_completeGate
  exact h

/-- Consumer: the base-changed `Q ∩ R` square in the quadratic family. -/
example : IsPullback (bZeroChart1QuadOverlapFst (c := .thirdX2) bZeroQRInclQ)
    (bZeroChart1QuadOverlapSnd (c := .thirdX2) (c' := .thirdSlope) bZeroQRInclQ
      bZeroQRInclR bZeroChart1Raw_pullback_QR.w)
    (bZeroChart1QuadChartι .thirdX2) (bZeroChart1QuadChartι .thirdSlope) :=
  bZeroChart1Quad_pullback_QR

end
end E11Paper1.Chart4

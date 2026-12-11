module

public import E11Paper1.Chart4.BZeroPROverlapMaps

@[expose] public section

/-!
# BZERO-RESOLVED-PR-OVERLAP, PR4: literal fibre and component ideals on the comparison

On the two affine chart comparisons `bZeroPRE1 : U1[1/b] ≃ R_w[1/h₂]` and
`bZeroPRE4 : U4[1/b] ≃ R_s[1/h₂]`:

* the literal `s = 0` fibre equations correspond EXACTLY (as elements, not only up to units):
  `a b q ↦ w r` and `-(b v c) ↦ -(x3 v_R)`;
* the actual component ideals correspond with the labels
  `R.exceptional ↔ P.Eac`, `R.rStrict ↔ P.Dc`, `R.vStrict ↔ P.Da`
  (`bZeroPRComponentLabel`); components absent from a chart have equation `1` on both sides;
* the remaining `P` components (`Ebc` on `U1`, `Eab` on `U4`: the slope `b`, and the absent
  ones) are UNITS on the overlap.

The existing global properties are preserved on the SAME models: the whole preimages are open
subschemes of the EXISTING `BZeroSecondSlopeResolved` / `BZeroThirdSlopeResolved`, are smooth over
`ℂ`, and their literal `s = 0` fibres are reduced open subschemes of the EXISTING literal fibres.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The literal fibre equations -/

theorem bZeroSSFiberEq_u1 : bZeroSSFiberEq .u1 = (ssX 1 * ssX 2 * ssX 3 : BZeroSSChartRing .u1) := by
  simp [bZeroSSFiberEq, bZeroSSToric]

theorem bZeroSSFiberEq_u4 :
    bZeroSSFiberEq .u4 = (-(ssX 1 * ssX 2 * ssX 3) : BZeroSSChartRing .u4) := by
  simp [bZeroSSFiberEq, bZeroSSToric]

/-- **The literal fibre equation is transported EXACTLY on the first comparison**:
`a b q ↦ w r`. -/
theorem bZeroPRE1_fiberEq :
    bZeroPRE1 (algebraMap _ PRU1 (bZeroSSFiberEq .u1)) = algebraMap _ PRRw (bZeroResFiberEq .w) := by
  rw [bZeroPRE1_algebraMap, bZeroSSFiberEq_u1, map_mul, map_mul, prF1_X, prF1_X, prF1_X]
  simp only [prF1Vals, Matrix.cons_val, bZeroResFiberEq, map_mul]
  linear_combination (rlw 2 * rlw 3) * rlw_inv

/-- **The literal fibre equation is transported EXACTLY on the second comparison**:
`-(b v c) ↦ -(x3 v_R)`. -/
theorem bZeroPRE4_fiberEq :
    bZeroPRE4 (algebraMap _ PRU4 (bZeroSSFiberEq .u4)) = algebraMap _ PRRs (bZeroResFiberEq .s) := by
  rw [bZeroPRE4_algebraMap, bZeroSSFiberEq_u4, map_neg, map_mul, map_mul, prF4_X, prF4_X, prF4_X]
  simp only [prF4Vals, Matrix.cons_val, bZeroResFiberEq, map_mul, map_neg]
  linear_combination (-(rls 3 * rls 2)) * rls_inv

theorem ideal_map_span_singleton_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (x : A) : Ideal.map e (Ideal.span {x}) = Ideal.span {e x} := by
  rw [Ideal.map_span, Set.image_singleton]

/-- **Fibre ideals correspond on both chart comparisons.** -/
theorem bZeroPR_fiberIdeals :
    Ideal.map bZeroPRE1 (Ideal.span {algebraMap _ PRU1 (bZeroSSFiberEq .u1)}) =
        Ideal.span {algebraMap _ PRRw (bZeroResFiberEq .w)} ∧
      Ideal.map bZeroPRE4 (Ideal.span {algebraMap _ PRU4 (bZeroSSFiberEq .u4)}) =
        Ideal.span {algebraMap _ PRRs (bZeroResFiberEq .s)} := by
  rw [ideal_map_span_singleton_equiv, ideal_map_span_singleton_equiv, bZeroPRE1_fiberEq,
    bZeroPRE4_fiberEq]
  exact ⟨rfl, rfl⟩

/-! ## The component ideals -/

/-- The label correspondence of the components on the PR overlap:
`exceptional ↦ Eac`, `rStrict ↦ Dc`, `vStrict ↦ Da`. -/
def bZeroPRComponentLabel : BZeroResComponent → BZeroSSComponent
  | .exceptional => .Eac
  | .rStrict => .Dc
  | .vStrict => .Da

theorem bZeroPRComponentLabel_injective : Function.Injective bZeroPRComponentLabel := by
  intro r r' h
  cases r <;> cases r' <;> first | rfl | exact absurd h (by decide)

theorem rlw4_isUnit : IsUnit (rlw 4) := IsLocalization.Away.algebraMap_isUnit _
theorem rls4_isUnit : IsUnit (rls 4) := IsLocalization.Away.algebraMap_isUnit _

/-- **Component ideals correspond on the first comparison `U1[1/b] ≃ R_w[1/h₂]`**, for EVERY
component of `R` with the label map `bZeroPRComponentLabel` (absent components: `1 ↦ 1`). -/
theorem bZeroPRE1_componentIdeal (r : BZeroResComponent) :
    Ideal.map bZeroPRE1
        (Ideal.span {algebraMap _ PRU1 (bZeroSSComponentEq .u1 (bZeroPRComponentLabel r))}) =
      Ideal.span {algebraMap _ PRRw (bZeroResComponentEq .w r)} := by
  rw [ideal_map_span_singleton_equiv]
  cases r
  · rw [show bZeroSSComponentEq .u1 (bZeroPRComponentLabel .exceptional) = ssX 1 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx],
      bZeroPRE1_algebraMap, prF1_X]
    simp only [prF1Vals, Matrix.cons_val, bZeroResComponentEq]
    exact Ideal.span_singleton_mul_right_unit rlw4_isUnit _
  · rw [show bZeroSSComponentEq .u1 (bZeroPRComponentLabel .rStrict) = ssX 3 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx],
      bZeroPRE1_algebraMap, prF1_X]
    simp only [prF1Vals, Matrix.cons_val, bZeroResComponentEq]
  · rw [show bZeroSSComponentEq .u1 (bZeroPRComponentLabel .vStrict) = 1 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels]]
    simp [bZeroResComponentEq]

/-- **Component ideals correspond on the second comparison `U4[1/b] ≃ R_s[1/h₂]`.** -/
theorem bZeroPRE4_componentIdeal (r : BZeroResComponent) :
    Ideal.map bZeroPRE4
        (Ideal.span {algebraMap _ PRU4 (bZeroSSComponentEq .u4 (bZeroPRComponentLabel r))}) =
      Ideal.span {algebraMap _ PRRs (bZeroResComponentEq .s r)} := by
  rw [ideal_map_span_singleton_equiv]
  cases r
  · rw [show bZeroSSComponentEq .u4 (bZeroPRComponentLabel .exceptional) = ssX 3 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx],
      bZeroPRE4_algebraMap, prF4_X]
    simp only [prF4Vals, Matrix.cons_val, bZeroResComponentEq]
  · rw [show bZeroSSComponentEq .u4 (bZeroPRComponentLabel .rStrict) = 1 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels]]
    simp [bZeroResComponentEq]
  · rw [show bZeroSSComponentEq .u4 (bZeroPRComponentLabel .vStrict) = ssX 2 by
        simp [bZeroPRComponentLabel, bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx],
      bZeroPRE4_algebraMap, prF4_X]
    simp only [prF4Vals, Matrix.cons_val, bZeroResComponentEq]
    exact Ideal.span_singleton_mul_right_unit rls4_isUnit _

/-- **The `P` components outside the image of the label map are units on the overlap**
(on `U1`: `Ebc = b` is inverted, `Eab`, `Db` are absent). -/
theorem bZeroPR_u1_other_units (r : BZeroSSComponent) (hr : r ∉ Set.range bZeroPRComponentLabel) :
    IsUnit (algebraMap _ PRU1 (bZeroSSComponentEq .u1 r)) := by
  cases r
  · exact absurd ⟨.vStrict, rfl⟩ hr
  · simp [bZeroSSComponentEq, bZeroSSLabels]
  · exact absurd ⟨.rStrict, rfl⟩ hr
  · simp [bZeroSSComponentEq, bZeroSSLabels]
  · exact absurd ⟨.exceptional, rfl⟩ hr
  · rw [show bZeroSSComponentEq .u1 .Ebc = prB1 by
      simp [bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx]]
    exact IsLocalization.Away.algebraMap_isUnit _

/-- **The `P` components outside the image of the label map are units on the overlap**
(on `U4`: `Eab = b` is inverted, `Db`, `Ebc` are absent). -/
theorem bZeroPR_u4_other_units (r : BZeroSSComponent) (hr : r ∉ Set.range bZeroPRComponentLabel) :
    IsUnit (algebraMap _ PRU4 (bZeroSSComponentEq .u4 r)) := by
  cases r
  · exact absurd ⟨.vStrict, rfl⟩ hr
  · simp [bZeroSSComponentEq, bZeroSSLabels]
  · exact absurd ⟨.rStrict, rfl⟩ hr
  · rw [show bZeroSSComponentEq .u4 .Eab = prB4 by
      simp [bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx]]
    exact IsLocalization.Away.algebraMap_isUnit _
  · exact absurd ⟨.exceptional, rfl⟩ hr
  · simp [bZeroSSComponentEq, bZeroSSLabels]

/-! ## Preservation of the existing global properties on the SAME models -/

/-- The whole preimage `P'` is smooth over `ℂ` (open subscheme of the EXISTING smooth `P`). -/
theorem bZeroPRWholeP_smooth : Smooth (bZeroPRPreimageP.ι ≫ bZeroSSStructureMap) := by
  haveI := bZeroSecondSlopeResolved_smooth
  infer_instance

/-- The whole preimage `R'` is smooth over `ℂ` (open subscheme of the EXISTING smooth `R`). -/
theorem bZeroPRWholeR_smooth : Smooth (bZeroPRPreimageR.ι ≫ bZeroResStructureMap) := by
  haveI := bZeroThirdSlopeResolved_smooth
  infer_instance

/-- The literal `s = 0` fibre of `P'` as an open subscheme of the EXISTING literal fibre of `P`. -/
def bZeroPRWholePZeroFiberι :
    pullback (bZeroPRPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ⟶ BZeroSSZeroFiber :=
  (pullbackRightPullbackFstIso bZeroSSParameter (polynomialZeroLocusι ℂ) bZeroPRPreimageP.ι).inv ≫
    pullback.snd _ _

instance : IsOpenImmersion bZeroPRWholePZeroFiberι := by
  unfold bZeroPRWholePZeroFiberι; infer_instance

/-- The literal `s = 0` fibre of `R'` as an open subscheme of the EXISTING literal fibre of `R`. -/
def bZeroPRWholeRZeroFiberι :
    pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ) ⟶ BZeroResZeroFiber :=
  (pullbackRightPullbackFstIso bZeroResParameter (polynomialZeroLocusι ℂ) bZeroPRPreimageR.ι).inv ≫
    pullback.snd _ _

instance : IsOpenImmersion bZeroPRWholeRZeroFiberι := by
  unfold bZeroPRWholeRZeroFiberι; infer_instance

/-- The fibre embedding of `P'` lies over the embedding `P' ⊆ P`. -/
theorem bZeroPRWholePZeroFiberι_fst :
    bZeroPRWholePZeroFiberι ≫ pullback.fst _ _ = pullback.fst _ _ ≫ bZeroPRPreimageP.ι := by
  rw [bZeroPRWholePZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    pullbackRightPullbackFstIso_inv_fst]

/-- The fibre embedding of `R'` lies over the embedding `R' ⊆ R`. -/
theorem bZeroPRWholeRZeroFiberι_fst :
    bZeroPRWholeRZeroFiberι ≫ pullback.fst _ _ = pullback.fst _ _ ≫ bZeroPRPreimageR.ι := by
  rw [bZeroPRWholeRZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    pullbackRightPullbackFstIso_inv_fst]

/-- **The literal `s = 0` fibre of the whole preimage `P'` is reduced.** -/
theorem bZeroPRWholePZeroFiber_isReduced :
    IsReduced (pullback (bZeroPRPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) := by
  haveI := bZeroSSZeroFiber_isReduced
  exact isReduced_of_isOpenImmersion bZeroPRWholePZeroFiberι

/-- **The literal `s = 0` fibre of the whole preimage `R'` is reduced.** -/
theorem bZeroPRWholeRZeroFiber_isReduced :
    IsReduced (pullback (bZeroPRPreimageR.ι ≫ bZeroResParameter) (polynomialZeroLocusι ℂ)) := by
  haveI := bZeroResZeroFiber_isReduced
  exact isReduced_of_isOpenImmersion bZeroPRWholeRZeroFiberι

end
end E11Paper1.Chart4

module

public import E11Paper1.Chart4.BZeroSPOverlapMaps

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, SP4: literal fibre and component ideals on the comparison

On each of the four affine chart comparisons `(spoE p).symm : U_S[1/a] ≃ U_P[1/h]`
(`p1 : cD ↔ U1`, `p2 : cB ↔ U2`, `p3 : m3 ↔ U3`, `p4 : cC ↔ U4`):

* the literal `s = 0` fibre equation `y1 y2 y3 y4` of the sparse chart is sent EXACTLY (as an
  element) to the literal fibre equation of the second-slope chart;
* the actual component ideals correspond with the label map `bZeroSPRayLabel`, read off from the
  actual toric coordinate maps:
  `B ↦ Db`, `C ↦ Da`, `D ↦ Dc`, `BC ↦ Eab`, `BD ↦ Ebc`, `CD ↦ Eac`;
  components absent from a chart have equation `1` on both sides;
* the four unused sparse rays `A, AB, AC, AD` (all of which divide the slope `a = k`) have UNIT
  equations on every comparison chart; every component of `P` is in the image of the label map.

The existing global properties are preserved on the SAME models: the whole preimages are open
subschemes of the EXISTING `BZeroSparseResolved` / `BZeroSecondSlopeResolved`, are smooth over `ℂ`,
and their literal `s = 0` fibres are reduced open subschemes of the EXISTING literal fibres.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The label map -/

/-- **The label correspondence on the SP overlap** (sparse ray ↦ second-slope component), read off
from the toric coordinate maps `G_p`; the rays `A, AB, AC, AD` divide `a = k` and are unused. -/
def bZeroSPRayLabel : BZeroSpRay → Option BZeroSSComponent
  | .B => some .Db
  | .C => some .Da
  | .D => some .Dc
  | .BC => some .Eab
  | .BD => some .Ebc
  | .CD => some .Eac
  | .A => none
  | .AB => none
  | .AC => none
  | .AD => none

theorem bZeroSPRayLabel_injective (r r' : BZeroSpRay) (c : BZeroSSComponent)
    (h : bZeroSPRayLabel r = some c) (h' : bZeroSPRayLabel r' = some c) : r = r' := by
  cases r <;> cases r' <;> cases c <;> simp_all [bZeroSPRayLabel]

/-- Every component of the second-slope model is a label. -/
theorem bZeroSPRayLabel_surjective (c : BZeroSSComponent) : ∃ r, bZeroSPRayLabel r = some c := by
  cases c
  · exact ⟨.C, rfl⟩
  · exact ⟨.B, rfl⟩
  · exact ⟨.D, rfl⟩
  · exact ⟨.BC, rfl⟩
  · exact ⟨.CD, rfl⟩
  · exact ⟨.BD, rfl⟩

/-! ## Helpers -/

theorem spo_ideal_map_span_singleton {A B F : Type} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (x : A) : Ideal.map e (Ideal.span {x}) = Ideal.span {e x} := by
  rw [Ideal.map_span, Set.image_singleton]

theorem spo_span_eq {R : Type} [CommRing R] (x y u : R) (hu : IsUnit u) (h : x = y * u) :
    Ideal.span {x} = Ideal.span {y} := by
  rw [h]; exact Ideal.span_singleton_mul_right_unit hu _

theorem spoPl4_isUnit (p : BZeroSPPiece) : IsUnit (spoPl p 4) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem spoHinv_isUnit (p : BZeroSPPiece) : IsUnit (spoHinv p) :=
  ⟨⟨_, _, by rw [mul_comm]; exact spoH_mul_inv p, spoH_mul_inv p⟩, rfl⟩

theorem spoSymm_X (p : BZeroSPPiece) (k : Fin 5) :
    (spoE p).symm (spoSl p k) = spoGVals p k := by
  rw [spoE_symm_algebraMap, spoG_X]

/-! ## The literal fibre equations -/

/-- **The literal fibre equation is transported EXACTLY on every comparison chart.** -/
theorem bZeroSP_fiberEq (p : BZeroSPPiece) :
    (spoE p).symm (algebraMap _ (SPOS p) (bZeroSpFiberEq (spoS p))) =
      algebraMap _ (SPOP p) (bZeroSSFiberEq (spoP p)) := by
  have hi := spoH_mul_inv p
  rw [spoE_symm_algebraMap, bZeroSpFiberEq, map_mul, map_mul, map_mul, spoG_X, spoG_X, spoG_X,
    spoG_X, bZeroSSFiberEq]
  cases p <;>
  simp only [spoGVals, Matrix.cons_val, spoToricP_p1, spoToricP_p2, spoToricP_p3, spoToricP_p4,
    map_mul, map_neg] at hi ⊢ <;>
  spo_close hi

/-- **Fibre ideals correspond on every comparison chart.** -/
theorem bZeroSP_fiberIdeal (p : BZeroSPPiece) :
    Ideal.map (spoE p).symm (Ideal.span {algebraMap _ (SPOS p) (bZeroSpFiberEq (spoS p))}) =
      Ideal.span {algebraMap _ (SPOP p) (bZeroSSFiberEq (spoP p))} := by
  rw [spo_ideal_map_span_singleton, bZeroSP_fiberEq]

/-! ## The component equations on the charts of the pieces (evaluated) -/

theorem spoCS_p1_A : bZeroSpComponentEq (spoS .p1) .A = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_B : bZeroSpComponentEq (spoS .p1) .B = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_C : bZeroSpComponentEq (spoS .p1) .C = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_D : bZeroSpComponentEq (spoS .p1) .D = (spX 1 : BZeroSpChartRing (spoS .p1)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p1_AB : bZeroSpComponentEq (spoS .p1) .AB = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_AC : bZeroSpComponentEq (spoS .p1) .AC = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_AD : bZeroSpComponentEq (spoS .p1) .AD = (spX 2 : BZeroSpChartRing (spoS .p1)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p1_BC : bZeroSpComponentEq (spoS .p1) .BC = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p1_BD : bZeroSpComponentEq (spoS .p1) .BD = (spX 3 : BZeroSpChartRing (spoS .p1)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p1_CD : bZeroSpComponentEq (spoS .p1) .CD = (spX 4 : BZeroSpChartRing (spoS .p1)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p1_Da : bZeroSSComponentEq (spoP .p1) .Da = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p1_Db : bZeroSSComponentEq (spoP .p1) .Db = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p1_Dc : bZeroSSComponentEq (spoP .p1) .Dc = (ssX 3 : BZeroSSChartRing (spoP .p1)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p1_Eab : bZeroSSComponentEq (spoP .p1) .Eab = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p1_Eac : bZeroSSComponentEq (spoP .p1) .Eac = (ssX 1 : BZeroSSChartRing (spoP .p1)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p1_Ebc : bZeroSSComponentEq (spoP .p1) .Ebc = (ssX 2 : BZeroSSChartRing (spoP .p1)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p2_A : bZeroSpComponentEq (spoS .p2) .A = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p2_B : bZeroSpComponentEq (spoS .p2) .B = (spX 1 : BZeroSpChartRing (spoS .p2)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p2_C : bZeroSpComponentEq (spoS .p2) .C = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p2_D : bZeroSpComponentEq (spoS .p2) .D = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p2_AB : bZeroSpComponentEq (spoS .p2) .AB = (spX 2 : BZeroSpChartRing (spoS .p2)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p2_AC : bZeroSpComponentEq (spoS .p2) .AC = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p2_AD : bZeroSpComponentEq (spoS .p2) .AD = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p2_BC : bZeroSpComponentEq (spoS .p2) .BC = (spX 3 : BZeroSpChartRing (spoS .p2)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p2_BD : bZeroSpComponentEq (spoS .p2) .BD = (spX 4 : BZeroSpChartRing (spoS .p2)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p2_CD : bZeroSpComponentEq (spoS .p2) .CD = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCP_p2_Da : bZeroSSComponentEq (spoP .p2) .Da = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p2_Db : bZeroSSComponentEq (spoP .p2) .Db = (ssX 2 : BZeroSSChartRing (spoP .p2)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p2_Dc : bZeroSSComponentEq (spoP .p2) .Dc = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p2_Eab : bZeroSSComponentEq (spoP .p2) .Eab = (ssX 1 : BZeroSSChartRing (spoP .p2)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p2_Eac : bZeroSSComponentEq (spoP .p2) .Eac = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p2_Ebc : bZeroSSComponentEq (spoP .p2) .Ebc = (ssX 3 : BZeroSSChartRing (spoP .p2)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p3_A : bZeroSpComponentEq (spoS .p3) .A = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_B : bZeroSpComponentEq (spoS .p3) .B = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_C : bZeroSpComponentEq (spoS .p3) .C = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_D : bZeroSpComponentEq (spoS .p3) .D = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_AB : bZeroSpComponentEq (spoS .p3) .AB = (spX 1 : BZeroSpChartRing (spoS .p3)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p3_AC : bZeroSpComponentEq (spoS .p3) .AC = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_AD : bZeroSpComponentEq (spoS .p3) .AD = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p3_BC : bZeroSpComponentEq (spoS .p3) .BC = (spX 4 : BZeroSpChartRing (spoS .p3)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p3_BD : bZeroSpComponentEq (spoS .p3) .BD = (spX 3 : BZeroSpChartRing (spoS .p3)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p3_CD : bZeroSpComponentEq (spoS .p3) .CD = (spX 2 : BZeroSpChartRing (spoS .p3)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p3_Da : bZeroSSComponentEq (spoP .p3) .Da = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p3_Db : bZeroSSComponentEq (spoP .p3) .Db = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p3_Dc : bZeroSSComponentEq (spoP .p3) .Dc = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p3_Eab : bZeroSSComponentEq (spoP .p3) .Eab = (ssX 1 : BZeroSSChartRing (spoP .p3)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p3_Eac : bZeroSSComponentEq (spoP .p3) .Eac = (ssX 2 : BZeroSSChartRing (spoP .p3)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p3_Ebc : bZeroSSComponentEq (spoP .p3) .Ebc = (ssX 3 : BZeroSSChartRing (spoP .p3)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p4_A : bZeroSpComponentEq (spoS .p4) .A = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_B : bZeroSpComponentEq (spoS .p4) .B = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_C : bZeroSpComponentEq (spoS .p4) .C = (spX 1 : BZeroSpChartRing (spoS .p4)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p4_D : bZeroSpComponentEq (spoS .p4) .D = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_AB : bZeroSpComponentEq (spoS .p4) .AB = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_AC : bZeroSpComponentEq (spoS .p4) .AC = (spX 2 : BZeroSpChartRing (spoS .p4)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p4_AD : bZeroSpComponentEq (spoS .p4) .AD = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_BC : bZeroSpComponentEq (spoS .p4) .BC = (spX 3 : BZeroSpChartRing (spoS .p4)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCS_p4_BD : bZeroSpComponentEq (spoS .p4) .BD = 1 := by
  rw [bZeroSpComponentEq, if_neg (by decide)]
theorem spoCS_p4_CD : bZeroSpComponentEq (spoS .p4) .CD = (spX 4 : BZeroSpChartRing (spoS .p4)) := by
  rw [bZeroSpComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p4_Da : bZeroSSComponentEq (spoP .p4) .Da = (ssX 2 : BZeroSSChartRing (spoP .p4)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p4_Db : bZeroSSComponentEq (spoP .p4) .Db = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p4_Dc : bZeroSSComponentEq (spoP .p4) .Dc = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]
theorem spoCP_p4_Eab : bZeroSSComponentEq (spoP .p4) .Eab = (ssX 1 : BZeroSSChartRing (spoP .p4)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p4_Eac : bZeroSSComponentEq (spoP .p4) .Eac = (ssX 3 : BZeroSSChartRing (spoP .p4)) := by
  rw [bZeroSSComponentEq, if_pos (by decide)]; rfl
theorem spoCP_p4_Ebc : bZeroSSComponentEq (spoP .p4) .Ebc = 1 := by
  rw [bZeroSSComponentEq, if_neg (by decide)]

/-! ## The component ideals -/

/-- **Component ideals correspond on every comparison chart**, for EVERY labelled sparse ray
(absent components: `1 ↦ 1`). -/
theorem bZeroSP_componentIdeal (p : BZeroSPPiece) (r : BZeroSpRay) (c : BZeroSSComponent)
    (hrc : bZeroSPRayLabel r = some c) :
    Ideal.map (spoE p).symm
        (Ideal.span {algebraMap _ (SPOS p) (bZeroSpComponentEq (spoS p) r)}) =
      Ideal.span {algebraMap _ (SPOP p) (bZeroSSComponentEq (spoP p) c)} := by
  rw [spo_ideal_map_span_singleton]
  have hu := spoPl4_isUnit p
  have hneg : IsUnit (-1 : SPOP p) := isUnit_one.neg
  have hinv := spoHinv_isUnit p
  cases r <;> simp only [bZeroSPRayLabel, reduceCtorEq, Option.some.injEq] at hrc <;> subst hrc <;>
  cases p <;>
  simp only [spoCS_p1_A, spoCS_p1_B, spoCS_p1_C, spoCS_p1_D, spoCS_p1_AB, spoCS_p1_AC, spoCS_p1_AD, spoCS_p1_BC, spoCS_p1_BD, spoCS_p1_CD, spoCP_p1_Da, spoCP_p1_Db, spoCP_p1_Dc, spoCP_p1_Eab, spoCP_p1_Eac, spoCP_p1_Ebc, spoCS_p2_A, spoCS_p2_B, spoCS_p2_C, spoCS_p2_D, spoCS_p2_AB, spoCS_p2_AC, spoCS_p2_AD, spoCS_p2_BC, spoCS_p2_BD, spoCS_p2_CD, spoCP_p2_Da, spoCP_p2_Db, spoCP_p2_Dc, spoCP_p2_Eab, spoCP_p2_Eac, spoCP_p2_Ebc, spoCS_p3_A, spoCS_p3_B, spoCS_p3_C, spoCS_p3_D, spoCS_p3_AB, spoCS_p3_AC, spoCS_p3_AD, spoCS_p3_BC, spoCS_p3_BD, spoCS_p3_CD, spoCP_p3_Da, spoCP_p3_Db, spoCP_p3_Dc, spoCP_p3_Eab, spoCP_p3_Eac, spoCP_p3_Ebc, spoCS_p4_A, spoCS_p4_B, spoCS_p4_C, spoCS_p4_D, spoCS_p4_AB, spoCS_p4_AC, spoCS_p4_AD, spoCS_p4_BC, spoCS_p4_BD, spoCS_p4_CD, spoCP_p4_Da, spoCP_p4_Db, spoCP_p4_Dc, spoCP_p4_Eab, spoCP_p4_Eac, spoCP_p4_Ebc, map_one] <;>
  (try rw [spoSymm_X]) <;>
  simp only [spoGVals, Matrix.cons_val] <;>
  first
    | rfl
    | (refine spo_span_eq _ _ _ hu ?_; ring1)
    | (refine spo_span_eq _ _ _ hneg ?_; ring1)
    | (refine spo_span_eq _ _ _ (hu.mul hneg) ?_; ring1)
    | (refine spo_span_eq _ _ _ hinv ?_; ring1)

/-- **The unused sparse rays `A, AB, AC, AD` are units on every comparison chart**: each either
is absent from the chart or is the inverted slope `a = k`. -/
theorem bZeroSP_unused_units (p : BZeroSPPiece) (r : BZeroSpRay) (hr : bZeroSPRayLabel r = none) :
    IsUnit (algebraMap _ (SPOS p) (bZeroSpComponentEq (spoS p) r)) := by
  have ha : IsUnit (algebraMap _ (SPOS p) (spoA p)) := IsLocalization.Away.algebraMap_isUnit _
  cases r <;> simp only [bZeroSPRayLabel, reduceCtorEq] at hr <;>
  cases p <;>
  simp only [spoCS_p1_A, spoCS_p1_B, spoCS_p1_C, spoCS_p1_D, spoCS_p1_AB, spoCS_p1_AC, spoCS_p1_AD, spoCS_p1_BC, spoCS_p1_BD, spoCS_p1_CD, spoCP_p1_Da, spoCP_p1_Db, spoCP_p1_Dc, spoCP_p1_Eab, spoCP_p1_Eac, spoCP_p1_Ebc, spoCS_p2_A, spoCS_p2_B, spoCS_p2_C, spoCS_p2_D, spoCS_p2_AB, spoCS_p2_AC, spoCS_p2_AD, spoCS_p2_BC, spoCS_p2_BD, spoCS_p2_CD, spoCP_p2_Da, spoCP_p2_Db, spoCP_p2_Dc, spoCP_p2_Eab, spoCP_p2_Eac, spoCP_p2_Ebc, spoCS_p3_A, spoCS_p3_B, spoCS_p3_C, spoCS_p3_D, spoCS_p3_AB, spoCS_p3_AC, spoCS_p3_AD, spoCS_p3_BC, spoCS_p3_BD, spoCS_p3_CD, spoCP_p3_Da, spoCP_p3_Db, spoCP_p3_Dc, spoCP_p3_Eab, spoCP_p3_Eac, spoCP_p3_Ebc, spoCS_p4_A, spoCS_p4_B, spoCS_p4_C, spoCS_p4_D, spoCS_p4_AB, spoCS_p4_AC, spoCS_p4_AD, spoCS_p4_BC, spoCS_p4_BD, spoCS_p4_CD, spoCP_p4_Da, spoCP_p4_Db, spoCP_p4_Dc, spoCP_p4_Eab, spoCP_p4_Eac, spoCP_p4_Ebc, map_one] <;>
  first | exact isUnit_one | exact ha

/-! ## Preservation of the existing global properties on the SAME models -/

/-- The whole preimage `S'` is smooth over `ℂ` (open subscheme of the EXISTING smooth `S`). -/
theorem bZeroSPWholeS_smooth : Smooth (bZeroSPPreimageS.ι ≫ bZeroSpStructureMap) := by
  haveI := bZeroSparseResolved_smooth
  infer_instance

/-- The whole preimage `P'` is smooth over `ℂ` (open subscheme of the EXISTING smooth `P`). -/
theorem bZeroSPWholeP_smooth : Smooth (bZeroSPPreimageP.ι ≫ bZeroSSStructureMap) := by
  haveI := bZeroSecondSlopeResolved_smooth
  infer_instance

/-- The literal `s = 0` fibre of `S'` as an open subscheme of the EXISTING literal fibre of `S`. -/
def bZeroSPWholeSZeroFiberι :
    pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ) ⟶ BZeroSpZeroFiber :=
  (pullbackRightPullbackFstIso bZeroSpParameter (polynomialZeroLocusι ℂ) bZeroSPPreimageS.ι).inv ≫
    pullback.snd _ _

instance : IsOpenImmersion bZeroSPWholeSZeroFiberι := by
  unfold bZeroSPWholeSZeroFiberι; infer_instance

/-- The literal `s = 0` fibre of `P'` as an open subscheme of the EXISTING literal fibre of `P`. -/
def bZeroSPWholePZeroFiberι :
    pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ) ⟶ BZeroSSZeroFiber :=
  (pullbackRightPullbackFstIso bZeroSSParameter (polynomialZeroLocusι ℂ) bZeroSPPreimageP.ι).inv ≫
    pullback.snd _ _

instance : IsOpenImmersion bZeroSPWholePZeroFiberι := by
  unfold bZeroSPWholePZeroFiberι; infer_instance

/-- The fibre embedding of `S'` lies over the embedding `S' ⊆ S`. -/
theorem bZeroSPWholeSZeroFiberι_fst :
    bZeroSPWholeSZeroFiberι ≫ pullback.fst _ _ = pullback.fst _ _ ≫ bZeroSPPreimageS.ι := by
  rw [bZeroSPWholeSZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    pullbackRightPullbackFstIso_inv_fst]

/-- The fibre embedding of `P'` lies over the embedding `P' ⊆ P`. -/
theorem bZeroSPWholePZeroFiberι_fst :
    bZeroSPWholePZeroFiberι ≫ pullback.fst _ _ = pullback.fst _ _ ≫ bZeroSPPreimageP.ι := by
  rw [bZeroSPWholePZeroFiberι, Category.assoc, ← pullback.condition, ← Category.assoc,
    pullbackRightPullbackFstIso_inv_fst]

/-- **The literal `s = 0` fibre of the whole preimage `S'` is reduced.** -/
theorem bZeroSPWholeSZeroFiber_isReduced :
    IsReduced (pullback (bZeroSPPreimageS.ι ≫ bZeroSpParameter) (polynomialZeroLocusι ℂ)) := by
  haveI := bZeroSpZeroFiber_isReduced
  exact isReduced_of_isOpenImmersion bZeroSPWholeSZeroFiberι

/-- **The literal `s = 0` fibre of the whole preimage `P'` is reduced.** -/
theorem bZeroSPWholePZeroFiber_isReduced :
    IsReduced (pullback (bZeroSPPreimageP.ι ≫ bZeroSSParameter) (polynomialZeroLocusι ℂ)) := by
  haveI := bZeroSSZeroFiber_isReduced
  exact isReduced_of_isOpenImmersion bZeroSPWholePZeroFiberι

end
end E11Paper1.Chart4

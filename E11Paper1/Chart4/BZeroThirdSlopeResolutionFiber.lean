module

public import E11Paper1.Chart4.BZeroThirdSlopeResolutionSNC

@[expose] public section

/-!
# BZERO-THIRDSLOPE-QUADRATIC-RESOLUTION, part 4: total smoothness, the literal `s = 0` fibre,
overlap comparison of component ideals, nonempty strata

* R3: the glued resolved scheme is smooth over `Spec ℂ` (both whole charts smooth);
* R4: the literal fibre of the new parameter `s` over `0` as the ACTUAL pullback, its two chart
  quotients `R_w/(w r)` and `R_s/(-v x3)`, identified with the products of the present component
  equations (sign irrelevant), open embeddings, all-point cover, reducedness (ring and scheme);
* comparison of the component ideals on the reciprocal overlap (`(w) = (x3)`, `r`, `v` units,
  fibre ideals equal);
* nonempty actual strata `E`, `D_r`, `D_v`, `E ∩ D_r`, `E ∩ D_v`, with separation of `E` and the
  strict components by explicit primes.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## R3: smoothness of the total resolved scheme over `Spec ℂ` -/

/-- The structure morphism of the resolved scheme to `Spec ℂ` (through the new parameter). -/
def bZeroResStructureMap : BZeroThirdSlopeResolved ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroResParameter ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem bZeroResι_smooth (side : BZeroResSide) :
    Smooth (bZeroResι side ≫ bZeroResStructureMap) := by
  rw [bZeroResStructureMap, ← Category.assoc]
  cases side
  · rw [bZeroResι_parameter.1]
    haveI := bZeroResChart_w_smooth
    exact smooth_of_principalParameter _
  · rw [bZeroResι_parameter.2]
    haveI := bZeroResChart_s_smooth
    exact smooth_of_principalParameter _

set_option backward.isDefEq.respectTransparency false in
/-- **R3: the glued resolved third-slope chart is smooth over `Spec ℂ`.** -/
theorem bZeroThirdSlopeResolved_smooth : Smooth bZeroResStructureMap :=
  span_of_pieces _ _ @Smooth _ (bZeroResι_smooth .w) (bZeroResι_smooth .s)

/-! ## R4: the literal `s = 0` fibre -/

/-- **The literal fibre of the new parameter `s` over `s = 0`**, as the actual pullback. -/
abbrev BZeroResZeroFiber : Scheme := pullback bZeroResParameter (polynomialZeroLocusι ℂ)

/-- The fibre equation on each chart: `s = w r`, resp. `s = -v x3`. -/
def bZeroResFiberEq : (side : BZeroResSide) → BZeroResChartRing side
  | .w => resX 2 * resX 3
  | .s => -(resX 3 * resX 2)

theorem bZeroResι_parameter' (side : BZeroResSide) :
    bZeroResι side ≫ bZeroResParameter =
      Spec.map (CommRingCat.ofHom (principalParameterHom (R := ℂ) (bZeroResFiberEq side))) := by
  cases side
  · exact bZeroResι_parameter.1
  · exact bZeroResι_parameter.2

/-- The chart open embeddings `Spec (R_side ⧸ (s)) ⟶ fibre`. -/
def bZeroResZeroFiberι (side : BZeroResSide) :
    Spec (CommRingCat.of (BZeroResChartRing side ⧸ Ideal.span {bZeroResFiberEq side})) ⟶
      BZeroResZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroResι side) (bZeroResι_parameter' side)

instance bZeroResZeroFiberι_isOpenImmersion (side : BZeroResSide) :
    IsOpenImmersion (bZeroResZeroFiberι side) := by
  unfold bZeroResZeroFiberι; infer_instance

/-- **All-point cover** of the literal fibre by the two chart fibres. -/
theorem bZeroResZeroFiber_cover (z : BZeroResZeroFiber) :
    ∃ side y, bZeroResZeroFiberι side y = z := by
  obtain ⟨side, x, hx⟩ := bZeroRes_chart_cover
    (pullback.fst bZeroResParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨side, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

/-- **The chart fibre ideals are the products of the present component equations**
(`w · r`, resp. `x3 · v`; the sign `-1` is a unit). -/
theorem bZeroResFiberEq_span (side : BZeroResSide) :
    Ideal.span {bZeroResFiberEq side} =
      Ideal.span {∏ c ∈ bZeroResLabels side, bZeroResComponentEq side c} ∧
    Ideal.span {bZeroResFiberEq side} = Ideal.span {(resX 2 * resX 3 : BZeroResChartRing side)} := by
  have hprod : ∏ c ∈ bZeroResLabels side, bZeroResComponentEq side c = resX 2 * resX 3 := by
    cases side <;> rw [bZeroResLabels, Finset.prod_insert (by decide), Finset.prod_singleton] <;> rfl
  rw [hprod]
  have : Ideal.span {bZeroResFiberEq side} = Ideal.span {(resX 2 * resX 3 : BZeroResChartRing side)} := by
    cases side
    · rfl
    · rw [bZeroResFiberEq, Ideal.span_singleton_neg, mul_comm]
  exact ⟨this, this⟩

theorem bZeroRes_component_isRadical (side : BZeroResSide) (a : Fin 5) (ha : a = 2 ∨ a = 3) :
    (Ideal.span {(resX a : BZeroResChartRing side)}).IsRadical := by
  have h := bZeroRes_stratum_smooth side [resX a] (by rcases ha with rfl | rfl <;> simp)
  rw [show Ideal.ofList [(resX a : BZeroResChartRing side)] = Ideal.span {resX a} by simp] at h
  letI : Algebra.Smooth ℂ (BZeroResChartRing side ⧸
      Ideal.span {(resX a : BZeroResChartRing side)}) := h
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr
    (isReduced_of_smooth (BZeroResChartRing side ⧸ Ideal.span {resX a}))

/-- **Reducedness of each chart of the literal fibre.** -/
theorem bZeroResFiberChart_isReduced (side : BZeroResSide) :
    IsReduced (BZeroResChartRing side ⧸ Ideal.span {bZeroResFiberEq side}) := by
  rw [(bZeroResFiberEq_span side).2, ← bZeroRes_inf_eq]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    ((bZeroRes_component_isRadical side 2 (Or.inl rfl)).inf
      (bZeroRes_component_isRadical side 3 (Or.inr rfl)))

/-- **The literal `s = 0` fibre of the resolved chart is a reduced scheme.** -/
theorem bZeroResZeroFiber_isReduced : AlgebraicGeometry.IsReduced BZeroResZeroFiber := by
  let 𝒰 := (spanOpenCover bZeroResInclW bZeroResInclS).pullback₂
    (pullback.fst bZeroResParameter (polynomialZeroLocusι ℂ))
  haveI : ∀ side, _root_.IsReduced (BZeroResChartRing side ⧸ Ideal.span {bZeroResFiberEq side}) :=
    bZeroResFiberChart_isReduced
  haveI : ∀ i, AlgebraicGeometry.IsReduced (𝒰.X i) := by
    intro i
    cases i
    · let e := principalChartZeroFiberIso _ _ (bZeroResι .w) (bZeroResι_parameter' .w)
      exact @isReduced_of_isOpenImmersion _ _ e.hom
        (@IsOpenImmersion.of_isIso _ _ e.hom e.isIso_hom) inferInstance
    · let e := principalChartZeroFiberIso _ _ (bZeroResι .s) (bZeroResι_parameter' .s)
      exact @isReduced_of_isOpenImmersion _ _ e.hom
        (@IsOpenImmersion.of_isIso _ _ e.hom e.isIso_hom) inferInstance
  exact AlgebraicGeometry.IsReduced.of_openCover _ 𝒰

/-! ## Comparison of the component ideals on the reciprocal overlap -/

theorem resLocX_three_isUnit (side : BZeroResSide) : IsUnit (resLocX side 3) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- **Overlap comparison.**  Under the reciprocal overlap isomorphism `R_w[1/r] ≃ R_s[1/v]`:
the exceptional ideal `(w)` corresponds to `(x3)` (same label `E`), the strict components `D_r`,
`D_v` have unit equations on the overlap (so they do not meet it), and the fibre ideals agree. -/
theorem bZeroResOverlap_componentIdeals :
    (Ideal.span {algebraMap _ (BZeroResOverlap .w) (bZeroResComponentEq .w .exceptional)}).map
        bZeroResOverlapEquiv =
      Ideal.span {algebraMap _ (BZeroResOverlap .s) (bZeroResComponentEq .s .exceptional)} ∧
    IsUnit (algebraMap _ (BZeroResOverlap .w) (bZeroResComponentEq .w .rStrict)) ∧
    IsUnit (algebraMap _ (BZeroResOverlap .s) (bZeroResComponentEq .s .vStrict)) ∧
    bZeroResComponentEq .w .vStrict = 1 ∧ bZeroResComponentEq .s .rStrict = 1 ∧
    (Ideal.span {algebraMap _ (BZeroResOverlap .w) (bZeroResFiberEq .w)}).map bZeroResOverlapEquiv =
      Ideal.span {algebraMap _ (BZeroResOverlap .s) (bZeroResFiberEq .s)} := by
  refine ⟨?_, resLocX_three_isUnit .w, resLocX_three_isUnit .s, rfl, rfl, ?_⟩
  · rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {bZeroResOverlapEquiv (algebraMap _ _ (resX 2))} = _
    rw [bZeroResOverlapEquiv_algebraMap, bZeroResWtoS_X]
    change Ideal.span {-(resLocX .s 3 ^ 2 * resLocX .s 2)} = Ideal.span {resLocX .s 2}
    rw [Ideal.span_singleton_neg]
    exact Ideal.span_singleton_mul_left_unit ((resLocX_three_isUnit .s).pow 2) _
  · obtain ⟨hw, hs⟩ := bZeroResFromQuad_root
    rw [Ideal.map_span, Set.image_singleton,
      show bZeroResFiberEq .w = bZeroResFromQuad .w (AdjoinRoot.root _) from hw.symm,
      show bZeroResFiberEq .s = bZeroResFromQuad .s (AdjoinRoot.root _) from hs.symm]
    rw [bZeroResOverlap_reciprocal.2]

/-! ## Nonempty actual strata, separated by explicit primes -/

/-- The prime of a `ℂ`-point of a resolution chart. -/
def bZeroResPointPrime (side : BZeroResSide) (d : Fin 5 → ℂ)
    (hd : aeval d (bZeroResRelation side) = 0) : Ideal (BZeroResChartRing side) :=
  RingHom.ker (resLift side d hd).toRingHom

instance bZeroResPointPrime_isPrime (side : BZeroResSide) (d : Fin 5 → ℂ)
    (hd : aeval d (bZeroResRelation side) = 0) : (bZeroResPointPrime side d hd).IsPrime :=
  RingHom.ker_isPrime _

theorem resX_mem_pointPrime (side : BZeroResSide) (d : Fin 5 → ℂ)
    (hd : aeval d (bZeroResRelation side) = 0) (k : Fin 5) :
    resX k ∈ bZeroResPointPrime side d hd ↔ d k = 0 := by
  rw [bZeroResPointPrime, RingHom.mem_ker]
  exact Iff.of_eq (congrArg (· = 0) (resLift_X side d hd k))

theorem exists_zeta : ∃ ζ : ℂ, ζ ^ 4 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)

/-- **Nonempty, separated actual strata.**  On the `w` chart there are primes on `E ∩ D_r`, on `E`
but not `D_r`, and on `D_r` but not `E`; similarly on the `s` chart for `E` and `D_v`. -/
theorem bZeroRes_strata_nonempty (side : BZeroResSide) :
    (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∈ p ∧ resX 3 ∈ p) ∧
    (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∈ p ∧ resX 3 ∉ p) ∧
    (∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧ resX 2 ∉ p ∧ resX 3 ∈ p) := by
  obtain ⟨ζ, hζ⟩ := exists_zeta
  have hpt : ∀ (d : Fin 5 → ℂ), aeval d (bZeroResRelation side) = 0 →
      ∃ (p : Ideal (BZeroResChartRing side)), p.IsPrime ∧
        (resX 2 ∈ p ↔ d 2 = 0) ∧ (resX 3 ∈ p ↔ d 3 = 0) :=
    fun d hd => ⟨_, inferInstance, resX_mem_pointPrime side d hd 2, resX_mem_pointPrime side d hd 3⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, h2, h3⟩ := hpt ![0, ζ, 0, 0, 0] (by
      cases side
      · rw [bZeroResRelation_w]; simp; linear_combination hζ
      · rw [bZeroResRelation_s]; simp; linear_combination hζ)
    exact ⟨p, hp, h2.mpr rfl, h3.mpr rfl⟩
  · obtain ⟨p, hp, h2, h3⟩ := hpt ![0, ζ, 0, 1, 0] (by
      cases side
      · rw [bZeroResRelation_w]; simp; linear_combination hζ
      · rw [bZeroResRelation_s]; simp; linear_combination hζ)
    exact ⟨p, hp, h2.mpr rfl, fun h => one_ne_zero (h3.mp h)⟩
  · cases side
    · obtain ⟨p, hp, h2, h3⟩ := hpt ![0, 0, 1, 0, ζ] (by
        rw [bZeroResRelation_w]; simp; linear_combination hζ)
      exact ⟨p, hp, fun h => one_ne_zero (h2.mp h), h3.mpr rfl⟩
    · obtain ⟨p, hp, h2, h3⟩ := hpt ![0, 0, Complex.I, 0, 0] (by
        rw [bZeroResRelation_s]; simp)
      exact ⟨p, hp, fun h => Complex.I_ne_zero (h2.mp h), h3.mpr rfl⟩

end
end E11Paper1.Chart4

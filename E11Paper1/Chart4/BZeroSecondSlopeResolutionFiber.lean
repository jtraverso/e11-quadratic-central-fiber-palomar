module

public import E11Paper1.Chart4.BZeroSecondSlopeResolutionGluing

@[expose] public section

/-!
# BZERO-SECONDSLOPE-QUADRATIC-RESOLUTION, part 4: smoothness, literal `s = 0` fibre, strict SNC

* the glued resolved scheme is smooth over `Spec ℂ`;
* labelled components of the literal `s = 0` fibre: the strict transforms `D_a, D_b, D_c` of
  `{a = s = 0}`, `{b = s = 0}`, `{c = s = 0}` and the exceptional divisors `E_ab, E_ac, E_bc`
  over the singular lines `a = b = 0`, `a = c = 0`, `b = c = 0` (identified by the orders
  `(ord a, ord b, ord c, ord s)` = `(2,0,0,1)`, `(0,2,0,1)`, `(0,0,2,1)`, `(1,1,0,1)`, `(1,0,1,1)`,
  `(0,1,1,1)`); on each chart exactly three of them appear, as the three toric coordinates;
* smooth actual stratum quotients, exact dimension drops, and the intrinsic
  `IsStrictNormalCrossingsAt` at EVERY prime of every chart;
* the literal `s = 0` fibre as the ACTUAL pullback of the new parameter, its four affine chart
  quotients `U_c ⧸ (s)` (open embeddings covering every point), identification of each chart
  fibre ideal with the product of the three present component equations (multiplicity one),
  reducedness of every chart fibre and of the whole fibre scheme;
* transport of the component ideals along each reciprocal overlap.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Smoothness of the total resolved scheme over `Spec ℂ` -/

/-- The structure morphism of the resolved scheme to `Spec ℂ` (through the new parameter). -/
def bZeroSSStructureMap : BZeroSecondSlopeResolved ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroSSParameter ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem bZeroSSι_smooth (c : BZeroSSChart) : Smooth (bZeroSSι c ≫ bZeroSSStructureMap) := by
  rw [bZeroSSStructureMap, ← Category.assoc, bZeroSSι_parameter]
  haveI := bZeroSSChart_smooth c
  exact smooth_of_principalParameter _

set_option backward.isDefEq.respectTransparency false in
/-- **The glued resolved second-slope chart is smooth over `Spec ℂ`.** -/
theorem bZeroSecondSlopeResolved_smooth : Smooth bZeroSSStructureMap := by
  refine span_of_pieces _ _ @Smooth _ ?_ ?_
  · refine span_of_pieces _ _ @Smooth _ ?_ ?_
    · refine span_of_pieces _ _ @Smooth _ ?_ ?_
      · simpa only [bZeroSSι, Category.assoc] using bZeroSSι_smooth .u3
      · simpa only [bZeroSSι, Category.assoc] using bZeroSSι_smooth .u2
    · simpa only [bZeroSSι, Category.assoc] using bZeroSSι_smooth .u1
  · simpa only [bZeroSSι, Category.assoc] using bZeroSSι_smooth .u4

/-! ## Labelled components -/

/-- The six components of the literal `s = 0` fibre of the resolved chart. -/
inductive BZeroSSComponent
  | Da
  | Db
  | Dc
  | Eab
  | Eac
  | Ebc
  deriving DecidableEq

/-- The three components present on each chart. -/
def bZeroSSLabels : BZeroSSChart → Finset BZeroSSComponent
  | .u1 => {.Eac, .Ebc, .Dc}
  | .u2 => {.Eab, .Db, .Ebc}
  | .u3 => {.Eab, .Eac, .Ebc}
  | .u4 => {.Eab, .Da, .Eac}

/-- The toric coordinate cutting out a component on a chart (`0` if absent; unused). -/
def bZeroSSComponentIdx : BZeroSSChart → BZeroSSComponent → Fin 5
  | .u1, .Eac => 1
  | .u1, .Ebc => 2
  | .u1, .Dc => 3
  | .u2, .Eab => 1
  | .u2, .Db => 2
  | .u2, .Ebc => 3
  | .u3, .Eab => 1
  | .u3, .Eac => 2
  | .u3, .Ebc => 3
  | .u4, .Eab => 1
  | .u4, .Da => 2
  | .u4, .Eac => 3
  | _, _ => 0

/-- The local component equations (`1` for a component absent from the chart). -/
def bZeroSSComponentEq (c : BZeroSSChart) (r : BZeroSSComponent) : BZeroSSChartRing c :=
  if r ∈ bZeroSSLabels c then ssX (bZeroSSComponentIdx c r) else 1

theorem bZeroSSComponentEq_mem (c : BZeroSSChart) (r : BZeroSSComponent)
    (hr : r ∈ bZeroSSLabels c) : bZeroSSComponentEq c r = ssX (bZeroSSComponentIdx c r) := by
  rw [bZeroSSComponentEq, if_pos hr]

theorem bZeroSSComponentEq_notMem (c : BZeroSSChart) (r : BZeroSSComponent)
    (hr : r ∉ bZeroSSLabels c) : bZeroSSComponentEq c r = 1 := by
  rw [bZeroSSComponentEq, if_neg hr]

theorem bZeroSSComponentIdx_injOn (c : BZeroSSChart) :
    Set.InjOn (bZeroSSComponentIdx c) (bZeroSSLabels c : Set BZeroSSComponent) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe] at hx hy
  cases c <;> simp only [bZeroSSLabels, Finset.mem_insert, Finset.mem_singleton] at hx hy <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (simp [bZeroSSComponentIdx] at hxy)

theorem bZeroSSComponentIdx_toric (c : BZeroSSChart) :
    ∀ r ∈ bZeroSSLabels c, bZeroSSComponentIdx c r ≠ 0 ∧ bZeroSSComponentIdx c r ≠ 4 := by
  intro r hr
  cases c <;> simp only [bZeroSSLabels, Finset.mem_insert, Finset.mem_singleton] at hr <;>
    rcases hr with rfl | rfl | rfl <;> decide

theorem bZeroSSComponentEq_eq (c : BZeroSSChart) :
    ∀ r ∈ bZeroSSLabels c, bZeroSSComponentEq c r = hypX (bZeroSSComponentIdx c r) :=
  fun r hr => bZeroSSComponentEq_mem c r hr

/-! ## Smooth strata, dimension drops, strict SNC at every prime -/

/-- **Every actual stratum quotient** `U_c ⧸ (component equations of S)`, `S ⊆ labels c`, is
smooth over `ℂ`. -/
theorem bZeroSS_stratum_smooth (c : BZeroSSChart) (S : Finset BZeroSSComponent)
    (hS : S ⊆ bZeroSSLabels c) :
    Algebra.Smooth ℂ (BZeroSSChartRing c ⧸ (S.sup fun r => Ideal.span {bZeroSSComponentEq c r})) :=
  hyp_labels_stratum_smooth _ (bZeroSS_logNondeg c) _ _ _ (bZeroSSComponentIdx_toric c)
    (bZeroSSComponentEq_eq c) S hS

/-- **Exact dimension drops** of the strata at every prime. -/
theorem bZeroSS_stratum_dimDrop (c : BZeroSSChart) (S : Finset BZeroSSComponent)
    (hS : S ⊆ bZeroSSLabels c) (q : Ideal (BZeroSSChartRing c)) [q.IsPrime]
    (hq : (S.sup fun r => Ideal.span {bZeroSSComponentEq c r}) ≤ q) :
    @ringKrullDim _ (Ideal.Quotient.commSemiring
        ((S.sup fun r => Ideal.span {bZeroSSComponentEq c r}).map
          (algebraMap _ (Localization.AtPrime q)))) + S.card =
      ringKrullDim (Localization.AtPrime q) :=
  hyp_labels_dimDrop _ (bZeroSSRelation_constantCoeff c) _ _ _ (bZeroSSComponentIdx_injOn c)
    (bZeroSSComponentEq_eq c) S hS q hq

/-- **Intrinsic strict normal crossings at EVERY prime of every chart** for the actual
labelled component equations. -/
theorem bZeroSS_isStrictNormalCrossingsAt (c : BZeroSSChart)
    (p : Ideal (BZeroSSChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSSLabels c) (bZeroSSComponentEq c) p :=
  hyp_isStrictNormalCrossingsAt _ (bZeroSSRelation_constantCoeff c) (bZeroSS_logNondeg c) _ _ _
    (bZeroSSComponentIdx_injOn c) (bZeroSSComponentIdx_toric c) (bZeroSSComponentEq_eq c) p

/-! ## The literal `s = 0` fibre -/

/-- **The literal fibre of the new parameter `s` over `s = 0`**, as the actual pullback. -/
abbrev BZeroSSZeroFiber : Scheme := pullback bZeroSSParameter (polynomialZeroLocusι ℂ)

/-- The fibre equation on each chart: the toric value of `s`. -/
def bZeroSSFiberEq (c : BZeroSSChart) : BZeroSSChartRing c :=
  Ideal.Quotient.mk _ (bZeroSSToric c 3)

/-- The affine chart open embeddings `Spec (U_c ⧸ (s)) ⟶ fibre`. -/
def bZeroSSZeroFiberι (c : BZeroSSChart) :
    Spec (CommRingCat.of (BZeroSSChartRing c ⧸ Ideal.span {bZeroSSFiberEq c})) ⟶
      BZeroSSZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroSSι c) (bZeroSSι_parameter c)

instance bZeroSSZeroFiberι_isOpenImmersion (c : BZeroSSChart) :
    IsOpenImmersion (bZeroSSZeroFiberι c) := by
  exact @principalChartZeroFiberι_isOpenImmersion ℂ (BZeroSSChartRing c) _ _ _
    (bZeroSSFiberEq c) _ bZeroSSParameter (bZeroSSι c)
    (bZeroSSι_isOpenImmersion c) (bZeroSSι_parameter c)

/-- **All-point cover** of the literal fibre by the four affine chart fibres. -/
theorem bZeroSSZeroFiber_cover (z : BZeroSSZeroFiber) : ∃ c y, bZeroSSZeroFiberι c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroSS_chart_cover
    (pullback.fst bZeroSSParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

theorem bZeroSS_labels_prod (c : BZeroSSChart) :
    ∏ r ∈ bZeroSSLabels c, bZeroSSComponentEq c r = ssX 1 * ssX 2 * ssX 3 := by
  cases c <;>
  · rw [bZeroSSLabels, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    simp only [bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx]
    simp
    ring

/-- **The chart fibre ideals are the products of the three present component equations**
(the sign is a unit), i.e. the fibre is `y1 · y2 · y3 = 0` on every chart. -/
theorem bZeroSSFiberEq_span (c : BZeroSSChart) :
    Ideal.span {bZeroSSFiberEq c} =
      Ideal.span {∏ r ∈ bZeroSSLabels c, bZeroSSComponentEq c r} ∧
    Ideal.span {bZeroSSFiberEq c} = Ideal.span {(ssX 1 * ssX 2 * ssX 3 : BZeroSSChartRing c)} := by
  rw [bZeroSS_labels_prod]
  have : Ideal.span {bZeroSSFiberEq c} = Ideal.span {(ssX 1 * ssX 2 * ssX 3 : BZeroSSChartRing c)} := by
    cases c
    · simp [bZeroSSFiberEq, bZeroSSToric]
    · simp only [bZeroSSFiberEq, bZeroSSToric]
      simp only [Matrix.cons_val, map_neg, map_mul, Ideal.span_singleton_neg]
    · simp [bZeroSSFiberEq, bZeroSSToric]
    · simp only [bZeroSSFiberEq, bZeroSSToric]
      simp only [Matrix.cons_val, map_neg, map_mul, Ideal.span_singleton_neg]
  exact ⟨this, this⟩

/-- **Reducedness (multiplicity one) of each affine chart of the literal fibre.** -/
theorem bZeroSSFiberChart_isReduced (c : BZeroSSChart) :
    IsReduced (BZeroSSChartRing c ⧸ Ideal.span {bZeroSSFiberEq c}) := by
  rw [(bZeroSSFiberEq_span c).2]
  exact hyp_fiber_isReduced _ (bZeroSSRelation_constantCoeff c) (bZeroSS_logNondeg c) 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- **The literal `s = 0` fibre of the resolved chart is a reduced scheme.** -/
theorem bZeroSSZeroFiber_isReduced : AlgebraicGeometry.IsReduced BZeroSSZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroSSChartRing c ⧸ Ideal.span {bZeroSSFiberEq c}) :=
    bZeroSSFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ bZeroSSZeroFiberι bZeroSSZeroFiber_cover

/-! ## Transport of component ideals along the reciprocal overlaps -/

/-- On each overlap `U_arm[1/·] ≃ U3[1/·]`, the component equations correspond: every
component present on both charts has associate local equations (equal ideals after transport),
and every component present on only one of them has a unit equation on the overlap. -/
theorem bZeroSSArm_componentIdeals (e : BZeroSSArm) (r : BZeroSSComponent) :
    (Ideal.span {algebraMap _ (SSArmAway e) (bZeroSSComponentEq e.chart r)}).map
        (bZeroSSArmOverlapEquiv e) =
      Ideal.span {algebraMap _ (SSArmAway3 e) (bZeroSSComponentEq .u3 r)} := by
  rw [Ideal.map_span, Set.image_singleton, bZeroSSArmOverlapEquiv_algebraMap]
  cases e <;> cases r <;>
    simp only [bZeroSSComponentEq, bZeroSSLabels, bZeroSSComponentIdx, BZeroSSArm.chart,
      Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, or_true, if_true,
      if_false, map_one] <;>
    (try rw [bZeroSSArmToU3_X]) <;>
    (try simp only [bZeroSSArmToU3Vals, Matrix.cons_val, Fin.isValue])
  case u1.Dc | u2.Db | u4.Da =>
    rw [Ideal.span_singleton_one, Ideal.span_singleton_eq_top]; exact isUnit_invSelf _
  case u1.Eab | u2.Eac | u4.Ebc =>
    rw [Ideal.span_singleton_one, eq_comm, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit _
  case u1.Eac => exact Ideal.span_singleton_mul_left_unit (IsLocalization.Away.algebraMap_isUnit (ssX 1 : BZeroSSChartRing .u3)) _
  case u1.Ebc => exact Ideal.span_singleton_mul_right_unit (IsLocalization.Away.algebraMap_isUnit (ssX 1 : BZeroSSChartRing .u3)) _
  case u2.Eab => exact Ideal.span_singleton_mul_right_unit (IsLocalization.Away.algebraMap_isUnit (ssX 2 : BZeroSSChartRing .u3)) _
  case u2.Ebc =>
    rw [Ideal.span_singleton_neg]; exact Ideal.span_singleton_mul_left_unit (IsLocalization.Away.algebraMap_isUnit (ssX 2 : BZeroSSChartRing .u3)) _
  case u4.Eab => exact Ideal.span_singleton_mul_left_unit (IsLocalization.Away.algebraMap_isUnit (ssX 3 : BZeroSSChartRing .u3)) _
  case u4.Eac =>
    rw [Ideal.span_singleton_neg]; exact Ideal.span_singleton_mul_right_unit (IsLocalization.Away.algebraMap_isUnit (ssX 3 : BZeroSSChartRing .u3)) _

end
end E11Paper1.Chart4

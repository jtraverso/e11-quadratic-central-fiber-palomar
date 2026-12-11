module

public import E11Paper1.Chart4.BZeroSparseResolutionGluing

@[expose] public section

/-!
# BZERO-SPARSE-QUADRATIC-RESOLUTION, part 4 (S4): smoothness, literal `s = 0` fibre, strict SNC

* The glued resolved scheme is smooth over `Spec ℂ` (every chart is smooth, by the polynomial
  non-degeneracy certificate on the ACTUAL sparse hypersurface).
* Labelled components of the literal `s = 0` fibre: the ten rays `BZeroSpRay`.  The corners
  `A, B, C, D` are the strict transforms of `{a = s = 0}`, …, `{d = s = 0}` (orders of
  `(a, b, c, d, s)` equal to `(2,0,0,0,1)`, …), the six midpoints `AB, …, CD` are the exceptional
  divisors over the singular planes `a = b = 0`, … (orders `(1,1,0,0,1)`, …).  On each chart exactly
  four of them appear, as the four toric coordinates; `s` has order one along EVERY component.
* Smooth actual stratum quotients, exact dimension drops, intrinsic `IsStrictNormalCrossingsAt` at
  EVERY prime of every chart (with the transversal derivative `∂F/∂x0`, NOT `F(0) = 1`).
* The literal `s = 0` fibre as the ACTUAL pullback of the new parameter, its eight affine chart
  quotients `U_c ⧸ (s)` (open embeddings covering every point), the chart fibre ideals equal to the
  product of the four present component equations (multiplicity one), reducedness.
* Transport of the component ideals along EVERY overlap: a component present on both charts has
  associate equations, a component present on only one chart is a unit on the overlap.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Smoothness of the total resolved scheme over `Spec ℂ` -/

/-- The structure morphism of the resolved scheme to `Spec ℂ` (through the new parameter). -/
def bZeroSpStructureMap : BZeroSparseResolved ⟶ Spec (CommRingCat.of ℂ) :=
  bZeroSpParameter ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

theorem bZeroSpι_smooth (c : BZeroSpChart) : Smooth (bZeroSpι c ≫ bZeroSpStructureMap) := by
  rw [bZeroSpStructureMap, ← Category.assoc, bZeroSpι_parameter]
  haveI := bZeroSpChart_smooth c
  exact smooth_of_principalParameter _

/-- **The glued resolved sparse chart is smooth over `Spec ℂ`.** -/
theorem bZeroSparseResolved_smooth : Smooth bZeroSpStructureMap :=
  smooth_of_smooth_chart_restrictions bZeroSpGlueInput.glueData _ bZeroSpι_smooth

/-! ## Labelled components -/

/-- The orders `(ord a, ord b, ord c, ord d, ord s)` along the component of a ray. -/
def bZeroSpRayOrders (r : BZeroSpRay) : Fin 5 → ℤ :=
  ![spPair spCharA (spRayVec r), spPair spCharB (spRayVec r), spPair spCharC (spRayVec r),
    spPair spCharD (spRayVec r), spPair spCharS (spRayVec r)]

/-- Corners are strict transforms (one of `a, b, c, d` of order two), midpoints are exceptional
(two of them of order one); `s` has order one everywhere. -/
theorem bZeroSpRayOrders_explicit :
    bZeroSpRayOrders .A = ![2, 0, 0, 0, 1] ∧ bZeroSpRayOrders .B = ![0, 2, 0, 0, 1] ∧
    bZeroSpRayOrders .C = ![0, 0, 2, 0, 1] ∧ bZeroSpRayOrders .D = ![0, 0, 0, 2, 1] ∧
    bZeroSpRayOrders .AB = ![1, 1, 0, 0, 1] ∧ bZeroSpRayOrders .AC = ![1, 0, 1, 0, 1] ∧
    bZeroSpRayOrders .AD = ![1, 0, 0, 1, 1] ∧ bZeroSpRayOrders .BC = ![0, 1, 1, 0, 1] ∧
    bZeroSpRayOrders .BD = ![0, 1, 0, 1, 1] ∧ bZeroSpRayOrders .CD = ![0, 0, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (funext k; fin_cases k <;> rfl)

/-- The four components present on each chart. -/
def bZeroSpLabels (c : BZeroSpChart) : Finset BZeroSpRay := Finset.univ.image (spChartRay c)

/-- The position of a ray among the rays of a chart (`0` if absent; unused). -/
def spIdxOf : BZeroSpChart → BZeroSpRay → Fin 4
  | .cA, .A => 0
  | .cA, .AB => 1
  | .cA, .AC => 2
  | .cA, .AD => 3
  | .cB, .B => 0
  | .cB, .AB => 1
  | .cB, .BC => 2
  | .cB, .BD => 3
  | .cC, .C => 0
  | .cC, .AC => 1
  | .cC, .BC => 2
  | .cC, .CD => 3
  | .cD, .D => 0
  | .cD, .AD => 1
  | .cD, .BD => 2
  | .cD, .CD => 3
  | .m1, .AB => 0
  | .m1, .CD => 1
  | .m1, .AC => 2
  | .m1, .AD => 3
  | .m2, .AB => 0
  | .m2, .CD => 1
  | .m2, .AD => 2
  | .m2, .BD => 3
  | .m3, .AB => 0
  | .m3, .CD => 1
  | .m3, .BD => 2
  | .m3, .BC => 3
  | .m4, .AB => 0
  | .m4, .CD => 1
  | .m4, .BC => 2
  | .m4, .AC => 3
  | _, _ => 0

theorem spIdxOf_ray (c : BZeroSpChart) (l : Fin 4) : spIdxOf c (spChartRay c l) = l := by
  cases c <;> fin_cases l <;> rfl

theorem spChartRay_injective (c : BZeroSpChart) : Function.Injective (spChartRay c) := by
  intro l l' h
  rw [← spIdxOf_ray c l, h, spIdxOf_ray]

theorem mem_bZeroSpLabels (c : BZeroSpChart) (r : BZeroSpRay) :
    r ∈ bZeroSpLabels c ↔ ∃ l, spChartRay c l = r := by
  simp [bZeroSpLabels]

theorem spChartRay_idxOf (c : BZeroSpChart) (r : BZeroSpRay) (hr : r ∈ bZeroSpLabels c) :
    spChartRay c (spIdxOf c r) = r := by
  obtain ⟨l, rfl⟩ := (mem_bZeroSpLabels c r).mp hr
  rw [spIdxOf_ray]

/-- The toric coordinate cutting out a component on a chart. -/
def bZeroSpComponentIdx (c : BZeroSpChart) (r : BZeroSpRay) : Fin 5 := (spIdxOf c r).succ

/-- The local component equations (`1` for a component absent from the chart). -/
def bZeroSpComponentEq (c : BZeroSpChart) (r : BZeroSpRay) : BZeroSpChartRing c :=
  if r ∈ bZeroSpLabels c then spX (bZeroSpComponentIdx c r) else 1

theorem bZeroSpComponentEq_eq (c : BZeroSpChart) :
    ∀ r ∈ bZeroSpLabels c, bZeroSpComponentEq c r = hypX (bZeroSpComponentIdx c r) :=
  fun r hr => by rw [bZeroSpComponentEq, if_pos hr]

theorem bZeroSpComponentEq_notMem (c : BZeroSpChart) (r : BZeroSpRay)
    (hr : r ∉ bZeroSpLabels c) : bZeroSpComponentEq c r = 1 := by
  rw [bZeroSpComponentEq, if_neg hr]

theorem bZeroSpComponentIdx_injOn (c : BZeroSpChart) :
    Set.InjOn (bZeroSpComponentIdx c) (bZeroSpLabels c : Set BZeroSpRay) := by
  intro x hx y hy hxy
  rw [← spChartRay_idxOf c x hx, ← spChartRay_idxOf c y hy]
  exact congrArg (spChartRay c) (Fin.succ_injective _ hxy)

theorem bZeroSpComponentIdx_toric (c : BZeroSpChart) :
    ∀ r ∈ bZeroSpLabels c, bZeroSpComponentIdx c r ≠ 0 :=
  fun _ _ => Fin.succ_ne_zero _

/-! ## Smooth strata, dimension drops, strict SNC at every prime -/

/-- **Every actual stratum quotient** `U_c ⧸ (component equations of S)`, `S ⊆ labels c`, is
smooth over `ℂ`. -/
theorem bZeroSp_stratum_smooth (c : BZeroSpChart) (S : Finset BZeroSpRay)
    (hS : S ⊆ bZeroSpLabels c) :
    Algebra.Smooth ℂ (BZeroSpChartRing c ⧸ (S.sup fun r => Ideal.span {bZeroSpComponentEq c r})) :=
  sp_labels_stratum_smooth _ (bZeroSp_logNondeg c) _ _ _ (bZeroSpComponentIdx_toric c)
    (bZeroSpComponentEq_eq c) S hS

/-- **Exact dimension drops** of the strata at every prime. -/
theorem bZeroSp_stratum_dimDrop (c : BZeroSpChart) (S : Finset BZeroSpRay)
    (hS : S ⊆ bZeroSpLabels c) (q : Ideal (BZeroSpChartRing c)) [q.IsPrime]
    (hq : (S.sup fun r => Ideal.span {bZeroSpComponentEq c r}) ≤ q) :
    @ringKrullDim _ (Ideal.Quotient.commSemiring
        ((S.sup fun r => Ideal.span {bZeroSpComponentEq c r}).map
          (algebraMap _ (Localization.AtPrime q)))) + S.card =
      ringKrullDim (Localization.AtPrime q) :=
  sp_labels_dimDrop _ (bZeroSpRelation_pderiv_constantCoeff c) _ _ _
    (bZeroSpComponentIdx_injOn c) (bZeroSpComponentIdx_toric c) (bZeroSpComponentEq_eq c) S hS q hq

/-- **Intrinsic strict normal crossings at EVERY prime of every chart** for the actual labelled
component equations (including every prime over the deepest locus). -/
theorem bZeroSp_isStrictNormalCrossingsAt (c : BZeroSpChart)
    (p : Ideal (BZeroSpChartRing c)) [p.IsPrime] :
    IsStrictNormalCrossingsAt (bZeroSpLabels c) (bZeroSpComponentEq c) p :=
  sp_isStrictNormalCrossingsAt _ (bZeroSpRelation_pderiv_constantCoeff c) (bZeroSp_logNondeg c) _
    _ _ (bZeroSpComponentIdx_injOn c) (bZeroSpComponentIdx_toric c) (bZeroSpComponentEq_eq c) p

/-! ## The literal `s = 0` fibre -/

/-- **The literal fibre of the new parameter `s` over `s = 0`**, as the actual pullback. -/
abbrev BZeroSpZeroFiber : Scheme := pullback bZeroSpParameter (polynomialZeroLocusι ℂ)

/-- The fibre equation on each chart: the toric value `s = y1 y2 y3 y4`. -/
def bZeroSpFiberEq (c : BZeroSpChart) : BZeroSpChartRing c := spX 1 * spX 2 * spX 3 * spX 4

/-- The affine chart open embeddings `Spec (U_c ⧸ (s)) ⟶ fibre`. -/
def bZeroSpZeroFiberι (c : BZeroSpChart) :
    Spec (CommRingCat.of (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpFiberEq c})) ⟶
      BZeroSpZeroFiber :=
  principalChartZeroFiberι _ _ (bZeroSpι c) (bZeroSpι_parameter c)

instance bZeroSpZeroFiberι_isOpenImmersion (c : BZeroSpChart) :
    IsOpenImmersion (bZeroSpZeroFiberι c) := by
  exact @principalChartZeroFiberι_isOpenImmersion ℂ (BZeroSpChartRing c) _ _ _
    (bZeroSpFiberEq c) _ bZeroSpParameter (bZeroSpι c)
    (bZeroSpι_isOpenImmersion c) (bZeroSpι_parameter c)

/-- **All-point cover** of the literal fibre by the eight affine chart fibres. -/
theorem bZeroSpZeroFiber_cover (z : BZeroSpZeroFiber) : ∃ c y, bZeroSpZeroFiberι c y = z := by
  obtain ⟨c, x, hx⟩ := bZeroSp_chart_cover
    (pullback.fst bZeroSpParameter (polynomialZeroLocusι ℂ) z)
  exact ⟨c, principalChartZeroFiberι_cover _ _ _ _ z x hx⟩

/-- **The chart fibre ideal is the product of the four present component equations**
(multiplicity one along every component). -/
theorem bZeroSp_labels_prod (c : BZeroSpChart) :
    ∏ r ∈ bZeroSpLabels c, bZeroSpComponentEq c r = bZeroSpFiberEq c := by
  rw [bZeroSpLabels, Finset.prod_image (fun x _ y _ h => spChartRay_injective c h),
    Fin.prod_univ_four]
  simp only [bZeroSpComponentEq, bZeroSpLabels, Finset.mem_image, Finset.mem_univ, true_and,
    exists_apply_eq_apply, if_true, bZeroSpComponentIdx, spIdxOf_ray, bZeroSpFiberEq]
  rfl

theorem bZeroSpFiberEq_span (c : BZeroSpChart) :
    Ideal.span {bZeroSpFiberEq c} = Ideal.span {∏ r ∈ bZeroSpLabels c, bZeroSpComponentEq c r} := by
  rw [bZeroSp_labels_prod]

/-- **Reducedness (multiplicity one) of each affine chart of the literal fibre.** -/
theorem bZeroSpFiberChart_isReduced (c : BZeroSpChart) :
    IsReduced (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpFiberEq c}) :=
  sp_fiber_isReduced _ (bZeroSpRelation_pderiv_constantCoeff c) (bZeroSp_logNondeg c)

/-- **The literal `s = 0` fibre of the resolved sparse chart is a reduced scheme.** -/
theorem bZeroSpZeroFiber_isReduced : AlgebraicGeometry.IsReduced BZeroSpZeroFiber := by
  haveI : ∀ c, _root_.IsReduced (BZeroSpChartRing c ⧸ Ideal.span {bZeroSpFiberEq c}) :=
    bZeroSpFiberChart_isReduced
  exact isReduced_of_jointlyCovering _ bZeroSpZeroFiberι bZeroSpZeroFiber_cover

/-- **The fibre ideal is the intersection of the four component ideals** on every chart. -/
theorem bZeroSpFiber_inf (c : BZeroSpChart) :
    Ideal.span {(spX 1 : BZeroSpChartRing c)} ⊓ Ideal.span {spX 2} ⊓ Ideal.span {spX 3} ⊓
      Ideal.span {spX 4} = Ideal.span {bZeroSpFiberEq c} :=
  sp_quad_inf _ (bZeroSpRelation_pderiv_constantCoeff c) 1 2 3 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Transport of component ideals along every overlap -/

theorem spDual_idxOf_pairing (c : BZeroSpChart) (r r' : BZeroSpRay) (hr : r ∈ bZeroSpLabels c)
    (hr' : r' ∈ bZeroSpLabels c) :
    spPair (spDual c (spIdxOf c r)) (spRayVec r') = if r = r' then 1 else 0 := by
  rw [← spChartRay_idxOf c r' hr', spDual_pairing]
  by_cases h : r = r'
  · subst h; simp [(spChartRay_idxOf c r hr)]
  · rw [if_neg, if_neg]
    · rw [spChartRay_idxOf c r' hr']; exact h
    · intro h'; apply h
      rw [← spChartRay_idxOf c r hr, ← spChartRay_idxOf c r' hr', h']

theorem mem_spCommon3_iff (i j : BZeroSpChart) (n : Fin 4 → ℤ) :
    n ∈ spCommon3 i j j ↔ ∃ r, r ∈ bZeroSpLabels i ∧ r ∈ bZeroSpLabels j ∧ spRayVec r = n := by
  simp only [spCommon3, Set.mem_setOf_eq, mem_bZeroSpLabels]
  constructor
  · rintro ⟨r, h1, h2, -, h4⟩; exact ⟨r, h1, h2, h4⟩
  · rintro ⟨r, h1, h2, h4⟩; exact ⟨r, h1, h2, h2, h4⟩

theorem spLoc2_range (i j : BZeroSpChart) :
    (Set.range (bZeroSpGlueInput.loc2 i j)) = (spLam (spCommon3 i j j) : Set BZeroSpTorusRing) := by
  have h := spLoc_range_coe i (spOut i j) (spG_unit i j)
  rw [spRaysOff_out] at h
  exact h

/-- A character that is trivial on all common rays is a unit on the overlap. -/
theorem spChi_isUnit_overlap (i j : BZeroSpChart) (m : Fin 4 → ℤ)
    (hm : ∀ r, r ∈ bZeroSpLabels i → r ∈ bZeroSpLabels j → spPair m (spRayVec r) = 0) :
    ∃ u : (bZeroSpGlueInput.Ov i j)ˣ,
      bZeroSpGlueInput.loc2 i j (u : bZeroSpGlueInput.Ov i j) = (spChi m : BZeroSpTorusRing) := by
  have hmem : ∀ m' : Fin 4 → ℤ, (∀ r, r ∈ bZeroSpLabels i → r ∈ bZeroSpLabels j →
      spPair m' (spRayVec r) = 0) → (spChi m' : BZeroSpTorusRing) ∈
        Set.range (bZeroSpGlueInput.loc2 i j) := by
    intro m' hm'
    rw [spLoc2_range]
    refine spChi_mem_lam _ _ fun n hn => ?_
    obtain ⟨r, h1, h2, rfl⟩ := (mem_spCommon3_iff i j n).mp hn
    rw [hm' r h1 h2]
  obtain ⟨w, hw⟩ := hmem m hm
  obtain ⟨w', hw'⟩ := hmem (-m) (fun r h1 h2 => by
    rw [show -m = (-1 : ℤ) • m by simp, spPair_smul, hm r h1 h2, mul_zero])
  have hww : w * w' = 1 := by
    apply bZeroSpGlueInput.loc2_injective i j
    rw [map_mul, hw, hw', map_one, spChi_neg]
    exact congrArg (fun u : BZeroSpTorusRingˣ => (u : BZeroSpTorusRing))
      (mul_inv_cancel (spChi m))
  exact ⟨⟨w, w', hww, by rw [mul_comm]; exact hww⟩, hw⟩

/-- **Component transport**: for a component `r` present on charts `i` and `j`, the transition
carries the ideal of `r` on `U_j ∩ U_i` to the ideal of `r` on `U_i ∩ U_j`. -/
theorem bZeroSp_component_transport (i j : BZeroSpChart) (r : BZeroSpRay)
    (hri : r ∈ bZeroSpLabels i) (hrj : r ∈ bZeroSpLabels j) :
    (Ideal.span {algebraMap (BZeroSpChartRing j) (Localization.Away (spG j i)) (bZeroSpComponentEq j r)}).map
        (bZeroSpGlueInput.tau i j) =
      Ideal.span {algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j)) (bZeroSpComponentEq i r)} := by
  erw [Ideal.map_span, Set.image_singleton, bZeroSpComponentEq_eq j r hrj,
    bZeroSpComponentEq_eq i r hri]
  obtain ⟨u, hu⟩ := spChi_isUnit_overlap i j (spDual j (spIdxOf j r) - spDual i (spIdxOf i r))
    (fun r' h1 h2 => by
      rw [show spDual j (spIdxOf j r) - spDual i (spIdxOf i r) =
        spDual j (spIdxOf j r) + (-1 : ℤ) • spDual i (spIdxOf i r) by simp [sub_eq_add_neg],
        spPair_add, spPair_smul, spDual_idxOf_pairing j r r' hrj h2,
        spDual_idxOf_pairing i r r' hri h1]
      ring)
  let v : Localization.Away (spG i j) := (u : bZeroSpGlueInput.Ov i j)
  have key : bZeroSpGlueInput.tau i j (algebraMap (BZeroSpChartRing j) (Localization.Away (spG j i))
      (hypX (bZeroSpComponentIdx j r))) =
      algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))
        (hypX (bZeroSpComponentIdx i r)) * v := by
    apply bZeroSpGlueInput.loc2_injective i j
    dsimp only [v]; erw [bZeroSpGlueInput.loc2_tau, map_mul, hu, bZeroSpGlueInput.loc2_algebraMap,
      bZeroSpGlueInput.loc2_algebraMap]
    change spPhi j (spX (spIdxOf j r).succ) = spPhi i (spX (spIdxOf i r).succ) * _
    rw [spPhi_mk, spPhi_mk, aeval_X, aeval_X, spVals_succ, spVals_succ, ← Units.val_mul,
      ← spChi_add, add_sub_cancel]
  erw [key]
  exact Ideal.span_singleton_mul_right_unit u.isUnit _

/-- **Component transport, absent case**: a component present on `i` but not on `j` has a UNIT
equation on the overlap `U_i ∩ U_j`. -/
theorem bZeroSp_component_absent (i j : BZeroSpChart) (r : BZeroSpRay)
    (hri : r ∈ bZeroSpLabels i) (hrj : r ∉ bZeroSpLabels j) :
    IsUnit (algebraMap (BZeroSpChartRing i) (Localization.Away (spG i j))
      (bZeroSpComponentEq i r)) := by
  rw [bZeroSpComponentEq_eq i r hri]
  apply IsLocalization.Away.isUnit_of_dvd (spG i j)
  change _ ∣ spG i j
  have hl : spIdxOf i r ∈ spOut i j := by
    simp only [spOut, Finset.mem_filter, Finset.mem_univ, true_and]
    intro l' h
    apply hrj
    rw [mem_bZeroSpLabels]
    exact ⟨l', h.trans (spChartRay_idxOf i r hri)⟩
  exact Finset.dvd_prod_of_mem _ hl

end
end E11Paper1.Chart4

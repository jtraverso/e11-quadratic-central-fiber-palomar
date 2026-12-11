module

public import E11Paper1.Chart4.BZeroSecondSlopeFullOverlapComparison

@[expose] public section

/-!
# BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON, part 4: component ideals on EVERY overlap

For EVERY ordered pair `(i, j)` of the four existing charts (including the three noncentral pairs
`U1/U2`, `U1/U4`, `U2/U4`) and EVERY one of the six labelled components `r` of the existing fibre
analysis (`bZeroSSComponentEq`, `bZeroSSLabels`), the reciprocal transition of the full glue datum
carries the localized component ideal of `U_j` to that of `U_i`:

* a component present on both charts has associate local equations (the ratio is a unit of
  `U_i[1/g i j]`, found in `K` and pulled back by injectivity);
* a component present on only one chart has a UNIT equation on the overlap;
* the literal fibre equation `s` is carried to `s`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem ssChi_neg (c : BZeroSSChart) (m : Fin 3 → ℤ) : ssChi c (-m) = (ssChi c m)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ssChi_add, neg_add_cancel, ssChi_zero]

theorem ssLabel_slot (c : BZeroSSChart) (r : BZeroSSComponent) (hr : r ∈ bZeroSSLabels c) :
    ∃ l, ssChartRay c l = r := by
  rw [ssLabels_eq] at hr; simpa using hr

theorem ssCompEq_slot (c : BZeroSSChart) (l : Fin 3) :
    bZeroSSComponentEq c (ssChartRay c l) = ssX (ssI l) := by
  rw [bZeroSSComponentEq_mem _ _ (ssChartRay_idx c l).1, (ssChartRay_idx c l).2]

theorem ssDual_pair_label (c : BZeroSSChart) (l : Fin 3) (n : BZeroSSComponent)
    (hn : n ∈ bZeroSSLabels c) :
    ssPair (ssDual c l) (ssRayVec n) = if ssChartRay c l = n then 1 else 0 := by
  obtain ⟨l', rfl⟩ := ssLabel_slot c n hn
  rw [ssDual_pairing]
  by_cases h : l = l'
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (ssChartRay_injective c h'))]

theorem ssX_dvd_G (i j : BZeroSSChart) (l : Fin 3) (hl : l ∈ ssOut i j) :
    (ssX (ssI l) : BZeroSSChartRing i) ∣ ssG i j := by
  rw [ssG_eq]; exact Finset.dvd_prod_of_mem _ hl

theorem ssAlg_unit_of_out (i j : BZeroSSChart) (l : Fin 3) (hl : l ∈ ssOut i j) :
    IsUnit (algebraMap _ (Localization.Away (ssG i j)) (ssX (ssI l) : BZeroSSChartRing i)) :=
  IsLocalization.Away.isUnit_of_dvd _ (ssX_dvd_G i j l hl)

theorem ssMem_range_loc2 (i j : BZeroSSChart) (z : BZeroSSTorusRing)
    (hz : z ∈ ssLam (bZeroSSLabels i ∩ bZeroSSLabels j)) : ∃ x, ssLoc2 i j x = z := by
  have h := ssPair_range i j
  have hz' : z ∈ ((kLoc (ssPhi i).toRingHom (ssG i j) (ssG_unit i j)).range :
      Set BZeroSSTorusRing) := by rw [h]; exact hz
  exact hz'

theorem ssRatio_mem (i j : BZeroSSChart) (T : Finset BZeroSSComponent) (a b : Fin 3 → ℤ)
    (h : ∀ n ∈ T, ssPair a (ssRayVec n) = ssPair b (ssRayVec n)) :
    ((ssChi j a : BZeroSSTorusRing) * ((ssChi i b)⁻¹ : BZeroSSTorusRingˣ)) ∈ ssLam T := by
  rw [← ssChi_neg, ssChi_sign j, ssChi_sign i]
  have : algebraMap ℂ BZeroSSTorusRing (ssSign j a) * (ssChi .u3 a : BZeroSSTorusRing) *
      (algebraMap ℂ BZeroSSTorusRing (ssSign i (-b)) * (ssChi .u3 (-b) : BZeroSSTorusRing)) =
      algebraMap ℂ BZeroSSTorusRing ((ssSign j a : ℂ) * ssSign i (-b)) *
        (ssChi .u3 (a + -b) : BZeroSSTorusRing) := by
    rw [ssChi_add, Units.val_mul, map_mul]; ring
  rw [this]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (ssChi_mem_lam _ _ _ ?_)
  intro n hn
  rw [ssPair_add, show -b = (-1 : ℤ) • b by simp, ssPair_smul, h n hn]
  simp

/-- A component absent from `U_j` but present on `U_i` has a UNIT local equation on
`U_i ∩ U_j`. -/
theorem bZeroSSFull_absent_unit (i j : BZeroSSChart) (r : BZeroSSComponent)
    (hri : r ∈ bZeroSSLabels i) (hrj : r ∉ bZeroSSLabels j) :
    IsUnit (algebraMap _ (Localization.Away (ssG i j)) (bZeroSSComponentEq i r)) := by
  obtain ⟨l, rfl⟩ := ssLabel_slot i r hri
  rw [ssCompEq_slot]
  exact ssAlg_unit_of_out i j l (by simp [ssOut, hrj])

/-- A component present on both charts: the transported local equation is a unit multiple of
the local equation. -/
theorem bZeroSSFull_common_assoc (i j : BZeroSSChart) (r : BZeroSSComponent)
    (hri : r ∈ bZeroSSLabels i) (hrj : r ∈ bZeroSSLabels j) :
    ∃ u : Localization.Away (ssG i j), IsUnit u ∧
      bZeroSSFullRingTransition i j (algebraMap _ _ (bZeroSSComponentEq j r)) =
        u * algebraMap _ _ (bZeroSSComponentEq i r) := by
  obtain ⟨l, rfl⟩ := ssLabel_slot i _ hri
  obtain ⟨l', hl'⟩ := ssLabel_slot j _ hrj
  rw [ssCompEq_slot, ← hl', ssCompEq_slot]
  have hpair : ∀ n ∈ bZeroSSLabels i ∩ bZeroSSLabels j,
      ssPair (ssDual j l') (ssRayVec n) = ssPair (ssDual i l) (ssRayVec n) := by
    intro n hn
    rw [Finset.mem_inter] at hn
    rw [ssDual_pair_label j l' n hn.2, ssDual_pair_label i l n hn.1, hl']
  obtain ⟨x, hx⟩ := ssMem_range_loc2 i j _ (ssRatio_mem i j _ _ _ hpair)
  obtain ⟨x', hx'⟩ := ssMem_range_loc2 i j _ (ssRatio_mem j i _ _ _ fun n hn => (hpair n hn).symm)
  have hxx : x * x' = 1 := by
    apply ssLoc2_injective i j
    rw [map_mul, hx, hx', map_one]
    have h1 := (ssChi i (ssDual i l)).mul_inv
    have h2 := (ssChi j (ssDual j l')).mul_inv
    calc (ssChi j (ssDual j l') : BZeroSSTorusRing) *
          ((ssChi i (ssDual i l))⁻¹ : BZeroSSTorusRingˣ) *
          ((ssChi i (ssDual i l) : BZeroSSTorusRing) *
            ((ssChi j (ssDual j l'))⁻¹ : BZeroSSTorusRingˣ))
        = ((ssChi j (ssDual j l') : BZeroSSTorusRing) *
            ((ssChi j (ssDual j l'))⁻¹ : BZeroSSTorusRingˣ)) *
          ((ssChi i (ssDual i l) : BZeroSSTorusRing) *
            ((ssChi i (ssDual i l))⁻¹ : BZeroSSTorusRingˣ)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  refine ⟨x, ⟨⟨x, x', hxx, by rw [mul_comm]; exact hxx⟩, rfl⟩, ?_⟩
  apply ssLoc2_injective i j
  rw [ssLoc2_transition, map_mul, hx, ssLoc2_algebraMap, ssLoc2_algebraMap, ssPhi_X, ssPhi_X,
    ssVals_I, ssVals_I, mul_assoc, (ssChi i (ssDual i l)).inv_mul, mul_one]

/-- **Transport of ALL labelled component ideals on EVERY ordered overlap** (absent components
become units, i.e. the unit ideal on both sides). -/
theorem bZeroSSFull_componentIdeals (i j : BZeroSSChart) (r : BZeroSSComponent) :
    (Ideal.span {algebraMap _ (Localization.Away (ssG j i)) (bZeroSSComponentEq j r)}).map
        (bZeroSSFullRingTransition i j) =
      Ideal.span {algebraMap _ (Localization.Away (ssG i j)) (bZeroSSComponentEq i r)} := by
  by_cases hri : r ∈ bZeroSSLabels i <;> by_cases hrj : r ∈ bZeroSSLabels j
  · obtain ⟨u, hu, he⟩ := bZeroSSFull_common_assoc i j r hri hrj
    rw [Ideal.map_span, Set.image_singleton, he]
    exact Ideal.span_singleton_mul_left_unit hu _
  · rw [bZeroSSComponentEq_notMem j r hrj, map_one, Ideal.span_singleton_one, Ideal.map_top,
      eq_comm, Ideal.span_singleton_eq_top]
    exact bZeroSSFull_absent_unit i j r hri hrj
  · rw [bZeroSSComponentEq_notMem i r hri, map_one, Ideal.span_singleton_one,
      Ideal.span_singleton_eq_top.mpr (bZeroSSFull_absent_unit j i r hrj hri), Ideal.map_top]
  · rw [bZeroSSComponentEq_notMem i r hri, bZeroSSComponentEq_notMem j r hrj, map_one, map_one,
      Ideal.span_singleton_one, Ideal.span_singleton_one, Ideal.map_top]

/-- **The literal `s = 0` fibre ideals correspond on EVERY ordered overlap.** -/
theorem bZeroSSFull_fiberIdeals (i j : BZeroSSChart) :
    (Ideal.span {algebraMap _ (Localization.Away (ssG j i)) (bZeroSSFiberEq j)}).map
        (bZeroSSFullRingTransition i j) =
      Ideal.span {algebraMap _ (Localization.Away (ssG i j)) (bZeroSSFiberEq i)} := by
  rw [Ideal.map_span, Set.image_singleton, bZeroSSFiberEq, bZeroSSFiberEq,
    bZeroSSFullRingTransition_s]

end
end E11Paper1.Chart4

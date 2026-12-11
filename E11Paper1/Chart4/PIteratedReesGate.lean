module

public import E11Paper1.Chart4.PIteratedReesIdentification

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 6 (PRG4): the strict-transform relations of the
intermediate rings and the hypothesis-free consumer

* `pir_strict1`: on the `a`-chart `A₁ₐ` of the first genuine blow-up the total transform
  `a b c + s² = a (b c + a r²)` (with `s = r a`) has the strict transform `b c + a r² = 0`
  (the exceptional divisor `a` is a non-zero-divisor, `pir_exc1_regular`).
* `pir_strict2`: on the `r`-chart `A₂r` of the second genuine blow-up (`b = v r`) the strict
  transform is the CONIFOLD relation `a r + v c = 0` (the exceptional divisor `r` is a non-zero-divisor,
  `pir_exc2_regular`); this is the centre `(a, v)` of the third step.
* `pIteratedRees_consumer`: one hypothesis-free statement bundling PRG1–PRG3 for this exact
  `S = BZeroSecondSlopeSubstRing`, this exact ordered route and the concrete isomorphism
  `pirPhi : BZeroSecondSlopeResolved ≅ PIRMod`.

Nothing here claims projectivity, properness, crepancy or a universal property of the modification,
nor any statement about normalization.
-/

namespace E11Paper1.Chart4
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Strict-transform relations of the intermediate rings -/

/-- The exceptional divisor `a` of the first blow-up is a non-zero-divisor on the `a`-chart. -/
theorem pir_exc1_regular (y : PIR1a) (h : pirBase1a pirA * y = 0) : y = 0 :=
  reesBase_f_pow_mul_eq_zero pirA pirA_mem1 1 y (by rw [pow_one]; exact h)

/-- The exceptional divisor `r` of the second blow-up is a non-zero-divisor on the `r`-chart. -/
theorem pir_exc2_regular (y : PIR2r) (h : pirBase2r pirR * y = 0) : y = 0 :=
  reesBase_f_pow_mul_eq_zero pirR pirR_mem2 1 y (by rw [pow_one]; exact h)

/-- The exceptional divisor `a` of the third blow-up is a non-zero-divisor on the `a`-chart. -/
theorem pir_exc3a_regular (y : PIR3a) (h : pirBase3a pirA2 * y = 0) : y = 0 :=
  reesBase_f_pow_mul_eq_zero pirA2 pirA_mem3 1 y (by rw [pow_one]; exact h)

/-- The exceptional divisor `v` of the third blow-up is a non-zero-divisor on the `v`-chart. -/
theorem pir_exc3v_regular (y : PIR3v) (h : pirBase3v pirV * y = 0) : y = 0 :=
  reesBase_f_pow_mul_eq_zero pirV pirV_mem3 1 y (by rw [pow_one]; exact h)

/-- **Strict transform after step 1** (on `A₁ₐ`): `b c + a r² = 0`. -/
theorem pir_strict1 : pirB1 * pirBase1a pirC + pirBase1a pirA * pirR ^ 2 = 0 := by
  apply pir_exc1_regular
  have h : pirBase1a pirA * (pirB1 * pirBase1a pirC + pirBase1a pirA * pirR ^ 2) =
      pirBase1a (pirB * pirA * pirC + pirS ^ 2) := by
    rw [map_add, map_mul, map_mul, map_pow, ← pir_r_mul_a, pirB1_def]; ring
  rw [h, pir_rel, map_zero]

/-- **Strict transform after step 2** (on the conifold chart `A₂r`): `a r + v c = 0`. -/
theorem pir_strict2 : pirA2 * pirBase2r pirR + pirV * pirBase2r (pirBase1a pirC) = 0 := by
  apply pir_exc2_regular
  have h : pirBase2r pirR * (pirA2 * pirBase2r pirR + pirV * pirBase2r (pirBase1a pirC)) =
      pirBase2r (pirB1 * pirBase1a pirC + pirBase1a pirA * pirR ^ 2) := by
    rw [map_add, map_mul, map_mul, map_pow, ← pir_v_mul_r, pirA2_def]; ring
  rw [h, pir_strict1, map_zero]

/-! ## The modification agrees with the unchanged charts -/

theorem pirMod2_unchanged_b : spanι₂ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 = pirι2b :=
  spanι₂_desc _ _ _ _ pirMod2_compat

theorem pirMod2_replaced_r :
    spanι₁ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 = pirBlowup3Map ≫ pirι2r :=
  spanι₁_desc _ _ _ _ pirMod2_compat

theorem pirMod_unchanged_s : spanι₂ pirInclS3 pirInclS1 ≫ pirModToBlowup1 = pirι1s :=
  spanι₂_desc _ _ _ _ pirMod_compat

theorem pirMod_replaced_a :
    spanι₁ pirInclS3 pirInclS1 ≫ pirModToBlowup1 = pirMod2ToBlowup2 ≫ pirBlowup2Map ≫ pirι1a :=
  spanι₁_desc _ _ _ _ pirMod_compat

/-- The existing transitions are `Spec` of the existing ring transitions. -/
theorem pir_fullTransition_eq (i j : BZeroSSChart) :
    bZeroSSFullTransition i j =
      Spec.map (CommRingCat.ofHom (bZeroSSFullRingTransition i j).toRingHom) := rfl

/-! ## PRG4: the hypothesis-free consumer -/

/-- **P-ITERATED-REES-GEOMETRIC-IDENTIFICATION consumer** (PRG1–PRG3), hypothesis-free, for the
exact ring `S = BZeroSecondSlopeSubstRing`, the exact ordered route `(a, s)`, `(b, r)`, `(a, v)` and
the concrete isomorphism `pirPhi : BZeroSecondSlopeResolved ≅ PIRMod`. -/
theorem pIteratedRees_consumer :
    -- PRG1 (a): the strict-transform relations along the route
    (pirB * pirA * pirC + pirS ^ 2 = 0 ∧
      pirR * pirBase1a pirA = pirBase1a pirS ∧
      pirB1 * pirBase1a pirC + pirBase1a pirA * pirR ^ 2 = 0 ∧
      pirV * pirBase2r pirR = pirBase2r pirB1 ∧
      pirQ * pirBase2b pirB1 = pirBase2b pirR ∧
      pirA2 * pirBase2r pirR + pirV * pirBase2r (pirBase1a pirC) = 0 ∧
      pirP * pirBase3a pirA2 = pirBase3a pirV ∧
      pirP' * pirBase3v pirV = pirBase3v pirA2 ∧
      pirV4 * pirBase1s pirS = pirBase1s pirA) ∧
    -- PRG1 (b): exceptional divisors are non-zero-divisors
    ((∀ y : PIR1a, pirBase1a pirA * y = 0 → y = 0) ∧
      (∀ y : PIR2r, pirBase2r pirR * y = 0 → y = 0) ∧
      (∀ y : PIR3a, pirBase3a pirA2 * y = 0 → y = 0) ∧
      (∀ y : PIR3v, pirBase3v pirV * y = 0 → y = 0)) ∧
    -- PRG1 (c): all-point two-chart covers of the three genuine `Proj (Rees)` blow-ups and their
    -- genuine intersections
    (∀ x : PIRBlowup1, (∃ y, pirι1a y = x) ∨ (∃ y, pirι1s y = x)) ∧
    (∀ x : PIRBlowup2, (∃ y, pirι2b y = x) ∨ (∃ y, pirι2r y = x)) ∧
    (∀ x : PIRBlowup3, (∃ y, pirι3a y = x) ∨ (∃ y, pirι3v y = x)) ∧
    (Proj.basicOpen (reesGrade pirI1) pirAT ⊓ Proj.basicOpen (reesGrade pirI1) pirST =
        Proj.basicOpen (reesGrade pirI1) (pirAT * pirST) ∧
      Proj.basicOpen (reesGrade pirI2) pirBT ⊓ Proj.basicOpen (reesGrade pirI2) pirRT =
        Proj.basicOpen (reesGrade pirI2) (pirBT * pirRT) ∧
      Proj.basicOpen (reesGrade pirI3) pirA3T ⊓ Proj.basicOpen (reesGrade pirI3) pirVT =
        Proj.basicOpen (reesGrade pirI3) (pirA3T * pirVT)) ∧
    Nonempty (pullback pirι1a pirι1s ≅ Spec (CommRingCat.of PIR1as)) ∧
    Nonempty (pullback pirι2b pirι2r ≅ Spec (CommRingCat.of PIR2br)) ∧
    Nonempty (pullback pirι3a pirι3v ≅ Spec (CommRingCat.of PIR3av)) ∧
    -- PRG1 (d): the charts lie over the bases
    (pirι1a ≫ pirBlowup1Map = Spec.map (CommRingCat.ofHom pirBase1a) ∧
      pirι1s ≫ pirBlowup1Map = Spec.map (CommRingCat.ofHom pirBase1s) ∧
      pirι2b ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirBase2b) ∧
      pirι2r ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirBase2r) ∧
      pirι3a ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirBase3a) ∧
      pirι3v ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirBase3v)) ∧
    -- PRG1 (e): chart replacement — the gluing maps lie over the unchanged charts, the overlaps are
    -- actual pullbacks, and the modification agrees with the unchanged charts
    (pirInclB3 ≫ pirBlowup3Map = Spec.map (CommRingCat.ofHom pirMap2R) ∧
      pirInclS3 ≫ pirMod2ToBlowup2 ≫ pirBlowup2Map = Spec.map (CommRingCat.ofHom pirMap1L)) ∧
    (IsPullback pirInclB3 pirInclB2 (spanι₁ pirInclB3 pirInclB2) (spanι₂ pirInclB3 pirInclB2) ∧
      IsPullback pirInclS3 pirInclS1 (spanι₁ pirInclS3 pirInclS1) (spanι₂ pirInclS3 pirInclS1)) ∧
    (spanι₂ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 = pirι2b ∧
      spanι₁ pirInclB3 pirInclB2 ≫ pirMod2ToBlowup2 = pirBlowup3Map ≫ pirι2r ∧
      spanι₂ pirInclS3 pirInclS1 ≫ pirModToBlowup1 = pirι1s ∧
      spanι₁ pirInclS3 pirInclS1 ≫ pirModToBlowup1 =
        pirMod2ToBlowup2 ≫ pirBlowup2Map ≫ pirι1a) ∧
    pirModToSubst = pirModToBlowup1 ≫ pirBlowup1Map ∧
    -- PRG2: the four final genuine homogeneous chart rings ARE the fixed chart rings, compatibly
    -- with the LITERAL `bZeroSSFromSubst c`, with the listed coordinates; exact final cover
    (pirEquiv1.toRingHom.comp (pirBase2b.comp pirBase1a) = (bZeroSSFromSubst .u1).toRingHom ∧
      pirEquiv2.toRingHom.comp (pirBase3a.comp (pirBase2r.comp pirBase1a)) =
        (bZeroSSFromSubst .u2).toRingHom ∧
      pirEquiv3.toRingHom.comp (pirBase3v.comp (pirBase2r.comp pirBase1a)) =
        (bZeroSSFromSubst .u3).toRingHom ∧
      pirEquiv4.toRingHom.comp pirBase1s = (bZeroSSFromSubst .u4).toRingHom) ∧
    (pirEquiv1 pirQ = ssX 3 ∧ pirEquiv1 (pirBase2b pirR) = ssX 2 * ssX 3 ∧
      pirEquiv2 pirP = ssX 2 ∧ pirEquiv2 (pirBase3a pirV) = ssX 1 * ssX 2 ∧
      pirEquiv2 (pirBase3a (pirBase2r pirR)) = -(ssX 2 * ssX 3) ∧
      pirEquiv3 pirP' = ssX 2 ∧ pirEquiv3 (pirBase3v pirV) = ssX 1 ∧
      pirEquiv3 (pirBase3v (pirBase2r pirR)) = ssX 3 ∧ pirEquiv4 pirV4 = ssX 2) ∧
    (∀ x : PIRMod, (∃ y, pirModι1 y = x) ∨ (∃ y, pirModι2 y = x) ∨ (∃ y, pirModι3 y = x) ∨
      (∃ y, pirModι4 y = x)) ∧
    (∀ c, pirModChart c ≫ pirModToSubst =
      Spec.map (CommRingCat.ofHom (bZeroSSFromSubst c).toRingHom)) ∧
    -- PRG3: the concrete `PhiP`, chartwise in both directions, over `Spec S` in both directions,
    -- all 16 whole intersections with the existing transitions, the triple cocycle, parameters
    (spanι₁ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫ pirPhi3.hom = pirChart3 ∧
      spanι₂ (bZeroSSInclU3 .u2) (bZeroSSInclArm .u2) ≫ pirPhi3.hom = pirChart2) ∧
    (∀ c, bZeroSSι c ≫ pirPhi.hom = pirModChart c) ∧
    (∀ c, pirModChart c ≫ pirPhi.inv = bZeroSSι c) ∧
    pirPhi.hom ≫ pirModToSubst = bZeroSSToSubst ∧
    pirPhi.inv ≫ bZeroSSToSubst = pirModToSubst ∧
    (∀ i j, IsPullback (bZeroSSFullOverlapIncl i j)
      (bZeroSSFullTransition i j ≫ bZeroSSFullOverlapIncl j i) (pirModChart i) (pirModChart j)) ∧
    (∀ i j, bZeroSSFullTransition i j =
      Spec.map (CommRingCat.ofHom (bZeroSSFullRingTransition i j).toRingHom)) ∧
    (∀ i j k, bZeroSSGlueInput.t' i j k ≫ bZeroSSGlueInput.t' j k i ≫
      bZeroSSGlueInput.t' k i j = 𝟙 _) ∧
    (pirPhi.hom ≫ pirModToQuadChart = bZeroSSToQuadChart ∧
      pirPhi.hom ≫ pirModToQuadFamily = bZeroSSToQuadFamily ∧
      pirPhi.hom ≫ pirModToGlobal = bZeroSSToGlobal ∧
      pirPhi.hom ≫ pirModParameter = bZeroSSParameter ∧
      pirPhi.hom ≫ pirModOriginalParameter = bZeroSSOriginalParameter) ∧
    (pirPhi.inv ≫ bZeroSSToQuadChart = pirModToQuadChart ∧
      pirPhi.inv ≫ bZeroSSToQuadFamily = pirModToQuadFamily ∧
      pirPhi.inv ≫ bZeroSSToGlobal = pirModToGlobal ∧
      pirPhi.inv ≫ bZeroSSParameter = pirModParameter ∧
      pirPhi.inv ≫ bZeroSSOriginalParameter = pirModOriginalParameter) ∧
    pirModOriginalParameter = pirModParameter ≫ bZeroIncidenceSquareParameter ∧
    pirModToGlobal ≫ originalPencilGlobalFamilyParameter =
      pirModParameter ≫ bZeroIncidenceSquareParameter :=
  ⟨⟨pir_rel, pir_r_mul_a, pir_strict1, pir_v_mul_r, pir_q_mul_b, pir_strict2, pir_p_mul_a,
      pir_p'_mul_v, pir_v4_mul_s⟩,
    ⟨pir_exc1_regular, pir_exc2_regular, pir_exc3a_regular, pir_exc3v_regular⟩,
    pirBlowup1_cover, pirBlowup2_cover, pirBlowup3_cover, pirBlowup_inter,
    ⟨pirInter1Iso⟩, ⟨pirInter2Iso⟩, ⟨pirInter3Iso⟩,
    ⟨pirι1a_over, pirι1s_over, pirι2b_over, pirι2r_over, pirι3a_over, pirι3v_over⟩,
    ⟨pirInclB3_over, pirInclS3_over⟩, pirMod_isPullback,
    ⟨pirMod2_unchanged_b, pirMod2_replaced_r, pirMod_unchanged_s, pirMod_replaced_a⟩, rfl,
    ⟨pirEquiv1_base_comp, pirEquiv2_base_comp, pirEquiv3_base_comp, pirEquiv4_base_comp⟩,
    ⟨pirEquiv1_q, pirEquiv1_r, pirEquiv2_p, pirEquiv2_v, pirEquiv2_r, pirEquiv3_p', pirEquiv3_v,
      pirEquiv3_r, pirEquiv4_v4⟩,
    pirMod_cover, pirModChart_over, ⟨pirPhi3_ι₁, pirPhi3_ι₂⟩, pirPhi_ι, pirPhi_inv_ι, pirPhi_over,
    pirPhi_inv_over, pirMod_overlap_isPullback, pir_fullTransition_eq, bZeroSSFull_cocycle,
    ⟨pirPhi_toQuadChart, pirPhi_toQuadFamily, pirPhi_toGlobal, pirPhi_parameter,
      pirPhi_originalParameter⟩,
    ⟨pirPhi_inv_toQuadChart, pirPhi_inv_toQuadFamily, pirPhi_inv_toGlobal, pirPhi_inv_parameter,
      pirPhi_inv_originalParameter⟩,
    pirMod_t_eq_s_sq, pirMod_literal_square⟩

end
end E11Paper1.Chart4

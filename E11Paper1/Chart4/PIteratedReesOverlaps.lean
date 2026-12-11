module

public import E11Paper1.Chart4.PIteratedReesCharts

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 3 (rings): the genuine Rees intersections and the
chart-replacement gluing maps

* Ring-hom extensionality along the route (`pir1a_ext`, `pir2r_ext`, `pir3v_ext`, ...): maps out of
  each Rees chart ring are determined by `S` and the slopes.
* The three genuine intersection rings of standard charts,
  `A₃ₐᵥ` (`D₊(aT) ∩ D₊(vT)` in step 3), `A₂br` (`D₊(bT) ∩ D₊(rT)` in step 2) and
  `A₁ₐₛ` (`D₊(aT) ∩ D₊(sT)` in step 1), are identified with the EXISTING overlap rings
  `SSArmAway .u2 = U2[1/p]`, `SSArmAway .u1 = U1[1/q]`, `SSArmAway .u4 = U4[1/v]` through mathlib's
  `Away.isLocalization_mul`; the Rees transitions become the localization maps and the EXISTING
  transitions `bZeroSSU3ToArm` (`pirOv2_R`, ...).
* The chart-replacement gluing maps `pirθ1 : A₃ᵥ → A₂br` and `pirθ4 : A₃ᵥ → A₁ₐₛ` and the proofs that
  they are compatible with the UNCHANGED charts of the previous steps:
  `pirθ1 ∘ (A₂r → A₃ᵥ) = (A₂r → A₂br)` (the Rees transition of step 2) and
  `pirθ4 ∘ (A₁ₐ → A₂r → A₃ᵥ) = (A₁ₐ → A₁ₐₛ)` (the Rees transition of step 1).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Extensionality along the route -/

theorem pir1a_ext {T : Type} [CommRing T] (φ ψ : PIR1a →+* T)
    (hS : ∀ x, φ (pirBase1a x) = ψ (pirBase1a x)) (hr : φ pirR = ψ pirR) : φ = ψ :=
  rees_ringHom_ext pirI1_eq_as pirA_mem1 pirS_mem1 φ ψ hS (by rw [← pirR_def]; exact hr)

theorem pir1s_ext {T : Type} [CommRing T] (φ ψ : PIR1s →+* T)
    (hS : ∀ x, φ (pirBase1s x) = ψ (pirBase1s x)) (hv : φ pirV4 = ψ pirV4) : φ = ψ :=
  rees_ringHom_ext pirI1_eq_sa pirS_mem1 pirA_mem1 φ ψ hS (by rw [← pirV4_def]; exact hv)

theorem pir2b_ext {T : Type} [CommRing T] (φ ψ : PIR2b →+* T)
    (hS : ∀ x, φ (pirBase2b (pirBase1a x)) = ψ (pirBase2b (pirBase1a x)))
    (hr : φ (pirBase2b pirR) = ψ (pirBase2b pirR)) (hq : φ pirQ = ψ pirQ) : φ = ψ :=
  rees_ringHom_ext pirI2_eq_br pirB_mem2 pirR_mem2 φ ψ
    (fun x => RingHom.congr_fun (pir1a_ext (φ.comp pirBase2b) (ψ.comp pirBase2b) hS hr) x)
    (by rw [← pirQ_def]; exact hq)

theorem pir2r_ext {T : Type} [CommRing T] (φ ψ : PIR2r →+* T)
    (hS : ∀ x, φ (pirBase2r (pirBase1a x)) = ψ (pirBase2r (pirBase1a x)))
    (hr : φ (pirBase2r pirR) = ψ (pirBase2r pirR)) (hv : φ pirV = ψ pirV) : φ = ψ :=
  rees_ringHom_ext pirI2_eq_rb pirR_mem2 pirB_mem2 φ ψ
    (fun x => RingHom.congr_fun (pir1a_ext (φ.comp pirBase2r) (ψ.comp pirBase2r) hS hr) x)
    (by rw [← pirV_def]; exact hv)

theorem pir3a_ext {T : Type} [CommRing T] (φ ψ : PIR3a →+* T)
    (hS : ∀ x, φ (pirBase3a (pirBase2r (pirBase1a x))) = ψ (pirBase3a (pirBase2r (pirBase1a x))))
    (hr : φ (pirBase3a (pirBase2r pirR)) = ψ (pirBase3a (pirBase2r pirR)))
    (hv : φ (pirBase3a pirV) = ψ (pirBase3a pirV)) (hp : φ pirP = ψ pirP) : φ = ψ :=
  rees_ringHom_ext pirI3_eq_av pirA_mem3 pirV_mem3 φ ψ
    (fun x => RingHom.congr_fun (pir2r_ext (φ.comp pirBase3a) (ψ.comp pirBase3a) hS hr hv) x)
    (by rw [← pirP_def]; exact hp)

theorem pir3v_ext {T : Type} [CommRing T] (φ ψ : PIR3v →+* T)
    (hS : ∀ x, φ (pirBase3v (pirBase2r (pirBase1a x))) = ψ (pirBase3v (pirBase2r (pirBase1a x))))
    (hr : φ (pirBase3v (pirBase2r pirR)) = ψ (pirBase3v (pirBase2r pirR)))
    (hv : φ (pirBase3v pirV) = ψ (pirBase3v pirV)) (hp : φ pirP' = ψ pirP') : φ = ψ :=
  rees_ringHom_ext pirI3_eq_va pirV_mem3 pirA_mem3 φ ψ
    (fun x => RingHom.congr_fun (pir2r_ext (φ.comp pirBase3v) (ψ.comp pirBase3v) hS hr hv) x)
    (by rw [← pirP'_def]; exact hp)

/-! ## The transition maps of the three Rees steps -/

/-- Step 3: `A₃ₐ → A₃ₐᵥ` and `A₃ᵥ → A₃ₐᵥ`. -/
abbrev pirMap3L : PIR3a →+* PIR3av := reesAwayMapL pirA2 pirV pirA_mem3 pirV_mem3
abbrev pirMap3R : PIR3v →+* PIR3av := reesAwayMapR pirA2 pirV pirA_mem3 pirV_mem3

/-- Step 2: `A₂b → A₂br` and `A₂r → A₂br`. -/
abbrev pirMap2L : PIR2b →+* PIR2br := reesAwayMapL pirB1 pirR pirB_mem2 pirR_mem2
abbrev pirMap2R : PIR2r →+* PIR2br := reesAwayMapR pirB1 pirR pirB_mem2 pirR_mem2

/-- Step 1: `A₁ₐ → A₁ₐₛ` and `A₁ₛ → A₁ₐₛ`. -/
abbrev pirMap1L : PIR1a →+* PIR1as := reesAwayMapL pirA pirS pirA_mem1 pirS_mem1
abbrev pirMap1R : PIR1s →+* PIR1as := reesAwayMapR pirA pirS pirA_mem1 pirS_mem1

theorem pirMap3_base (x : PIR2r) : pirMap3L (pirBase3a x) = pirMap3R (pirBase3v x) :=
  reesAwayMap_base _ _ _ _ x
theorem pirMap2_base (x : PIR1a) : pirMap2L (pirBase2b x) = pirMap2R (pirBase2r x) :=
  reesAwayMap_base _ _ _ _ x
theorem pirMap1_base (x : PIRS) : pirMap1L (pirBase1a x) = pirMap1R (pirBase1s x) :=
  reesAwayMap_base _ _ _ _ x

theorem pirMap3_ratio : pirMap3L pirP * pirMap3R pirP' = 1 := by
  rw [pirP_def, pirP'_def]; exact reesAwayMap_ratio_mul _ _ _ _
theorem pirMap2_ratio : pirMap2L pirQ * pirMap2R pirV = 1 := by
  rw [pirQ_def, pirV_def]; exact reesAwayMap_ratio_mul _ _ _ _
theorem pirMap1_ratio : pirMap1L pirR * pirMap1R pirV4 = 1 := by
  rw [pirR_def, pirV4_def]; exact reesAwayMap_ratio_mul _ _ _ _

/-! ## Step 3 intersection: `A₃ₐᵥ ≃ U2[1/p]` -/

/-- **The genuine intersection ring of step 3 is the existing `U2[1/p]`.** -/
def pirOv2 : PIR3av ≃+* SSArmAway .u2 :=
  reesOverlapEquivL pirA2 pirV pirA_mem3 pirV_mem3 pirEquiv2 (ssX 2)
    (by rw [← pirP_def]; exact pirEquiv2_p)

theorem pirOv2_L (x : PIR3a) : pirOv2 (pirMap3L x) = algebraMap _ _ (pirEquiv2 x) :=
  reesOverlapEquivL_awayMapL _ _ _ _ _ _ _ x

theorem pir_inv_eq {B : Type} [CommRing B] {x y w : B} (hx : w * x = 1) (hy : w * y = 1) :
    x = y :=
  calc x = x * (w * y) := by rw [hy, mul_one]
    _ = (w * x) * y := by ring
    _ = y := by rw [hx, one_mul]

/-- **From the other chart, the transition is the EXISTING `bZeroSSU3ToArm .u2`.** -/
theorem pirOv2_R_comp :
    pirOv2.toRingHom.comp pirMap3R = (bZeroSSU3ToArm .u2).toRingHom.comp pirEquiv3.toRingHom := by
  apply pir3v_ext
  · intro x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe]
    rw [pirEquiv3_base, ← pirMap3_base, pirOv2_L, pirEquiv2_base]
    exact RingHom.congr_fun (bZeroSSArm_compat .u2) x
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe]
    rw [← pirMap3_base, pirOv2_L, pirEquiv2_r, pirEquiv3_r]
    rw [bZeroSSU3ToArm_X]
    simp [bZeroSSU3ToArmVals]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe]
    rw [← pirMap3_base, pirOv2_L, pirEquiv2_v, pirEquiv3_v]
    rw [bZeroSSU3ToArm_X]
    simp [bZeroSSU3ToArmVals]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe]
    rw [pirEquiv3_p']
    rw [bZeroSSU3ToArm_X]
    have h1 := congrArg pirOv2 pirMap3_ratio
    rw [map_mul, map_one, pirOv2_L, pirEquiv2_p] at h1
    exact pir_inv_eq h1 (ssLoc_mul_inv .u2 2)

theorem pirOv2_R (y : PIR3v) : pirOv2 (pirMap3R y) = bZeroSSU3ToArm .u2 (pirEquiv3 y) :=
  RingHom.congr_fun pirOv2_R_comp y

/-! ## Step 2 intersection: `A₂br ≃ U1[1/q]` and the gluing map `pirθ1` -/

/-- **The genuine intersection ring of step 2 is the existing `U1[1/q]`.** -/
def pirOv1 : PIR2br ≃+* SSArmAway .u1 :=
  reesOverlapEquivL pirB1 pirR pirB_mem2 pirR_mem2 pirEquiv1 (ssX 3)
    (by rw [← pirQ_def]; exact pirEquiv1_q)

theorem pirOv1_L (x : PIR2b) : pirOv1 (pirMap2L x) = algebraMap _ _ (pirEquiv1 x) :=
  reesOverlapEquivL_awayMapL _ _ _ _ _ _ _ x

/-- **The chart-replacement gluing map** `A₃ᵥ → A₂br`: the `v`-chart of the step-3 blow-up restricted
to the intersection with the `b`-chart of step 2. -/
def pirθ1 : PIR3v →+* PIR2br :=
  pirOv1.symm.toRingHom.comp ((bZeroSSU3ToArm .u1).toRingHom.comp pirEquiv3.toRingHom)

theorem pirOv1_θ1 (y : PIR3v) : pirOv1 (pirθ1 y) = bZeroSSU3ToArm .u1 (pirEquiv3 y) := by
  simp only [pirθ1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe, RingEquiv.apply_symm_apply]

/-- **Agreement with the unchanged chart of step 2**: `pirθ1 ∘ (A₂r → A₃ᵥ)` IS the Rees transition
`A₂r → A₂br` of the step-2 blow-up (no centre compatibility is assumed). -/
theorem pirθ1_base : pirθ1.comp pirBase3v = pirMap2R := by
  have key : pirOv1.toRingHom.comp (pirθ1.comp pirBase3v) = pirOv1.toRingHom.comp pirMap2R := by
    apply pir2r_ext
    · intro x
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [pirOv1_θ1, pirEquiv3_base, ← pirMap2_base, pirOv1_L, pirEquiv1_base]
      exact (RingHom.congr_fun (bZeroSSArm_compat .u1) x).symm
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [pirOv1_θ1, pirEquiv3_r, ← pirMap2_base, pirOv1_L, pirEquiv1_r, bZeroSSU3ToArm_X]
      simp [bZeroSSU3ToArmVals]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [pirOv1_θ1, pirEquiv3_v, bZeroSSU3ToArm_X]
      have h1 := congrArg pirOv1 pirMap2_ratio
      rw [map_mul, map_one, pirOv1_L, pirEquiv1_q] at h1
      exact (pir_inv_eq h1 (ssLoc_mul_inv .u1 3)).symm
  ext y
  exact pirOv1.injective (RingHom.congr_fun key y)

/-! ## Step 1 intersection: `A₁ₐₛ ≃ U4[1/v]` and the gluing map `pirθ4` -/

/-- **The genuine intersection ring of step 1 is the existing `U4[1/v]`.** -/
def pirOv4 : PIR1as ≃+* SSArmAway .u4 :=
  reesOverlapEquivR pirA pirS pirA_mem1 pirS_mem1 pirEquiv4 (ssX 2)
    (by rw [← pirV4_def]; exact pirEquiv4_v4)

theorem pirOv4_R (x : PIR1s) : pirOv4 (pirMap1R x) = algebraMap _ _ (pirEquiv4 x) :=
  reesOverlapEquivR_awayMapR _ _ _ _ _ _ _ x

/-- **The chart-replacement gluing map** `A₃ᵥ → A₁ₐₛ`: the `v`-chart of the step-3 blow-up restricted
to the intersection with the `s`-chart of step 1. -/
def pirθ4 : PIR3v →+* PIR1as :=
  pirOv4.symm.toRingHom.comp ((bZeroSSU3ToArm .u4).toRingHom.comp pirEquiv3.toRingHom)

theorem pirOv4_θ4 (y : PIR3v) : pirOv4 (pirθ4 y) = bZeroSSU3ToArm .u4 (pirEquiv3 y) := by
  simp only [pirθ4, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.toRingHom_eq_coe, RingEquiv.apply_symm_apply]

/-- **Agreement with the unchanged chart of step 1**: `pirθ4 ∘ (A₁ₐ → A₂r → A₃ᵥ)` IS the Rees
transition `A₁ₐ → A₁ₐₛ` of the step-1 blow-up. -/
theorem pirθ4_base : pirθ4.comp (pirBase3v.comp pirBase2r) = pirMap1L := by
  have key : pirOv4.toRingHom.comp (pirθ4.comp (pirBase3v.comp pirBase2r)) =
      pirOv4.toRingHom.comp pirMap1L := by
    apply pir1a_ext
    · intro x
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [pirOv4_θ4, pirEquiv3_base, pirMap1_base, pirOv4_R, pirEquiv4_base]
      exact (RingHom.congr_fun (bZeroSSArm_compat .u4) x).symm
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [pirOv4_θ4, pirEquiv3_r, bZeroSSU3ToArm_X]
      have h1 := congrArg pirOv4 pirMap1_ratio
      rw [map_mul, map_one, pirOv4_R, pirEquiv4_v4, mul_comm] at h1
      exact (pir_inv_eq h1 (ssLoc_mul_inv .u4 2)).symm
  ext y
  exact pirOv4.injective (RingHom.congr_fun key y)

end
end E11Paper1.Chart4

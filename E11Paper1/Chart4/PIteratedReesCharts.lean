module

public import E11Paper1.Chart4.PIteratedReesRings

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 2 (PRG2, rings): the four final genuine
homogeneous chart rings ARE the fixed `BZeroSSChartRing c`

For each final chart we build the chart map `ψ_c : A_c → S[1/d_c]` (`d_c = bZeroSSDenom c`) by
iterating the generic `reesChartLift` along the ordered route, prove it is INJECTIVE by torsion
transfer through the intermediate rings, and prove its image is EXACTLY the accepted affine
blow-up algebra `bZeroSSBlowupAlgebra c`.  Composing with the accepted `bZeroSSBlowupEquiv c` gives
`pirEquiv c : A_c ≃+* BZeroSSChartRing c`, characterised by `ψ_c x = bZeroSSToBlowup c (pirEquiv x)`.
It carries the composite structure map from `S` to the LITERAL `bZeroSSFromSubst c` (all signs
included), and the Rees slopes to the listed chart coordinates:

* `U1 = A₂b`:  `q = rT/bT ↦ q`, `r ↦ b q`;
* `U2 = A₃ₐ`:  `p = vT/aT ↦ p`;
* `U3 = A₃ᵥ`:  `p' = aT/vT ↦ p`, `v ↦ v`, `r ↦ r`;
* `U4 = A₁ₛ`:  `v₄ = aT/sT ↦ v`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Units and kernels in `S[1/d_c]` -/

abbrev PIRL (c : BZeroSSChart) := Localization.Away (bZeroSSDenom c)

abbrev pirLoc (c : BZeroSSChart) : PIRS →+* PIRL c := algebraMap _ _

theorem pirLoc_ker (c : BZeroSSChart) (x : PIRS) (h : pirLoc c x = 0) :
    ∃ m : ℕ, bZeroSSDenom c ^ m * x = 0 := by
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (bZeroSSDenom c)) _ x).1 h
  exact ⟨m, hm⟩

theorem pirDenom_unit (c : BZeroSSChart) : IsUnit (pirLoc c (bZeroSSDenom c)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem pirHi1 : pirLoc .u1 pirA * pirLoc .u1 pirB * ssDI .u1 = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := PIRL .u1) (bZeroSSDenom .u1)
  change pirLoc .u1 (pirA * pirB) * ssDI .u1 = 1 at h
  rw [map_mul] at h; exact h

theorem pirHi2 : pirLoc .u2 pirA * pirLoc .u2 pirS * ssDI .u2 = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := PIRL .u2) (bZeroSSDenom .u2)
  change pirLoc .u2 (pirA * pirS) * ssDI .u2 = 1 at h
  rw [map_mul] at h; exact h

theorem pirHi3 : pirLoc .u3 pirA * pirLoc .u3 pirB * pirLoc .u3 pirS * ssDI .u3 = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := PIRL .u3) (bZeroSSDenom .u3)
  change pirLoc .u3 (pirA * pirB * pirS) * ssDI .u3 = 1 at h
  rw [map_mul, map_mul] at h; exact h

theorem pirHi4 : pirLoc .u4 pirS * ssDI .u4 = 1 :=
  IsLocalization.Away.mul_invSelf (S := PIRL .u4) (bZeroSSDenom .u4)

theorem pir_isUnit_of_hi {B : Type} [CommRing B] {x y : B} (h : x * y = 1) : IsUnit x :=
  ⟨⟨x, y, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem pirA_unit1 : IsUnit (pirLoc .u1 pirA) :=
  pir_isUnit_of_hi (y := pirLoc .u1 pirB * ssDI .u1) (by rw [← pirHi1]; ring)
theorem pirB_unit1 : IsUnit (pirLoc .u1 pirB) :=
  pir_isUnit_of_hi (y := pirLoc .u1 pirA * ssDI .u1) (by rw [← pirHi1]; ring)
theorem pirA_unit2 : IsUnit (pirLoc .u2 pirA) :=
  pir_isUnit_of_hi (y := pirLoc .u2 pirS * ssDI .u2) (by rw [← pirHi2]; ring)
theorem pirS_unit2 : IsUnit (pirLoc .u2 pirS) :=
  pir_isUnit_of_hi (y := pirLoc .u2 pirA * ssDI .u2) (by rw [← pirHi2]; ring)
theorem pirA_unit3 : IsUnit (pirLoc .u3 pirA) :=
  pir_isUnit_of_hi (y := pirLoc .u3 pirB * pirLoc .u3 pirS * ssDI .u3) (by rw [← pirHi3]; ring)
theorem pirB_unit3 : IsUnit (pirLoc .u3 pirB) :=
  pir_isUnit_of_hi (y := pirLoc .u3 pirA * pirLoc .u3 pirS * ssDI .u3) (by rw [← pirHi3]; ring)
theorem pirS_unit3 : IsUnit (pirLoc .u3 pirS) :=
  pir_isUnit_of_hi (y := pirLoc .u3 pirA * pirLoc .u3 pirB * ssDI .u3) (by rw [← pirHi3]; ring)
theorem pirS_unit4 : IsUnit (pirLoc .u4 pirS) := pir_isUnit_of_hi pirHi4

theorem pir_eq_of_mul {B : Type} [CommRing B] {x y z w : B} (h1 : x * w = z) (h2 : y * w = z)
    (hw : IsUnit w) : x = y :=
  hw.mul_left_injective (h1.trans h2.symm)

/-! ## The chart maps -/

/-- `U4`: `A₁ₛ → S[1/s]`. -/
def pirψ4 : PIR1s →+* PIRL .u4 := reesChartLift (pirLoc .u4) pirS pirS_mem1 pirS_unit4

/-- `U1`: `A₁ₐ → S[1/(ab)]`, then `A₂b → S[1/(ab)]`. -/
def pirψ1a : PIR1a →+* PIRL .u1 := reesChartLift (pirLoc .u1) pirA pirA_mem1 pirA_unit1

theorem pirψ1a_base (x : PIRS) : pirψ1a (pirBase1a x) = pirLoc .u1 x := reesChartLift_base _ _ _ _ x

theorem pirψ1a_b1_unit : IsUnit (pirψ1a pirB1) := by rw [pirB1_def, pirψ1a_base]; exact pirB_unit1

def pirψ1 : PIR2b →+* PIRL .u1 := reesChartLift pirψ1a pirB1 pirB_mem2 pirψ1a_b1_unit

/-- `U2`: `A₁ₐ → S[1/(as)]`, `A₂r → S[1/(as)]`, `A₃ₐ → S[1/(as)]`. -/
def pirψ2a : PIR1a →+* PIRL .u2 := reesChartLift (pirLoc .u2) pirA pirA_mem1 pirA_unit2

theorem pirψ2a_base (x : PIRS) : pirψ2a (pirBase1a x) = pirLoc .u2 x := reesChartLift_base _ _ _ _ x

theorem pirψ2a_r_mul : pirψ2a pirR * pirLoc .u2 pirA = pirLoc .u2 pirS := by
  have h := reesChartLift_ratio (pirLoc .u2) pirA pirS pirA_mem1 pirS_mem1 pirA_unit2
  rw [← pirR_def] at h; exact h

theorem pirψ2a_r_unit : IsUnit (pirψ2a pirR) :=
  isUnit_of_mul_isUnit_left (y := pirLoc .u2 pirA) (by rw [pirψ2a_r_mul]; exact pirS_unit2)

def pirψ2r : PIR2r →+* PIRL .u2 := reesChartLift pirψ2a pirR pirR_mem2 pirψ2a_r_unit

theorem pirψ2r_base (x : PIR1a) : pirψ2r (pirBase2r x) = pirψ2a x := reesChartLift_base _ _ _ _ x

theorem pirψ2r_a_unit : IsUnit (pirψ2r pirA2) := by
  rw [pirA2_def, pirψ2r_base, pirψ2a_base]; exact pirA_unit2

def pirψ2 : PIR3a →+* PIRL .u2 := reesChartLift pirψ2r pirA2 pirA_mem3 pirψ2r_a_unit

/-- `U3`: `A₁ₐ → S[1/(abs)]`, `A₂r → S[1/(abs)]`, `A₃ᵥ → S[1/(abs)]`. -/
def pirψ3a : PIR1a →+* PIRL .u3 := reesChartLift (pirLoc .u3) pirA pirA_mem1 pirA_unit3

theorem pirψ3a_base (x : PIRS) : pirψ3a (pirBase1a x) = pirLoc .u3 x := reesChartLift_base _ _ _ _ x

theorem pirψ3a_r_mul : pirψ3a pirR * pirLoc .u3 pirA = pirLoc .u3 pirS := by
  have h := reesChartLift_ratio (pirLoc .u3) pirA pirS pirA_mem1 pirS_mem1 pirA_unit3
  rw [← pirR_def] at h; exact h

theorem pirψ3a_r_unit : IsUnit (pirψ3a pirR) :=
  isUnit_of_mul_isUnit_left (y := pirLoc .u3 pirA) (by rw [pirψ3a_r_mul]; exact pirS_unit3)

def pirψ3r : PIR2r →+* PIRL .u3 := reesChartLift pirψ3a pirR pirR_mem2 pirψ3a_r_unit

theorem pirψ3r_base (x : PIR1a) : pirψ3r (pirBase2r x) = pirψ3a x := reesChartLift_base _ _ _ _ x

theorem pirψ3r_v_mul : pirψ3r pirV * pirψ3a pirR = pirLoc .u3 pirB := by
  have h := reesChartLift_ratio pirψ3a pirR pirB1 pirR_mem2 pirB_mem2 pirψ3a_r_unit
  rw [← pirV_def, pirB1_def, pirψ3a_base] at h; exact h

theorem pirψ3r_v_unit : IsUnit (pirψ3r pirV) :=
  isUnit_of_mul_isUnit_left (y := pirψ3a pirR) (by rw [pirψ3r_v_mul]; exact pirB_unit3)

def pirψ3 : PIR3v →+* PIRL .u3 := reesChartLift pirψ3r pirV pirV_mem3 pirψ3r_v_unit

/-! ## Injectivity (torsion transfer along the route) -/

theorem pirψ4_injective : Function.Injective pirψ4 :=
  reesChartLift_injective _ _ _ _ (fun x hx => pirLoc_ker .u4 x hx)

theorem pirψ1a_torsion (y : PIR1a) (hy : pirψ1a y = 0) : ∃ m : ℕ, pirBase1a (pirB ^ m) * y = 0 :=
  reesChartLift_torsion _ _ _ _ pirB (fun x hx => pirLoc_ker .u1 x hx) y hy

theorem pirψ1_injective : Function.Injective pirψ1 :=
  reesChartLift_injective _ _ _ _ (fun y hy => by
    obtain ⟨m, hm⟩ := pirψ1a_torsion y hy
    exact ⟨m, by rw [pirB1_def, ← map_pow]; exact hm⟩)

theorem pirψ2a_torsion (y : PIR1a) (hy : pirψ2a y = 0) : ∃ m : ℕ, pirBase1a (pirS ^ m) * y = 0 :=
  reesChartLift_torsion _ _ _ _ pirS (fun x hx => pirLoc_ker .u2 x hx) y hy

theorem pirψ2r_injective : Function.Injective pirψ2r :=
  reesChartLift_injective _ _ _ _ (fun y hy => by
    obtain ⟨m, hm⟩ := pirψ2a_torsion y hy
    refine ⟨m, reesBase_f_pow_mul_eq_zero pirA pirA_mem1 m _ ?_⟩
    change pirBase1a (pirA ^ m) * _ = 0
    rw [← hm, map_pow, map_pow, ← pir_r_mul_a]
    ring)

theorem pirψ2_injective : Function.Injective pirψ2 :=
  reesChartLift_injective _ _ _ _ (fun y hy => by
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    exact pirψ2r_injective (hy.trans (map_zero _).symm))

theorem pirψ3a_torsion (y : PIR1a) (hy : pirψ3a y = 0) :
    ∃ m : ℕ, pirBase1a ((pirB * pirS) ^ m) * y = 0 :=
  reesChartLift_torsion _ _ _ _ (pirB * pirS) (fun x hx => by
    obtain ⟨m, hm⟩ := pirLoc_ker .u3 x hx
    exact ⟨m, by rw [← mul_assoc]; exact hm⟩) y hy

theorem pirψ3r_torsion (y : PIR2r) (hy : pirψ3r y = 0) :
    ∃ m : ℕ, pirBase2r (pirB1 ^ m) * y = 0 :=
  reesChartLift_torsion _ _ _ _ pirB1 (fun x hx => by
    obtain ⟨m, hm⟩ := pirψ3a_torsion x hx
    refine ⟨m, reesBase_f_pow_mul_eq_zero pirA pirA_mem1 m _ ?_⟩
    change pirBase1a (pirA ^ m) * _ = 0
    rw [← hm, map_pow, map_pow, map_mul, ← pir_r_mul_a, pirB1_def]
    ring) y hy

theorem pirψ3_injective : Function.Injective pirψ3 :=
  reesChartLift_injective _ _ _ _ (fun y hy => by
    obtain ⟨m, hm⟩ := pirψ3r_torsion y hy
    refine ⟨m, reesBase_f_pow_mul_eq_zero pirR pirR_mem2 m _ ?_⟩
    change pirBase2r (pirR ^ m) * _ = 0
    rw [← hm, map_pow, map_pow, ← pir_v_mul_r]
    ring)


/-! ## Values of the chart maps on the slopes -/

theorem pirψ4_v4_mul : pirψ4 pirV4 * pirLoc .u4 pirS = pirLoc .u4 pirA := by
  have h := reesChartLift_ratio (pirLoc .u4) pirS pirA pirS_mem1 pirA_mem1 pirS_unit4
  rw [← pirV4_def] at h; exact h

theorem pirψ1a_r_mul : pirψ1a pirR * pirLoc .u1 pirA = pirLoc .u1 pirS := by
  have h := reesChartLift_ratio (pirLoc .u1) pirA pirS pirA_mem1 pirS_mem1 pirA_unit1
  rw [← pirR_def] at h; exact h

theorem pirψ1_q_mul : pirψ1 pirQ * pirψ1a pirB1 = pirψ1a pirR := by
  have h := reesChartLift_ratio pirψ1a pirB1 pirR pirB_mem2 pirR_mem2 pirψ1a_b1_unit
  rw [← pirQ_def] at h; exact h

theorem pirψ2r_v_mul : pirψ2r pirV * pirψ2a pirR = pirψ2a pirB1 := by
  have h := reesChartLift_ratio pirψ2a pirR pirB1 pirR_mem2 pirB_mem2 pirψ2a_r_unit
  rw [← pirV_def] at h; exact h

theorem pirψ2_p_mul : pirψ2 pirP * pirψ2r pirA2 = pirψ2r pirV := by
  have h := reesChartLift_ratio pirψ2r pirA2 pirV pirA_mem3 pirV_mem3 pirψ2r_a_unit
  rw [← pirP_def] at h; exact h

theorem pirψ3_p'_mul : pirψ3 pirP' * pirψ3r pirV = pirψ3r pirA2 := by
  have h := reesChartLift_ratio pirψ3r pirV pirA2 pirV_mem3 pirA_mem3 pirψ3r_v_unit
  rw [← pirP'_def] at h; exact h

theorem pirψ4_v4 : pirψ4 pirV4 = ssL .u4 2 * ssDI .u4 :=
  pir_eq_of_mul pirψ4_v4_mul (by linear_combination (pirLoc .u4 pirA) * pirHi4) pirS_unit4

theorem pirψ1a_r : pirψ1a pirR = ssL .u1 1 * ssL .u1 4 * ssDI .u1 :=
  pir_eq_of_mul pirψ1a_r_mul (by linear_combination (pirLoc .u1 pirS) * pirHi1) pirA_unit1

theorem pirψ1_base (x : PIR1a) : pirψ1 (pirBase2b x) = pirψ1a x := reesChartLift_base _ _ _ _ x

theorem pirψ1_q : pirψ1 pirQ = ssL .u1 4 * ssDI .u1 := by
  have h := pirψ1_q_mul
  rw [pirB1_def, pirψ1a_base, pirψ1a_r] at h
  exact pir_eq_of_mul h (by ring) pirB_unit1

theorem pirψ2a_r : pirψ2a pirR = ssL .u2 4 ^ 2 * ssDI .u2 :=
  pir_eq_of_mul pirψ2a_r_mul (by linear_combination (pirLoc .u2 pirS) * pirHi2) pirA_unit2

theorem pirψ2r_v : pirψ2r pirV = ssL .u2 2 ^ 2 * ssL .u2 1 * ssDI .u2 := by
  have h := pirψ2r_v_mul
  rw [pirB1_def, pirψ2a_base, pirψ2a_r] at h
  refine pir_eq_of_mul h ?_ (by rw [← pirψ2a_r]; exact pirψ2a_r_unit)
  linear_combination (pirLoc .u2 pirB * (pirLoc .u2 pirA * pirLoc .u2 pirS * ssDI .u2 + 1)) * pirHi2

theorem pirψ2_base (x : PIR2r) : pirψ2 (pirBase3a x) = pirψ2r x := reesChartLift_base _ _ _ _ x

theorem pirψ2_p : pirψ2 pirP = ssL .u2 2 * ssL .u2 1 * ssDI .u2 := by
  have h := pirψ2_p_mul
  rw [pirψ2r_v, pirA2_def, pirψ2r_base, pirψ2a_base] at h
  exact pir_eq_of_mul h (by ring) pirA_unit2

theorem pirψ3a_r : pirψ3a pirR = ssL .u3 1 * ssL .u3 4 ^ 2 * ssDI .u3 :=
  pir_eq_of_mul pirψ3a_r_mul (by linear_combination (pirLoc .u3 pirS) * pirHi3) pirA_unit3

theorem pirψ3r_v : pirψ3r pirV = ssL .u3 2 ^ 2 * ssL .u3 1 ^ 2 * ssDI .u3 := by
  have h := pirψ3r_v_mul
  rw [pirψ3a_r] at h
  refine pir_eq_of_mul h ?_ (by rw [← pirψ3a_r]; exact pirψ3a_r_unit)
  linear_combination (pirLoc .u3 pirB * (pirLoc .u3 pirA * pirLoc .u3 pirB * pirLoc .u3 pirS *
    ssDI .u3 + 1)) * pirHi3

theorem pirψ3_base (x : PIR2r) : pirψ3 (pirBase3v x) = pirψ3r x := reesChartLift_base _ _ _ _ x

theorem pirψ3_p' : pirψ3 pirP' = ssL .u3 2 * ssL .u3 4 ^ 2 * ssDI .u3 := by
  have h := pirψ3_p'_mul
  rw [pirψ3r_v, pirA2_def, pirψ3r_base, pirψ3a_base] at h
  refine pir_eq_of_mul h ?_ (by rw [← pirψ3r_v]; exact pirψ3r_v_unit)
  linear_combination (pirLoc .u3 pirA * (pirLoc .u3 pirA * pirLoc .u3 pirB * pirLoc .u3 pirS *
    ssDI .u3 + 1)) * pirHi3

/-! ## Ranges: exactly the accepted affine blow-up algebras -/

theorem pirLoc_mem (c : BZeroSSChart) (x : PIRS) : pirLoc c x ∈ bZeroSSBlowupAlgebra c :=
  Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)

theorem pirFrac_mem (c : BZeroSSChart) {z : PIRL c} (hz : z ∈ bZeroSSFracs c) :
    z ∈ bZeroSSBlowupAlgebra c :=
  Algebra.subset_adjoin (Or.inr hz)

theorem pirψ4_mem (y : PIR1s) : pirψ4 y ∈ bZeroSSBlowupAlgebra .u4 :=
  reesChartLift_mem (pirLoc .u4) pirI1_eq_sa pirS_mem1 pirA_mem1 pirS_unit4
    (bZeroSSBlowupAlgebra .u4).toSubring (pirLoc_mem .u4)
    (by rw [← pirV4_def]; exact (pirψ4_v4 ▸ pirFrac_mem .u4 (by simp [bZeroSSFracs]) :
      pirψ4 pirV4 ∈ bZeroSSBlowupAlgebra .u4)) y

theorem pirψ1a_mem (y : PIR1a) : pirψ1a y ∈ bZeroSSBlowupAlgebra .u1 :=
  reesChartLift_mem (pirLoc .u1) pirI1_eq_as pirA_mem1 pirS_mem1 pirA_unit1
    (bZeroSSBlowupAlgebra .u1).toSubring (pirLoc_mem .u1)
    (by rw [← pirR_def]; exact (pirψ1a_r ▸ pirFrac_mem .u1 (by simp [bZeroSSFracs]) :
      pirψ1a pirR ∈ bZeroSSBlowupAlgebra .u1)) y

theorem pirψ1_mem (y : PIR2b) : pirψ1 y ∈ bZeroSSBlowupAlgebra .u1 :=
  reesChartLift_mem pirψ1a pirI2_eq_br pirB_mem2 pirR_mem2 pirψ1a_b1_unit
    (bZeroSSBlowupAlgebra .u1).toSubring pirψ1a_mem
    (by rw [← pirQ_def]; exact (pirψ1_q ▸ pirFrac_mem .u1 (by simp [bZeroSSFracs]) :
      pirψ1 pirQ ∈ bZeroSSBlowupAlgebra .u1)) y

theorem pirψ2a_mem (y : PIR1a) : pirψ2a y ∈ bZeroSSBlowupAlgebra .u2 :=
  reesChartLift_mem (pirLoc .u2) pirI1_eq_as pirA_mem1 pirS_mem1 pirA_unit2
    (bZeroSSBlowupAlgebra .u2).toSubring (pirLoc_mem .u2)
    (by rw [← pirR_def]; exact (pirψ2a_r ▸ pirFrac_mem .u2 (by simp [bZeroSSFracs]) :
      pirψ2a pirR ∈ bZeroSSBlowupAlgebra .u2)) y

theorem pirψ2r_mem (y : PIR2r) : pirψ2r y ∈ bZeroSSBlowupAlgebra .u2 :=
  reesChartLift_mem pirψ2a pirI2_eq_rb pirR_mem2 pirB_mem2 pirψ2a_r_unit
    (bZeroSSBlowupAlgebra .u2).toSubring pirψ2a_mem
    (by rw [← pirV_def]; exact (pirψ2r_v ▸ pirFrac_mem .u2 (by simp [bZeroSSFracs]) :
      pirψ2r pirV ∈ bZeroSSBlowupAlgebra .u2)) y

theorem pirψ2_mem (y : PIR3a) : pirψ2 y ∈ bZeroSSBlowupAlgebra .u2 :=
  reesChartLift_mem pirψ2r pirI3_eq_av pirA_mem3 pirV_mem3 pirψ2r_a_unit
    (bZeroSSBlowupAlgebra .u2).toSubring pirψ2r_mem
    (by rw [← pirP_def]; exact (pirψ2_p ▸ pirFrac_mem .u2 (by simp [bZeroSSFracs]) :
      pirψ2 pirP ∈ bZeroSSBlowupAlgebra .u2)) y

theorem pirψ3a_mem (y : PIR1a) : pirψ3a y ∈ bZeroSSBlowupAlgebra .u3 :=
  reesChartLift_mem (pirLoc .u3) pirI1_eq_as pirA_mem1 pirS_mem1 pirA_unit3
    (bZeroSSBlowupAlgebra .u3).toSubring (pirLoc_mem .u3)
    (by rw [← pirR_def]; exact (pirψ3a_r ▸ pirFrac_mem .u3 (by simp [bZeroSSFracs]) :
      pirψ3a pirR ∈ bZeroSSBlowupAlgebra .u3)) y

theorem pirψ3r_mem (y : PIR2r) : pirψ3r y ∈ bZeroSSBlowupAlgebra .u3 :=
  reesChartLift_mem pirψ3a pirI2_eq_rb pirR_mem2 pirB_mem2 pirψ3a_r_unit
    (bZeroSSBlowupAlgebra .u3).toSubring pirψ3a_mem
    (by rw [← pirV_def]; exact (pirψ3r_v ▸ pirFrac_mem .u3 (by simp [bZeroSSFracs]) :
      pirψ3r pirV ∈ bZeroSSBlowupAlgebra .u3)) y

theorem pirψ3_mem (y : PIR3v) : pirψ3 y ∈ bZeroSSBlowupAlgebra .u3 :=
  reesChartLift_mem pirψ3r pirI3_eq_va pirV_mem3 pirA_mem3 pirψ3r_v_unit
    (bZeroSSBlowupAlgebra .u3).toSubring pirψ3r_mem
    (by rw [← pirP'_def]; exact (pirψ3_p' ▸ pirFrac_mem .u3 (by simp [bZeroSSFracs]) :
      pirψ3 pirP' ∈ bZeroSSBlowupAlgebra .u3)) y

/-- Reverse inclusion: the affine blow-up algebra lies in the image, given `S` and the listed
fractions do. -/
theorem pir_blowup_le_range (c : BZeroSSChart) {A : Type} [CommRing A] (ψ : A →+* PIRL c)
    (hS : ∀ x : PIRS, ∃ y, ψ y = pirLoc c x) (hF : ∀ z ∈ bZeroSSFracs c, ∃ y, ψ y = z)
    (z : PIRL c) (hz : z ∈ bZeroSSBlowupAlgebra c) : ∃ y, ψ y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with ⟨x, rfl⟩ | hw
    · exact hS x
    · exact hF w hw
  | algebraMap r =>
    obtain ⟨y, hy⟩ := hS (algebraMap ℂ PIRS r)
    exact ⟨y, by rw [hy, ← IsScalarTower.algebraMap_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x * y, map_mul _ _ _⟩

/-! ## The generic equivalence onto the fixed chart ring -/

/-- Injective chart map with image exactly `bZeroSSBlowupAlgebra c`, composed with the accepted
`bZeroSSBlowupEquiv c`. -/
def pirChartEquiv (c : BZeroSSChart) {A : Type} [CommRing A] (ψ : A →+* PIRL c)
    (hmem : ∀ y, ψ y ∈ bZeroSSBlowupAlgebra c) (hinj : Function.Injective ψ)
    (hsurj : ∀ z ∈ bZeroSSBlowupAlgebra c, ∃ y, ψ y = z) : A ≃+* BZeroSSChartRing c :=
  (RingEquiv.ofBijective (ψ.codRestrict (bZeroSSBlowupAlgebra c) hmem)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun z => by
      obtain ⟨y, hy⟩ := hsurj z.1 z.2; exact ⟨y, Subtype.ext hy⟩⟩).trans
    (bZeroSSBlowupEquiv c).symm.toRingEquiv

theorem pirChartEquiv_eq_iff (c : BZeroSSChart) {A : Type} [CommRing A] (ψ : A →+* PIRL c)
    (hmem) (hinj) (hsurj) (x : A) (y : BZeroSSChartRing c) :
    pirChartEquiv c ψ hmem hinj hsurj x = y ↔ ψ x = bZeroSSToBlowup c y := by
  constructor
  · rintro rfl
    change _ = ((bZeroSSBlowupEquiv c ((bZeroSSBlowupEquiv c).symm _) : bZeroSSBlowupAlgebra c) :
      PIRL c)
    rw [AlgEquiv.apply_symm_apply]; rfl
  · intro h
    apply (bZeroSSBlowupEquiv c).injective
    apply Subtype.ext
    change ((bZeroSSBlowupEquiv c ((bZeroSSBlowupEquiv c).symm _) : bZeroSSBlowupAlgebra c) :
      PIRL c) = bZeroSSToBlowup c y
    rw [AlgEquiv.apply_symm_apply]; exact h

theorem pirToBlowup_fromSubst (c : BZeroSSChart) (x : PIRS) :
    bZeroSSToBlowup c (bZeroSSFromSubst c x) = pirLoc c x := by
  rw [bZeroSSToBlowup, ← AlgHom.comp_apply, ssBlowupMap_comp]; rfl

/-! ## The four equivalences -/

theorem pirψ4_surj (z : PIRL .u4) (hz : z ∈ bZeroSSBlowupAlgebra .u4) : ∃ y, pirψ4 y = z :=
  pir_blowup_le_range .u4 pirψ4 (fun x => ⟨pirBase1s x, reesChartLift_base _ _ _ _ x⟩)
    (fun w hw => by
      simp only [bZeroSSFracs, Set.mem_singleton_iff] at hw
      exact ⟨pirV4, by rw [hw, pirψ4_v4]⟩) z hz

theorem pirψ1_surj (z : PIRL .u1) (hz : z ∈ bZeroSSBlowupAlgebra .u1) : ∃ y, pirψ1 y = z :=
  pir_blowup_le_range .u1 pirψ1
    (fun x => ⟨pirBase2b (pirBase1a x), by rw [pirψ1_base, pirψ1a_base]⟩)
    (fun w hw => by
      simp only [bZeroSSFracs, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨pirBase2b pirR, by rw [pirψ1_base, pirψ1a_r]⟩
      · exact ⟨pirQ, pirψ1_q⟩) z hz

theorem pirψ2_surj (z : PIRL .u2) (hz : z ∈ bZeroSSBlowupAlgebra .u2) : ∃ y, pirψ2 y = z :=
  pir_blowup_le_range .u2 pirψ2
    (fun x => ⟨pirBase3a (pirBase2r (pirBase1a x)), by rw [pirψ2_base, pirψ2r_base, pirψ2a_base]⟩)
    (fun w hw => by
      simp only [bZeroSSFracs, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨pirBase3a (pirBase2r pirR), by rw [pirψ2_base, pirψ2r_base, pirψ2a_r]⟩
      · exact ⟨pirBase3a pirV, by rw [pirψ2_base, pirψ2r_v]⟩
      · exact ⟨pirP, pirψ2_p⟩) z hz

theorem pirψ3_surj (z : PIRL .u3) (hz : z ∈ bZeroSSBlowupAlgebra .u3) : ∃ y, pirψ3 y = z :=
  pir_blowup_le_range .u3 pirψ3
    (fun x => ⟨pirBase3v (pirBase2r (pirBase1a x)), by rw [pirψ3_base, pirψ3r_base, pirψ3a_base]⟩)
    (fun w hw => by
      simp only [bZeroSSFracs, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨pirBase3v (pirBase2r pirR), by rw [pirψ3_base, pirψ3r_base, pirψ3a_r]⟩
      · exact ⟨pirBase3v pirV, by rw [pirψ3_base, pirψ3r_v]⟩
      · exact ⟨pirP', pirψ3_p'⟩) z hz

/-- **PRG2, `U1`**: `A₂b ≃ BZeroSSChartRing .u1`. -/
def pirEquiv1 : PIR2b ≃+* BZeroSSChartRing .u1 :=
  pirChartEquiv .u1 pirψ1 pirψ1_mem pirψ1_injective pirψ1_surj

/-- **PRG2, `U2`**: `A₃ₐ ≃ BZeroSSChartRing .u2`. -/
def pirEquiv2 : PIR3a ≃+* BZeroSSChartRing .u2 :=
  pirChartEquiv .u2 pirψ2 pirψ2_mem pirψ2_injective pirψ2_surj

/-- **PRG2, `U3`**: `A₃ᵥ ≃ BZeroSSChartRing .u3`. -/
def pirEquiv3 : PIR3v ≃+* BZeroSSChartRing .u3 :=
  pirChartEquiv .u3 pirψ3 pirψ3_mem pirψ3_injective pirψ3_surj

/-- **PRG2, `U4`**: `A₁ₛ ≃ BZeroSSChartRing .u4`. -/
def pirEquiv4 : PIR1s ≃+* BZeroSSChartRing .u4 :=
  pirChartEquiv .u4 pirψ4 pirψ4_mem pirψ4_injective pirψ4_surj

theorem pirEquiv1_eq_iff (x : PIR2b) (y : BZeroSSChartRing .u1) :
    pirEquiv1 x = y ↔ pirψ1 x = bZeroSSToBlowup .u1 y := pirChartEquiv_eq_iff _ _ _ _ _ x y
theorem pirEquiv2_eq_iff (x : PIR3a) (y : BZeroSSChartRing .u2) :
    pirEquiv2 x = y ↔ pirψ2 x = bZeroSSToBlowup .u2 y := pirChartEquiv_eq_iff _ _ _ _ _ x y
theorem pirEquiv3_eq_iff (x : PIR3v) (y : BZeroSSChartRing .u3) :
    pirEquiv3 x = y ↔ pirψ3 x = bZeroSSToBlowup .u3 y := pirChartEquiv_eq_iff _ _ _ _ _ x y
theorem pirEquiv4_eq_iff (x : PIR1s) (y : BZeroSSChartRing .u4) :
    pirEquiv4 x = y ↔ pirψ4 x = bZeroSSToBlowup .u4 y := pirChartEquiv_eq_iff _ _ _ _ _ x y

/-! ## Base compatibility: the composite structure maps become the LITERAL `bZeroSSFromSubst c` -/

theorem pirEquiv1_base (x : PIRS) : pirEquiv1 (pirBase2b (pirBase1a x)) = bZeroSSFromSubst .u1 x :=
  (pirEquiv1_eq_iff _ _).2 (by rw [pirψ1_base, pirψ1a_base, pirToBlowup_fromSubst])

theorem pirEquiv2_base (x : PIRS) :
    pirEquiv2 (pirBase3a (pirBase2r (pirBase1a x))) = bZeroSSFromSubst .u2 x :=
  (pirEquiv2_eq_iff _ _).2 (by rw [pirψ2_base, pirψ2r_base, pirψ2a_base, pirToBlowup_fromSubst])

theorem pirEquiv3_base (x : PIRS) :
    pirEquiv3 (pirBase3v (pirBase2r (pirBase1a x))) = bZeroSSFromSubst .u3 x :=
  (pirEquiv3_eq_iff _ _).2 (by rw [pirψ3_base, pirψ3r_base, pirψ3a_base, pirToBlowup_fromSubst])

theorem pirEquiv4_base (x : PIRS) : pirEquiv4 (pirBase1s x) = bZeroSSFromSubst .u4 x :=
  (pirEquiv4_eq_iff _ _).2 (by
    rw [show pirψ4 (pirBase1s x) = pirLoc .u4 x from reesChartLift_base _ _ _ _ x,
      pirToBlowup_fromSubst])

/-! ## The Rees slopes become the listed chart coordinates -/

theorem pirEquiv1_q : pirEquiv1 pirQ = ssX 3 :=
  (pirEquiv1_eq_iff _ _).2 (by rw [pirψ1_q, bZeroSSToBlowup_X]; rfl)

theorem pirEquiv1_r : pirEquiv1 (pirBase2b pirR) = ssX 2 * ssX 3 :=
  (pirEquiv1_eq_iff _ _).2 (by
    rw [pirψ1_base, pirψ1a_r, map_mul, bZeroSSToBlowup_X, bZeroSSToBlowup_X]
    simp only [bZeroSSBlowupVals, Matrix.cons_val]; ring)

theorem pirEquiv2_p : pirEquiv2 pirP = ssX 2 :=
  (pirEquiv2_eq_iff _ _).2 (by rw [pirψ2_p, bZeroSSToBlowup_X]; rfl)

theorem pirEquiv2_v : pirEquiv2 (pirBase3a pirV) = ssX 1 * ssX 2 :=
  (pirEquiv2_eq_iff _ _).2 (by
    rw [pirψ2_base, pirψ2r_v, map_mul, bZeroSSToBlowup_X, bZeroSSToBlowup_X]
    simp only [bZeroSSBlowupVals, Matrix.cons_val]; ring)

theorem pirEquiv2_r : pirEquiv2 (pirBase3a (pirBase2r pirR)) = -(ssX 2 * ssX 3) :=
  (pirEquiv2_eq_iff _ _).2 (by
    rw [pirψ2_base, pirψ2r_base, pirψ2a_r, map_neg, map_mul, bZeroSSToBlowup_X, bZeroSSToBlowup_X]
    simp only [bZeroSSBlowupVals, Matrix.cons_val]
    linear_combination (ssDI .u2) * ssSLoc_rel (bZeroSSDenom .u2))

theorem pirEquiv3_p' : pirEquiv3 pirP' = ssX 2 :=
  (pirEquiv3_eq_iff _ _).2 (by rw [pirψ3_p', bZeroSSToBlowup_X]; rfl)

theorem pirEquiv3_v : pirEquiv3 (pirBase3v pirV) = ssX 1 :=
  (pirEquiv3_eq_iff _ _).2 (by rw [pirψ3_base, pirψ3r_v, bZeroSSToBlowup_X]; rfl)

theorem pirEquiv3_r : pirEquiv3 (pirBase3v (pirBase2r pirR)) = ssX 3 :=
  (pirEquiv3_eq_iff _ _).2 (by rw [pirψ3_base, pirψ3r_base, pirψ3a_r, bZeroSSToBlowup_X]; rfl)

theorem pirEquiv4_v4 : pirEquiv4 pirV4 = ssX 2 :=
  (pirEquiv4_eq_iff _ _).2 (by rw [pirψ4_v4, bZeroSSToBlowup_X]; rfl)

end
end E11Paper1.Chart4

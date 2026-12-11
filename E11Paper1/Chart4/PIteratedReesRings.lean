module

public import E11Paper1.Chart4.BZeroSecondSlopeResolutionBlowup
public import E11Paper1.PIteratedReesGeneric

@[expose] public section

/-!
# P-ITERATED-REES-GEOMETRIC-IDENTIFICATION, part 1: the three genuine Rees steps (rings)

`S = BZeroSecondSlopeSubstRing`, `a = chartX 2`, `b = chartX 1`, `c = chartX 3`, `s = chartX 4`
(relation `a b c + s² = 0`, together with the first hypersurface relation in the spectators).
The ordered route of `BZeroSecondSlopeResolutionBlowup` is realised by three genuine mathlib
`Proj` of genuine graded Rees algebras (`ReesTwoGeneratorProj`):

1. `I₁ = (a, s) ⊆ S`; standard opens `D₊(aT)`, `D₊(sT)` with rings `A₁ₐ = A_(aT)`, `A₁ₛ = A_(sT)`,
   intersection ring `A₁ₐₛ`; slope `r = sT/aT ∈ A₁ₐ`;
2. on the `a`-chart, `I₂ = (b, r) ⊆ A₁ₐ`; rings `A₂b`, `A₂r`, `A₂br`; slopes `q = rT/bT ∈ A₂b`,
   `v = bT/rT ∈ A₂r`;
3. on the conifold chart `A₂r`, `I₃ = (a, v) ⊆ A₂r`; rings `A₃ₐ`, `A₃ᵥ`, `A₃ₐᵥ`; slopes
   `p = vT/aT ∈ A₃ₐ`, `p' = aT/vT ∈ A₃ᵥ`.

The four FINAL chart rings are `A₂b` (`U1`), `A₃ₐ` (`U2`), `A₃ᵥ` (`U3`), `A₁ₛ` (`U4`).  Each comes
with its composite structure map from `S` and a chart map into `S[1/d_c]` (`d_c = bZeroSSDenom c`),
built by the generic `reesChartLift`; injectivity is proved by torsion transfer through the
intermediate rings (no domain hypothesis on `S` is used).
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial HomogeneousLocalization

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The base ring and the first centre -/

/-- `S`, the actual raw second-slope chart presentation. -/
abbrev PIRS := BZeroSecondSlopeSubstRing

abbrev pirA : PIRS := chartX 2
abbrev pirB : PIRS := chartX 1
abbrev pirC : PIRS := chartX 3
abbrev pirS : PIRS := chartX 4

/-- The relation `b a c + s² = 0` of `S`. -/
theorem pir_rel : pirB * pirA * pirC + pirS ^ 2 = 0 := by
  have h := chart_relation_apply (AlgHom.id ℂ PIRS) 1
  rw [bZeroSecondSlopeSubst_relations.2] at h
  simpa using h

/-- The first centre `I₁ = (a, s)`. -/
abbrev pirI1 : Ideal PIRS := Ideal.span {pirA, pirS}

theorem pirA_mem1 : pirA ∈ pirI1 := Ideal.subset_span (Set.mem_insert _ _)
theorem pirS_mem1 : pirS ∈ pirI1 := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
theorem pirI1_eq_as : pirI1 = Ideal.span {pirA, pirS} := rfl
theorem pirI1_eq_sa : pirI1 = Ideal.span {pirS, pirA} := by rw [pirI1, Set.pair_comm]

abbrev pirAT : reesAlgebra pirI1 := reesT pirA pirA_mem1
abbrev pirST : reesAlgebra pirI1 := reesT pirS pirS_mem1

/-- `A₁ₐ = A_(aT)`, `A₁ₛ = A_(sT)`, `A₁ₐₛ = A_(aT·sT)`. -/
def PIR1a : Type := Away (reesGrade pirI1) pirAT
instance : CommRing PIR1a := inferInstanceAs (CommRing (Away (reesGrade pirI1) pirAT))
def PIR1s : Type := Away (reesGrade pirI1) pirST
instance : CommRing PIR1s := inferInstanceAs (CommRing (Away (reesGrade pirI1) pirST))
def PIR1as : Type := Away (reesGrade pirI1) (pirAT * pirST)
instance : CommRing PIR1as := inferInstanceAs (CommRing (Away (reesGrade pirI1) (pirAT * pirST)))

abbrev pirBase1a : PIRS →+* PIR1a := reesBase pirA pirA_mem1
abbrev pirBase1s : PIRS →+* PIR1s := reesBase pirS pirS_mem1

/-- The slope `r = sT/aT ∈ A₁ₐ`. -/
irreducible_def pirR : PIR1a := reesRatio pirA pirS pirA_mem1 pirS_mem1

/-- The slope `v₄ = aT/sT ∈ A₁ₛ` (the coordinate `v` of `U4`). -/
irreducible_def pirV4 : PIR1s := reesRatio pirS pirA pirS_mem1 pirA_mem1

/-! ## The second centre `I₂ = (b, r)` on the `a`-chart -/

irreducible_def pirB1 : PIR1a := pirBase1a pirB

abbrev pirI2 : Ideal PIR1a := Ideal.span {pirB1, pirR}

theorem pirB_mem2 : pirB1 ∈ pirI2 := Ideal.subset_span (Set.mem_insert _ _)
theorem pirR_mem2 : pirR ∈ pirI2 := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
theorem pirI2_eq_br : pirI2 = Ideal.span {pirB1, pirR} := rfl
theorem pirI2_eq_rb : pirI2 = Ideal.span {pirR, pirB1} := by rw [pirI2, Set.pair_comm]

abbrev pirBT : reesAlgebra pirI2 := reesT pirB1 pirB_mem2
abbrev pirRT : reesAlgebra pirI2 := reesT pirR pirR_mem2

def PIR2b : Type := Away (reesGrade pirI2) pirBT
instance : CommRing PIR2b := inferInstanceAs (CommRing (Away (reesGrade pirI2) pirBT))
def PIR2r : Type := Away (reesGrade pirI2) pirRT
instance : CommRing PIR2r := inferInstanceAs (CommRing (Away (reesGrade pirI2) pirRT))
def PIR2br : Type := Away (reesGrade pirI2) (pirBT * pirRT)
instance : CommRing PIR2br := inferInstanceAs (CommRing (Away (reesGrade pirI2) (pirBT * pirRT)))

abbrev pirBase2b : PIR1a →+* PIR2b := reesBase pirB1 pirB_mem2
abbrev pirBase2r : PIR1a →+* PIR2r := reesBase pirR pirR_mem2

/-- The slope `q = rT/bT ∈ A₂b`. -/
irreducible_def pirQ : PIR2b := reesRatio pirB1 pirR pirB_mem2 pirR_mem2

/-- The slope `v = bT/rT ∈ A₂r`. -/
irreducible_def pirV : PIR2r := reesRatio pirR pirB1 pirR_mem2 pirB_mem2

/-! ## The third centre `I₃ = (a, v)` on the conifold chart -/

irreducible_def pirA2 : PIR2r := pirBase2r (pirBase1a pirA)

abbrev pirI3 : Ideal PIR2r := Ideal.span {pirA2, pirV}

theorem pirA_mem3 : pirA2 ∈ pirI3 := Ideal.subset_span (Set.mem_insert _ _)
theorem pirV_mem3 : pirV ∈ pirI3 := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
theorem pirI3_eq_av : pirI3 = Ideal.span {pirA2, pirV} := rfl
theorem pirI3_eq_va : pirI3 = Ideal.span {pirV, pirA2} := by rw [pirI3, Set.pair_comm]

abbrev pirA3T : reesAlgebra pirI3 := reesT pirA2 pirA_mem3
abbrev pirVT : reesAlgebra pirI3 := reesT pirV pirV_mem3

def PIR3a : Type := Away (reesGrade pirI3) pirA3T
instance : CommRing PIR3a := inferInstanceAs (CommRing (Away (reesGrade pirI3) pirA3T))
def PIR3v : Type := Away (reesGrade pirI3) pirVT
instance : CommRing PIR3v := inferInstanceAs (CommRing (Away (reesGrade pirI3) pirVT))
def PIR3av : Type := Away (reesGrade pirI3) (pirA3T * pirVT)
instance : CommRing PIR3av := inferInstanceAs (CommRing (Away (reesGrade pirI3) (pirA3T * pirVT)))

abbrev pirBase3a : PIR2r →+* PIR3a := reesBase pirA2 pirA_mem3
abbrev pirBase3v : PIR2r →+* PIR3v := reesBase pirV pirV_mem3

/-- The slope `p = vT/aT ∈ A₃ₐ`. -/
irreducible_def pirP : PIR3a := reesRatio pirA2 pirV pirA_mem3 pirV_mem3

/-- The slope `p' = aT/vT ∈ A₃ᵥ`. -/
irreducible_def pirP' : PIR3v := reesRatio pirV pirA2 pirV_mem3 pirA_mem3

/-! ## The strict-transform relations in the intermediate rings -/

/-- `r · a = s` in `A₁ₐ`. -/
theorem pir_r_mul_a : pirR * pirBase1a pirA = pirBase1a pirS := by
  rw [pirR_def]; exact reesRatio_mul_base _ _ _ _

/-- `q · b = r` in `A₂b`. -/
theorem pir_q_mul_b : pirQ * pirBase2b pirB1 = pirBase2b pirR := by
  rw [pirQ_def]; exact reesRatio_mul_base _ _ _ _

/-- `v · r = b` in `A₂r`. -/
theorem pir_v_mul_r : pirV * pirBase2r pirR = pirBase2r pirB1 := by
  rw [pirV_def]; exact reesRatio_mul_base _ _ _ _

/-- `p · a = v` in `A₃ₐ`. -/
theorem pir_p_mul_a : pirP * pirBase3a pirA2 = pirBase3a pirV := by
  rw [pirP_def]; exact reesRatio_mul_base _ _ _ _

/-- `p' · v = a` in `A₃ᵥ`. -/
theorem pir_p'_mul_v : pirP' * pirBase3v pirV = pirBase3v pirA2 := by
  rw [pirP'_def]; exact reesRatio_mul_base _ _ _ _

/-- `v₄ · s = a` in `A₁ₛ`. -/
theorem pir_v4_mul_s : pirV4 * pirBase1s pirS = pirBase1s pirA := by
  rw [pirV4_def]; exact reesRatio_mul_base _ _ _ _

end
end E11Paper1.Chart4

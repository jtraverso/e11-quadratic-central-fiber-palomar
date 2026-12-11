module

public import E11Paper1.BZeroSPOverlapGeneric
public import E11Paper1.Chart4.BZeroSecondSlopeResolutionOverlaps
public import E11Paper1.Chart4.BZeroSparseResolutionGate
public import E11Paper1.Chart4.BZeroPROverlapGate

@[expose] public section

/-!
# BZERO-RESOLVED-SP-OVERLAP, part 1: the four affine chart comparisons (algebra)

The EXISTING resolved models are `BZeroSparseResolved` (`S`, eight charts of the triangulation of
`2Δ₃` around the diagonal `AB–CD`) and `BZeroSecondSlopeResolved` (`P`, four charts `U1 … U4`).
The raw S/P overlap of the ORIGINAL charts is `S[1/k] ≃ P[1/h]` (`bZeroSPEquiv`), with `k` and `h`
RECIPROCAL: `k = 1/h`, `x1 = h·b_P`, `x2 = a_P`, `x3 = c_P` (raw coordinates `S = (x0,x1,x2,x3,t,k)`,
`P = (x0,b_P,a_P,c_P,t,h)`), and after base change `t = s²` with `s` the actual root.

**The face.**  The character `k = a` has order `⟨m_a, n⟩ = 2,0,0,0,1,1,1,0,0,0` on the rays
`A,B,C,D,AB,AC,AD,BC,BD,CD`.  So on `D(k)` only the rays `B, C, D, BC, BD, CD` (the face `BCD` of
`2Δ₃`) survive, and the cones of the existing triangulation in that face are exactly the four
triangles `{B,BC,BD}` (from `cB`), `{C,BC,CD}` (from `cC`), `{D,BD,CD}` (from `cD`) and
`{BC,BD,CD}` (from `m3`): the four-triangle subdivision of `2Δ₂`.  The P-side toric coordinates are
`a_P = c`, `b_P = a·b`, `c_P = d`, and the EXISTING P four-cone model is the same subdivision.
The subdivisions AGREE; there is no obstruction.  The four comparison pieces are

* `p1`: `U1 (x0,a,b,q,h)` ↔ `cD[1/a]`;  * `p2`: `U2 (x0,a,p,c,h)` ↔ `cB[1/a]`;
* `p3`: `U3 (x0,v,p,r,h)` ↔ `m3[1/a]`;  * `p4`: `U4 (x0,b,v,c,h)` ↔ `cC[1/a]`.

We DERIVE the explicit ring maps `F_p : U_P → U_S[1/a]` and `G_p : U_S → U_P[1/h]` from the raw
overlap substitution: both send the LITERAL FIRST relation of the source chart to zero because
the chart substitution evaluated at the values reproduces the raw overlap map
(`spoF_subst`, `spoG_subst`), and the raw relations `x0 - B·k`, `B(x0, h b, a, c) - x0 h` correspond
under `k = 1/h` (`spoRawPtoS`, `spoRawStoP`).  The second relations `k x1 x2 x3 + s²` and
`b_P a_P c_P + s²` are built into the toric parametrizations.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## The raw overlap substitutions, at the level of the `t = s²` presentations -/

/-- The raw S presentation `ℂ[x0,x1,x2,x3,s,k] ⧸ (x0 - B k, k x1 x2 x3 + s²)`. -/
abbrev SPORawS := BZeroSparseSubstRing
/-- The raw P presentation `ℂ[x0,b,a,c,s,h] ⧸ (B(x0,h b,a,c) - x0 h, b a c + s²)`. -/
abbrev SPORawP := BZeroSecondSlopeSubstRing

theorem spoRawS_rel {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) :
    σ (chartX 0) - (σ (chartX 3) ^ 2 + σ (chartX 0) ^ 4 * σ (chartX 1) ^ 4 +
      σ (chartX 1) ^ 4 + 1 + σ (chartX 2) ^ 4 + σ (chartX 0) ^ 4 * σ (chartX 3) ^ 4) *
        σ (chartX 5) = 0 ∧
    σ (chartX 5) * σ (chartX 1) * σ (chartX 2) * σ (chartX 3) + σ (chartX 4) ^ 2 = 0 := by
  have h0 := chart_relation_apply σ 0
  have h1 := chart_relation_apply σ 1
  rw [bZeroSparseSubst_relations.1] at h0
  rw [bZeroSparseSubst_relations.2] at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X] at h0 h1
  exact ⟨h0, h1⟩

theorem spoRawP_rel {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) :
    σ (chartX 3) ^ 2 + σ (chartX 0) ^ 4 * (σ (chartX 5) * σ (chartX 1)) ^ 4 +
      (σ (chartX 5) * σ (chartX 1)) ^ 4 + 1 + σ (chartX 2) ^ 4 + σ (chartX 0) ^ 4 * σ (chartX 3) ^ 4 -
        σ (chartX 0) * σ (chartX 5) = 0 ∧
    σ (chartX 1) * σ (chartX 2) * σ (chartX 3) + σ (chartX 4) ^ 2 = 0 := by
  have h0 := chart_relation_apply σ 0
  have h1 := chart_relation_apply σ 1
  rw [bZeroSecondSlopeSubst_relations.1] at h0
  rw [bZeroSecondSlopeSubst_relations.2] at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X] at h0 h1
  exact ⟨h0, h1⟩

/-- The raw values `P → T` attached to a raw S-point with `k` invertible:
`x0 ↦ x0`, `b_P ↦ x1 k`, `a_P ↦ x2`, `c_P ↦ x3`, `s ↦ s`, `h ↦ 1/k`. -/
def spoPtoSVals {T : Type} [CommRing T] (σ : SPORawS →+* T) (i : T) : Fin 6 → T :=
  ![σ (chartX 0), σ (chartX 1) * σ (chartX 5), σ (chartX 2), σ (chartX 3), σ (chartX 4), i]

/-- The raw values `S → T` attached to a raw P-point with `h` invertible:
`x0 ↦ x0`, `x1 ↦ h b_P`, `x2 ↦ a_P`, `x3 ↦ c_P`, `s ↦ s`, `k ↦ 1/h`. -/
def spoStoPVals {T : Type} [CommRing T] (σ : SPORawP →+* T) (i : T) : Fin 6 → T :=
  ![σ (chartX 0), σ (chartX 5) * σ (chartX 1), σ (chartX 2), σ (chartX 3), σ (chartX 4), i]

theorem spoPtoS_rels {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) (j : Fin 2) :
    aeval (spoPtoSVals σ.toRingHom i) (bZeroQuadSubstRelations (bZeroSecondRelations .slope) j) =
      0 := by
  obtain ⟨r0, r1⟩ := spoRawS_rel σ
  fin_cases j
  · change aeval _ (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 0) = 0
    rw [bZeroSecondSlopeSubst_relations.1]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X]
    simp only [spoPtoSVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e : i * (σ (chartX 1) * σ (chartX 5)) = σ (chartX 1) := by
      linear_combination σ (chartX 1) * hi
    rw [e]
    linear_combination (-i) * r0 - (σ (chartX 3) ^ 2 + σ (chartX 0) ^ 4 * σ (chartX 1) ^ 4 + σ (chartX 1) ^ 4 + 1 + σ (chartX 2) ^ 4 + σ (chartX 0) ^ 4 *
        σ (chartX 3) ^ 4) * hi
  · change aeval _ (bZeroQuadSubstRelations (bZeroSecondRelations .slope) 1) = 0
    rw [bZeroSecondSlopeSubst_relations.2]
    simp only [map_add, map_mul, map_pow, aeval_X]
    simp only [spoPtoSVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination r1

theorem spoStoP_rels {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) (j : Fin 2) :
    aeval (spoStoPVals σ.toRingHom i)
      (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) j) = 0 := by
  obtain ⟨r0, r1⟩ := spoRawP_rel σ
  fin_cases j
  · change aeval _ (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 0) = 0
    rw [bZeroSparseSubst_relations.1]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_X]
    simp only [spoStoPVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination (-i) * r0 - σ (chartX 0) * hi
  · change aeval _ (bZeroQuadSubstRelations (bZeroIncidenceRelations .sparse) 1) = 0
    rw [bZeroSparseSubst_relations.2]
    simp only [map_add, map_mul, map_pow, aeval_X]
    simp only [spoStoPVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination r1 + σ (chartX 1) * σ (chartX 2) * σ (chartX 3) * hi

/-- **The raw overlap substitution `P → T`** from a raw S-point with `k` invertible. -/
def spoRawPtoS {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) : SPORawP →ₐ[ℂ] T :=
  chartQuotLift _ (spoPtoSVals σ.toRingHom i) (spoPtoS_rels σ i hi)

/-- **The raw overlap substitution `S → T`** from a raw P-point with `h` invertible. -/
def spoRawStoP {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) : SPORawS →ₐ[ℂ] T :=
  chartQuotLift _ (spoStoPVals σ.toRingHom i) (spoStoP_rels σ i hi)

theorem spoRawPtoS_X {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawS →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) (k : Fin 6) :
    spoRawPtoS σ i hi (chartX k) = spoPtoSVals σ.toRingHom i k := by
  rw [show spoRawPtoS σ i hi (chartX k) = aeval (spoPtoSVals σ.toRingHom i) (X k) from rfl,
    aeval_X]

theorem spoRawStoP_X {T : Type} [CommRing T] [Algebra ℂ T] (σ : SPORawP →ₐ[ℂ] T) (i : T)
    (hi : σ (chartX 5) * i = 1) (k : Fin 6) :
    spoRawStoP σ i hi (chartX k) = spoStoPVals σ.toRingHom i k := by
  rw [show spoRawStoP σ i hi (chartX k) = aeval (spoStoPVals σ.toRingHom i) (X k) from rfl,
    aeval_X]

/-! ## The four pieces -/

set_option backward.isDefEq.respectTransparency false in
/-- The four comparison pieces. -/
inductive BZeroSPPiece
  | p1
  | p2
  | p3
  | p4
  deriving DecidableEq, Fintype

/-- The sparse chart of each piece: `cD, cB, m3, cC`. -/
def spoS : BZeroSPPiece → BZeroSpChart
  | .p1 => .cD
  | .p2 => .cB
  | .p3 => .m3
  | .p4 => .cC

/-- The second-slope chart of each piece: `U1, U2, U3, U4`. -/
def spoP : BZeroSPPiece → BZeroSSChart
  | .p1 => .u1
  | .p2 => .u2
  | .p3 => .u3
  | .p4 => .u4

/-- The slope `k = a` on the sparse chart of a piece: the toric coordinate which is the literal
image of raw coordinate 5 (`spoA_subst`). -/
def spoA : (p : BZeroSPPiece) → BZeroSpChartRing (spoS p)
  | .p1 => (spX 2 : BZeroSpChartRing .cD)
  | .p2 => (spX 2 : BZeroSpChartRing .cB)
  | .p3 => (spX 1 : BZeroSpChartRing .m3)
  | .p4 => (spX 2 : BZeroSpChartRing .cC)

/-- The slope `h` on the second-slope chart of a piece (coordinate 4 = raw coordinate 5). -/
abbrev spoH (p : BZeroSPPiece) : BZeroSSChartRing (spoP p) := ssX 4

theorem spoA_eq (p : BZeroSPPiece) :
    spoA p = (match p with
      | .p1 => (spX 2 : BZeroSpChartRing .cD)
      | .p2 => (spX 2 : BZeroSpChartRing .cB)
      | .p3 => (spX 1 : BZeroSpChartRing .m3)
      | .p4 => (spX 2 : BZeroSpChartRing .cC)) := by
  cases p <;> rfl

/-- **`spoA p` is the literal image of the raw slope `k` (raw coordinate 5).** -/
theorem spoA_subst (p : BZeroSPPiece) :
    (Ideal.Quotient.mk (Ideal.span {bZeroSpRelation (spoS p)}) (bZeroSpSubst (spoS p) 5) :
      BZeroSpChartRing (spoS p)) = spoA p := by
  obtain ⟨-, h2, h3, h4, -, -, h7, -⟩ := bZeroSpSubst_explicit
  cases p <;> simp [spoA, spoS, h2, h3, h4, h7] <;> rfl

/-- `U_S[1/a]`. -/
abbrev SPOS (p : BZeroSPPiece) := Localization.Away (spoA p)
/-- `U_P[1/h]`. -/
abbrev SPOP (p : BZeroSPPiece) := Localization.Away (spoH p)

/-- Chart coordinates in the localizations. -/
abbrev spoSl (p : BZeroSPPiece) (k : Fin 5) : SPOS p :=
  algebraMap (BZeroSpChartRing (spoS p)) (SPOS p) (spX k)
abbrev spoPl (p : BZeroSPPiece) (k : Fin 5) : SPOP p :=
  algebraMap (BZeroSSChartRing (spoP p)) (SPOP p) (ssX k)
abbrev spoAinv (p : BZeroSPPiece) : SPOS p := IsLocalization.Away.invSelf (spoA p)
abbrev spoHinv (p : BZeroSPPiece) : SPOP p := IsLocalization.Away.invSelf (spoH p)

theorem spoA_mul_inv (p : BZeroSPPiece) : algebraMap _ (SPOS p) (spoA p) * spoAinv p = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem spoH_mul_inv (p : BZeroSPPiece) : spoPl p 4 * spoHinv p = 1 :=
  IsLocalization.Away.mul_invSelf _

/-- The raw S chart map into `U_S[1/a]`. -/
def spoSigS (p : BZeroSPPiece) : SPORawS →ₐ[ℂ] SPOS p :=
  (IsScalarTower.toAlgHom ℂ (BZeroSpChartRing (spoS p)) (SPOS p)).comp (bZeroSpFromSubst (spoS p))

/-- The raw P chart map into `U_P[1/h]`. -/
def spoSigP (p : BZeroSPPiece) : SPORawP →ₐ[ℂ] SPOP p :=
  (IsScalarTower.toAlgHom ℂ (BZeroSSChartRing (spoP p)) (SPOP p)).comp (bZeroSSFromSubst (spoP p))

theorem spoSigS_X (p : BZeroSPPiece) (k : Fin 6) :
    spoSigS p (chartX k) = algebraMap (BZeroSpChartRing (spoS p)) (SPOS p)
      (Ideal.Quotient.mk (Ideal.span {bZeroSpRelation (spoS p)}) (bZeroSpSubst (spoS p) k)) := by
  simp only [spoSigS, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', bZeroSpFromSubst_X]

theorem spoSigP_X (p : BZeroSPPiece) (k : Fin 6) :
    spoSigP p (chartX k) = algebraMap (BZeroSSChartRing (spoP p)) (SPOP p)
      (Ideal.Quotient.mk (Ideal.span {bZeroSSRelation (spoP p)}) (bZeroSSSubst (spoP p) k)) := by
  simp only [spoSigP, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', bZeroSSFromSubst_X]

theorem spoSigS_k (p : BZeroSPPiece) : spoSigS p (chartX 5) * spoAinv p = 1 := by
  rw [spoSigS_X, spoA_subst]; exact spoA_mul_inv p

theorem spoSigP_h (p : BZeroSPPiece) : spoSigP p (chartX 5) * spoHinv p = 1 := by
  rw [spoSigP_X]; exact spoH_mul_inv p

/-- **The raw overlap map `P → U_S[1/a]`** (`h ↦ 1/k`, `b_P ↦ x1 k`). -/
def spoRawPS (p : BZeroSPPiece) : SPORawP →ₐ[ℂ] SPOS p :=
  spoRawPtoS (spoSigS p) (spoAinv p) (spoSigS_k p)

/-- **The raw overlap map `S → U_P[1/h]`** (`k ↦ 1/h`, `x1 ↦ h b_P`). -/
def spoRawSP (p : BZeroSPPiece) : SPORawS →ₐ[ℂ] SPOP p :=
  spoRawStoP (spoSigP p) (spoHinv p) (spoSigP_h p)

/-! ## The explicit chart maps -/

/-- Values of `F_p : U_P → U_S[1/a]`. -/
def spoFVals : (p : BZeroSPPiece) → Fin 5 → SPOS p
  | .p1 => ![spoSl .p1 0, spoSl .p1 4, spoSl .p1 2 * spoSl .p1 3, spoSl .p1 1, spoAinv .p1]
  | .p2 => ![spoSl .p2 0, spoSl .p2 3, spoSl .p2 1 * spoSl .p2 2, -spoSl .p2 4, spoAinv .p2]
  | .p3 => ![spoSl .p3 0, spoSl .p3 1 * spoSl .p3 4, spoSl .p3 2 * spoAinv .p3,
      spoSl .p3 1 * spoSl .p3 3, spoAinv .p3]
  | .p4 => ![spoSl .p4 0, spoSl .p4 2 * spoSl .p4 3, spoSl .p4 1, -spoSl .p4 4, spoAinv .p4]

/-- Values of `G_p : U_S → U_P[1/h]`. -/
def spoGVals : (p : BZeroSPPiece) → Fin 5 → SPOP p
  | .p1 => ![spoPl .p1 0, spoPl .p1 3, spoHinv .p1, spoPl .p1 2 * spoPl .p1 4, spoPl .p1 1]
  | .p2 => ![spoPl .p2 0, spoPl .p2 2 * spoPl .p2 4, spoHinv .p2, spoPl .p2 1, -spoPl .p2 3]
  | .p3 => ![spoPl .p3 0, spoHinv .p3, spoPl .p3 2 * spoHinv .p3, spoPl .p3 3 * spoPl .p3 4,
      spoPl .p3 1 * spoPl .p3 4]
  | .p4 => ![spoPl .p4 0, spoPl .p4 2, spoHinv .p4, spoPl .p4 1 * spoPl .p4 4, -spoPl .p4 3]

theorem spoA_mul_inv' (p : BZeroSPPiece) :
    (match p with
      | .p1 => spoSl .p1 2 * spoAinv .p1
      | .p2 => spoSl .p2 2 * spoAinv .p2
      | .p3 => spoSl .p3 1 * spoAinv .p3
      | .p4 => spoSl .p4 2 * spoAinv .p4 : SPOS p) = 1 := by
  cases p <;> exact spoA_mul_inv _

/-- Cancelling powers of `x · i = 1`. -/
theorem spo_eq_of_mul_inv {R : Type} [CommRing R] {x i a b : R} (h : x * i = 1) (m n : ℕ)
    (e : a * (x * i) ^ m = b * (x * i) ^ n) : a = b := by
  rw [h, one_pow, one_pow, mul_one, mul_one] at e; exact e

/-- Close a ring identity modulo `x · i = 1`. -/
macro "spo_close " h:term : tactic =>
  `(tactic| first
    | ring1
    | exact spo_eq_of_mul_inv $h 0 1 (by ring1)
    | exact spo_eq_of_mul_inv $h 1 0 (by ring1)
    | exact spo_eq_of_mul_inv $h 0 2 (by ring1)
    | exact spo_eq_of_mul_inv $h 2 0 (by ring1)
    | exact spo_eq_of_mul_inv $h 1 2 (by ring1)
    | exact spo_eq_of_mul_inv $h 2 1 (by ring1)
    | exact spo_eq_of_mul_inv $h 0 3 (by ring1)
    | exact spo_eq_of_mul_inv $h 3 0 (by ring1))

/-! Rewriting the substitutions of the charts of a piece WITHOUT unfolding the chart in types. -/
theorem spoSubstS_p1 : bZeroSpSubst (spoS .p1) = bZeroSpSubst .cD := rfl
theorem spoSubstS_p2 : bZeroSpSubst (spoS .p2) = bZeroSpSubst .cB := rfl
theorem spoSubstS_p3 : bZeroSpSubst (spoS .p3) = bZeroSpSubst .m3 := rfl
theorem spoSubstS_p4 : bZeroSpSubst (spoS .p4) = bZeroSpSubst .cC := rfl
theorem spoSubstP_p1 : bZeroSSSubst (spoP .p1) = bZeroSSSubst .u1 := rfl
theorem spoSubstP_p2 : bZeroSSSubst (spoP .p2) = bZeroSSSubst .u2 := rfl
theorem spoSubstP_p3 : bZeroSSSubst (spoP .p3) = bZeroSSSubst .u3 := rfl
theorem spoSubstP_p4 : bZeroSSSubst (spoP .p4) = bZeroSSSubst .u4 := rfl
theorem spoToricP_p1 : bZeroSSToric (spoP .p1) = ![X 1, X 2, -(X 1 * X 2 * X 3 ^ 2), X 1 * X 2 * X 3] := rfl
theorem spoToricP_p2 : bZeroSSToric (spoP .p2) = ![X 1, -(X 1 * X 2 ^ 2 * X 3), X 3, -(X 1 * X 2 * X 3)] := rfl
theorem spoToricP_p3 : bZeroSSToric (spoP .p3) = ![X 1 * X 2, X 3 * X 1, -(X 2 * X 3), X 1 * X 2 * X 3] := rfl
theorem spoToricP_p4 : bZeroSSToric (spoP .p4) = ![-(X 1 * X 2 ^ 2 * X 3), X 1, X 3, -(X 1 * X 2 * X 3)] := rfl

/-- **The chart substitution of `U_P` at the values of `F_p` reproduces the raw overlap map.** -/
theorem spoF_subst (p : BZeroSPPiece) (k : Fin 6) :
    aeval (spoFVals p) (bZeroSSSubst (spoP p) k) = spoRawPS p (chartX k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  have hi := spoA_mul_inv' p
  rw [spoRawPS, spoRawPtoS_X]
  cases p <;>
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [spoPtoSVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, spoSigS_X,
    spoSubstS_p1, spoSubstS_p2, spoSubstS_p3, spoSubstS_p4, spoSubstP_p1, spoSubstP_p2,
    spoSubstP_p3, spoSubstP_p4, spoToricP_p1, spoToricP_p2, spoToricP_p3, spoToricP_p4, h2, h3, h4, h7, bZeroSSSubst, spoFVals,
    map_mul, map_neg, map_pow, aeval_X] at hi ⊢
  all_goals spo_close hi

/-- **The chart substitution of `U_S` at the values of `G_p` reproduces the raw overlap map.** -/
theorem spoG_subst (p : BZeroSPPiece) (k : Fin 6) :
    aeval (spoGVals p) (bZeroSpSubst (spoS p) k) = spoRawSP p (chartX k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := bZeroSpSubst_explicit
  have hi := spoH_mul_inv p
  rw [spoRawSP, spoRawStoP_X]
  cases p <;>
  rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) k with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [spoStoPVals, Matrix.cons_val, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, spoSigP_X,
    spoSubstS_p1, spoSubstS_p2, spoSubstS_p3, spoSubstS_p4, spoSubstP_p1, spoSubstP_p2,
    spoSubstP_p3, spoSubstP_p4, spoToricP_p1, spoToricP_p2, spoToricP_p3, spoToricP_p4, h2, h3, h4, h7, bZeroSSSubst, spoGVals,
    map_mul, map_neg, map_pow, aeval_X] at hi ⊢
  all_goals spo_close hi

theorem spoF_rel (p : BZeroSPPiece) : aeval (spoFVals p) (bZeroSSRelation (spoP p)) = 0 :=
  ssRelation_vanish_of_coords _ (spoRawPS p) _ (spoF_subst p)

theorem spoG_rel (p : BZeroSPPiece) : aeval (spoGVals p) (bZeroSpRelation (spoS p)) = 0 :=
  spRelation_vanish_of_coords _ (spoRawSP p) _ (spoG_subst p)

/-- **`F_p : U_P → U_S[1/a]`**, sending the literal first relation of `U_P` to zero. -/
def spoF (p : BZeroSPPiece) : BZeroSSChartRing (spoP p) →ₐ[ℂ] SPOS p :=
  ssLift (spoP p) (spoFVals p) (spoF_rel p)

/-- **`G_p : U_S → U_P[1/h]`**, sending the literal first relation `x0 - B·k` of `U_S` to zero. -/
def spoG (p : BZeroSPPiece) : BZeroSpChartRing (spoS p) →ₐ[ℂ] SPOP p :=
  spLift (spoS p) (spoGVals p) (spoG_rel p)

theorem spoF_X (p : BZeroSPPiece) (k : Fin 5) : spoF p (ssX k) = spoFVals p k :=
  ssLift_X _ _ _ k

theorem spoG_X (p : BZeroSPPiece) (k : Fin 5) : spoG p (spX k) = spoGVals p k := by
  rw [spoG, spLift_mk, aeval_X]

/-- **Raw compatibility of `F_p`**: `F_p ∘ (P → U_P)` is the raw overlap map `P → U_S[1/a]`. -/
theorem spoF_fromSubst (p : BZeroSPPiece) :
    (spoF p).comp (bZeroSSFromSubst (spoP p)) = spoRawPS p := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change (spoF p) (bZeroSSFromSubst (spoP p) (chartX k)) = spoRawPS p (chartX k)
  rw [ssFromSubst_comp_X, ← spoF_subst p k,
    show (fun j => spoF p (ssX j)) = spoFVals p from funext (spoF_X p)]

/-- **Raw compatibility of `G_p`**: `G_p ∘ (S → U_S)` is the raw overlap map `S → U_P[1/h]`. -/
theorem spoG_fromSubst (p : BZeroSPPiece) :
    (spoG p).comp (bZeroSpFromSubst (spoS p)) = spoRawSP p := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change (spoG p) (bZeroSpFromSubst (spoS p) (chartX k)) = spoRawSP p (chartX k)
  rw [bZeroSpFromSubst_X, ← spoG_subst p k]
  change spLift _ _ _ (Ideal.Quotient.mk _ _) = _
  rw [spLift_mk]

end
end E11Paper1.Chart4

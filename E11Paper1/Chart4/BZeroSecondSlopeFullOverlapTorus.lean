module

public import E11Paper1.Chart4.BZeroSecondSlopeResolutionGate
public import E11Paper1.KEmbeddingGlueData

@[expose] public section

/-!
# BZERO-SECONDSLOPE-FULL-OVERLAP-COMPARISON, part 1: the common torus ring and chart embeddings

This file works on the FOUR EXISTING actual charts `U1, U2, U3, U4` of the second-slope
quadratic chart (`BZeroSSChartRing`, unchanged: `x0 = y0`, `h = y4`, the literal first relation
`B(x0, h·b, a, c) - x0·h`), with the conventions of `bZeroSSToric` (verified in the source):

* `U1 (a,b,q)`: `c = -a b q²`, `s = a b q`;
* `U2 (a,p,c)`: `b = -a p² c`, `s = -a p c`;
* `U3 (v,p,r)`: `a = v p`, `b = r v`, `c = -p r`, `s = v p r`;
* `U4 (b,v,c)`: `a = -b v² c`, `s = -b v c`.

The common ring is the ACTUAL localization `K = U3[1/(v p r)]` of the central chart.  For the three
outer charts the embedding `φ_c : U_c → K` is NOT postulated: it is the composite of the EXISTING
reciprocal overlap isomorphism `U_c[1/·] ≃ U3[1/·]` (`bZeroSSArmOverlapEquiv`) with the
localization maps; it is injective because chart coordinates are non-zero-divisors
(`ssX_isRegular`, from the literal hypersurface relation).

On coordinates, `φ_c(y_{l+1}) = χ_c^{m_{c,l}}` for explicit characters, where the character
basis of `U2` is `(v, p, -r)` and that of `U4` is `(v, -p, r)` (the sign of `c = -p r`).  The
rays of the four cones are labelled by the six fibre components (`Eab, Eac, Ebc, Dc, Db, Da`
↔ `e1, e2, e3, (-1,1,1), (1,-1,1), (1,1,-1)`), and the image in `K` of every principal
localization `U_c[1/∏_{l ∈ L} y_{l+1}]` is the subalgebra `Λ(rays of c not indexed by L)`
(`ssSat_eq_lam`).  These are proved facts about the actual hypersurface charts, not inferred
from standalone toric monomial rings.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial CategoryTheory AlgebraicGeometry

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

/-! ## Combinatorial data: rays, duals, coordinate indices -/

/-- The ray vector of each labelled component. -/
def ssRayVec : BZeroSSComponent → Fin 3 → ℤ
  | .Eab => ![1, 0, 0]
  | .Eac => ![0, 1, 0]
  | .Ebc => ![0, 0, 1]
  | .Dc => ![-1, 1, 1]
  | .Db => ![1, -1, 1]
  | .Da => ![1, 1, -1]

/-- The ray (= labelled component) of the coordinate `y_{l+1}` of each chart; it agrees with
`bZeroSSComponentIdx` (`ssChartRay_idx`). -/
def ssChartRay : BZeroSSChart → Fin 3 → BZeroSSComponent
  | .u1 => ![.Eac, .Ebc, .Dc]
  | .u2 => ![.Eab, .Db, .Ebc]
  | .u3 => ![.Eab, .Eac, .Ebc]
  | .u4 => ![.Eab, .Da, .Eac]

/-- The dual basis: `y_{l+1} = χ_c^{ssDual c l}`. -/
def ssDual : BZeroSSChart → Fin 3 → Fin 3 → ℤ
  | .u1 => ![![1, 1, 0], ![1, 0, 1], ![-1, 0, 0]]
  | .u2 => ![![1, 1, 0], ![0, -1, 0], ![0, 1, 1]]
  | .u3 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  | .u4 => ![![1, 0, 1], ![0, 0, -1], ![0, 1, 1]]

/-- The chart coordinate index `l + 1` of the toric slot `l`. -/
def ssI (l : Fin 3) : Fin 5 := l.castSucc.succ

theorem ssI_val : ssI 0 = 1 ∧ ssI 1 = 2 ∧ ssI 2 = 3 := ⟨rfl, rfl, rfl⟩

/-- The integer pairing. -/
def ssPair (m n : Fin 3 → ℤ) : ℤ := ∑ i, m i * n i

/-- **Unimodularity / duality certificate**: `⟨m_{c,l}, n_{c,l'}⟩ = δ_{l l'}`. -/
theorem ssDual_pairing (c : BZeroSSChart) (l l' : Fin 3) :
    ssPair (ssDual c l) (ssRayVec (ssChartRay c l')) = if l = l' then 1 else 0 := by
  cases c <;> fin_cases l <;> fin_cases l' <;> rfl

/-- The ray labels agree with the component labels of the existing fibre analysis. -/
theorem ssChartRay_idx (c : BZeroSSChart) (l : Fin 3) :
    ssChartRay c l ∈ bZeroSSLabels c ∧ bZeroSSComponentIdx c (ssChartRay c l) = ssI l := by
  cases c <;> fin_cases l <;> decide

theorem ssRay_dual_comm (c : BZeroSSChart) (i j : Fin 3) :
    ∑ l, ssRayVec (ssChartRay c l) j * ssDual c l i = if i = j then 1 else 0 := by
  cases c <;> fin_cases i <;> fin_cases j <;> rfl

/-- **Dual-basis expansion**: `m = Σ_l ⟨m, n_l⟩ m_l`. -/
theorem ssDual_expansion (c : BZeroSSChart) (m : Fin 3 → ℤ) :
    ∑ l, ssPair m (ssRayVec (ssChartRay c l)) • ssDual c l = m := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ssPair, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ssRay_dual_comm]
  simp

theorem ssPair_add (m m' n : Fin 3 → ℤ) : ssPair (m + m') n = ssPair m n + ssPair m' n := by
  simp only [ssPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ssPair_smul (k : ℤ) (m n : Fin 3 → ℤ) : ssPair (k • m) n = k * ssPair m n := by
  simp only [ssPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem ssPair_sum {ι : Type} (s : Finset ι) (f : ι → Fin 3 → ℤ) (n : Fin 3 → ℤ) :
    ssPair (∑ i ∈ s, f i) n = ∑ i ∈ s, ssPair (f i) n := by
  simp only [ssPair, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ## The torus ring `K = U3[1/(v p r)]` -/

/-- `v p r ∈ U3`. -/
abbrev ssTorusElt : BZeroSSChartRing .u3 := ssX 1 * ssX 2 * ssX 3

/-- **The common torus ring** `K = U3[1/(v p r)]` (an actual localization of the central chart). -/
abbrev BZeroSSTorusRing := Localization.Away ssTorusElt

/-- The image of the coordinate `y_k` of `U3` in `K`. -/
abbrev ssK (k : Fin 5) : BZeroSSTorusRing := algebraMap (BZeroSSChartRing .u3) _ (ssX k)

theorem ssTorusElt_isRegular : IsRegular ssTorusElt :=
  ((ssX_isRegular .u3 1).mul (ssX_isRegular .u3 2)).mul (ssX_isRegular .u3 3)

/-- `U3 → K` is injective. -/
theorem ssU3ToK_injective :
    Function.Injective (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing) :=
  IsLocalization.injective _
    (Submonoid.powers_le.mpr ssTorusElt_isRegular.mem_nonZeroDivisors)

theorem ssK_isUnit (k : Fin 5) (h : (ssX k : BZeroSSChartRing .u3) ∣ ssTorusElt) :
    IsUnit (ssK k) :=
  IsLocalization.Away.isUnit_of_dvd _ h

theorem ssK1_isUnit : IsUnit (ssK 1) := ssK_isUnit 1 ⟨ssX 2 * ssX 3, by ring⟩
theorem ssK2_isUnit : IsUnit (ssK 2) := ssK_isUnit 2 ⟨ssX 1 * ssX 3, by ring⟩
theorem ssK3_isUnit : IsUnit (ssK 3) := ssK_isUnit 3 ⟨ssX 1 * ssX 2, by ring⟩

/-- The units `v, p, r` of `K`. -/
def ssU3 : Fin 3 → BZeroSSTorusRingˣ := ![ssK1_isUnit.unit, ssK2_isUnit.unit, ssK3_isUnit.unit]

/-- The signs of the character bases: `(1,1,1)`, `(1,1,-1)`, `(1,1,1)`, `(1,-1,1)`. -/
def ssEps : BZeroSSChart → Fin 3 → ℂˣ
  | .u1 => ![1, 1, 1]
  | .u2 => ![1, 1, -1]
  | .u3 => ![1, 1, 1]
  | .u4 => ![1, -1, 1]

/-- The character basis of each chart: `(v,p,r)`, `(v,p,-r)`, `(v,p,r)`, `(v,-p,r)`. -/
def ssU (c : BZeroSSChart) (i : Fin 3) : BZeroSSTorusRingˣ :=
  Units.map (algebraMap ℂ BZeroSSTorusRing).toMonoidHom (ssEps c i) * ssU3 i

/-- **The characters** of chart `c`: `χ_c^m = ∏ (ssU c i)^{m i}`. -/
def ssChi (c : BZeroSSChart) (m : Fin 3 → ℤ) : BZeroSSTorusRingˣ := ∏ i, ssU c i ^ m i

theorem ssChi_add (c : BZeroSSChart) (m m' : Fin 3 → ℤ) :
    ssChi c (m + m') = ssChi c m * ssChi c m' := by
  simp only [ssChi, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem ssChi_zero (c : BZeroSSChart) : ssChi c 0 = 1 := by simp [ssChi]

theorem ssChi_zsmul (c : BZeroSSChart) (n : ℤ) (m : Fin 3 → ℤ) :
    ssChi c (n • m) = ssChi c m ^ n := by
  simp only [ssChi, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_mul, mul_comm]

theorem ssChi_sum (c : BZeroSSChart) {ι : Type} (s : Finset ι) (f : ι → Fin 3 → ℤ) :
    ssChi c (∑ i ∈ s, f i) = ∏ i ∈ s, ssChi c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ssChi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ssChi_add, ih]

/-- The sign comparing the characters of chart `c` with those of `U3`. -/
def ssSign (c : BZeroSSChart) (m : Fin 3 → ℤ) : ℂˣ := ∏ i, ssEps c i ^ m i

theorem ssU3_eq (i : Fin 3) : ssU .u3 i = ssU3 i := by
  fin_cases i <;> simp [ssU, ssEps]

theorem ssChi_sign (c : BZeroSSChart) (m : Fin 3 → ℤ) :
    (ssChi c m : BZeroSSTorusRing) =
      algebraMap ℂ BZeroSSTorusRing (ssSign c m) * (ssChi .u3 m : BZeroSSTorusRing) := by
  have h : ssChi c m =
      Units.map (algebraMap ℂ BZeroSSTorusRing).toMonoidHom (ssSign c m) * ssChi .u3 m := by
    simp only [ssChi, ssSign, map_prod, map_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ssU3_eq, ssU, mul_zpow]
  rw [h, Units.val_mul]
  rfl

/-! ## The chart embeddings `φ_c : U_c → K` -/

/-- The inclusion `U3[1/·] → K` of the existing overlap localization of `U3`. -/
def ssArm3ToK (e : BZeroSSArm) : SSArmAway3 e →+* BZeroSSTorusRing :=
  kLoc (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing) (ssX e.slope3)
    (by cases e <;> first | exact ssK1_isUnit | exact ssK2_isUnit | exact ssK3_isUnit)

theorem ssArm3ToK_injective (e : BZeroSSArm) : Function.Injective (ssArm3ToK e) :=
  kLoc_injective _ ssU3ToK_injective _ _

theorem ssArm3ToK_algebraMap (e : BZeroSSArm) (x : BZeroSSChartRing .u3) :
    ssArm3ToK e (algebraMap _ _ x) = algebraMap _ _ x :=
  kLoc_algebraMap _ _ _ x

theorem ssArm3ToK_inv (e : BZeroSSArm) :
    ssArm3ToK e (ssLocInv .u3 e.slope3) * ssK e.slope3 = 1 := by
  show _ * algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing (ssX e.slope3) = 1
  rw [← ssArm3ToK_algebraMap e (ssX e.slope3), ← map_mul, mul_comm]
  rw [show (algebraMap _ (SSArmAway3 e) (ssX e.slope3)) = ssLocX .u3 e.slope3 e.slope3 from rfl,
    ssLoc_mul_inv, map_one]

theorem ssArm3ToK_u1 (x : BZeroSSChartRing .u3) :
    ssArm3ToK .u1 (algebraMap _ (SSAway .u3 1) x) = algebraMap _ BZeroSSTorusRing x :=
  ssArm3ToK_algebraMap .u1 x

theorem ssArm3ToK_u2 (x : BZeroSSChartRing .u3) :
    ssArm3ToK .u2 (algebraMap _ (SSAway .u3 2) x) = algebraMap _ BZeroSSTorusRing x :=
  ssArm3ToK_algebraMap .u2 x

theorem ssArm3ToK_u4 (x : BZeroSSChartRing .u3) :
    ssArm3ToK .u4 (algebraMap _ (SSAway .u3 3) x) = algebraMap _ BZeroSSTorusRing x :=
  ssArm3ToK_algebraMap .u4 x

/-- The ring map of an outer chart into `K`: through the EXISTING overlap isomorphism. -/
def ssArmToK (e : BZeroSSArm) : BZeroSSChartRing e.chart →+* BZeroSSTorusRing :=
  (ssArm3ToK e).comp ((bZeroSSArmOverlapEquiv e).toRingHom.comp (algebraMap _ (SSArmAway e)))

theorem ssArmToK_apply (e : BZeroSSArm) (x : BZeroSSChartRing e.chart) :
    ssArmToK e x = ssArm3ToK e (bZeroSSArmToU3 e x) := by
  simp only [ssArmToK, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [bZeroSSArmOverlapEquiv_algebraMap]

theorem ssArmToK_commutes (e : BZeroSSArm) (r : ℂ) :
    ssArmToK e (algebraMap ℂ _ r) = algebraMap ℂ _ r := by
  rw [ssArmToK_apply, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing .u3),
    ssArm3ToK_algebraMap]
  exact (IsScalarTower.algebraMap_apply ℂ (BZeroSSChartRing .u3) BZeroSSTorusRing r).symm

theorem ssArmToK_injective (e : BZeroSSArm) : Function.Injective (ssArmToK e) := by
  have h1 : Function.Injective (algebraMap (BZeroSSChartRing e.chart) (SSArmAway e)) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (ssX_isRegular e.chart e.slope).mem_nonZeroDivisors)
  exact (ssArm3ToK_injective e).comp ((bZeroSSArmOverlapEquiv e).injective.comp h1)

/-- The outer-chart embedding as a `ℂ`-algebra map. -/
def ssArmToKₐ (e : BZeroSSArm) : BZeroSSChartRing e.chart →ₐ[ℂ] BZeroSSTorusRing :=
  { ssArmToK e with commutes' := ssArmToK_commutes e }

/-- **The chart embeddings** `φ_c : U_c → K`. -/
def ssPhi : (c : BZeroSSChart) → BZeroSSChartRing c →ₐ[ℂ] BZeroSSTorusRing
  | .u1 => ssArmToKₐ .u1
  | .u2 => ssArmToKₐ .u2
  | .u3 => IsScalarTower.toAlgHom ℂ (BZeroSSChartRing .u3) BZeroSSTorusRing
  | .u4 => ssArmToKₐ .u4

/-- **Each chart embedding is injective.** -/
theorem ssPhi_injective (c : BZeroSSChart) : Function.Injective (ssPhi c) := by
  cases c
  · exact ssArmToK_injective .u1
  · exact ssArmToK_injective .u2
  · exact ssU3ToK_injective
  · exact ssArmToK_injective .u4

/-- The values of the chart coordinates in `K`. -/
def ssVals (c : BZeroSSChart) : Fin 5 → BZeroSSTorusRing :=
  ![ssK 0, ssChi c (ssDual c 0), ssChi c (ssDual c 1), ssChi c (ssDual c 2), ssK 4]

theorem ssVals_I (c : BZeroSSChart) (l : Fin 3) : ssVals c (ssI l) = ssChi c (ssDual c l) := by
  fin_cases l <;> rfl

theorem ssU3_val (i : Fin 3) : (ssU3 i : BZeroSSTorusRing) = ssK (ssI i) := by
  fin_cases i <;> rfl

theorem ssK_inv_val (k : Fin 5) (hk : IsUnit (ssK k)) :
    ((hk.unit⁻¹ : BZeroSSTorusRingˣ) : BZeroSSTorusRing) * ssK k = 1 := hk.val_inv_mul

/-- **The coordinate values of `φ_c`**: `φ_c(y_{l+1}) = χ_c^{m_{c,l}}`, `φ_c(x0) = x0`,
`φ_c(h) = h`. -/
theorem ssPhi_X (c : BZeroSSChart) (k : Fin 5) : ssPhi c (ssX k) = ssVals c k := by
  have hinv : ∀ e : BZeroSSArm, ∀ hu : IsUnit (ssK e.slope3),
      ssArm3ToK e (ssLocInv .u3 e.slope3) = ((hu.unit⁻¹ : BZeroSSTorusRingˣ) : _) := by
    intro e hu
    have h1 := ssArm3ToK_inv e
    have h2 := hu.mul_val_inv
    calc ssArm3ToK e (ssLocInv .u3 e.slope3)
        = ssArm3ToK e (ssLocInv .u3 e.slope3) * (ssK e.slope3 *
            ((hu.unit⁻¹ : BZeroSSTorusRingˣ) : _)) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  cases c
  · change ssArmToK .u1 (ssX k) = _
    rw [ssArmToK_apply, bZeroSSArmToU3_X]
    fin_cases k
    · show ssArm3ToK .u1 (ssLocX .u3 1 0) = _
      rw [ssArm3ToK_u1]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u1 (ssLocX .u3 1 1 * ssLocX .u3 1 2) = _
      rw [map_mul, ssArm3ToK_u1, ssArm3ToK_u1]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u1 (ssLocX .u3 1 3 * ssLocX .u3 1 1) = _
      rw [map_mul, ssArm3ToK_u1, ssArm3ToK_u1]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
      ring
    · show ssArm3ToK .u1 (ssLocInv .u3 1) = _
      rw [hinv .u1 ssK1_isUnit]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u1 (ssLocX .u3 1 4) = _
      rw [ssArm3ToK_u1]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
  · change ssArmToK .u2 (ssX k) = _
    rw [ssArmToK_apply, bZeroSSArmToU3_X]
    fin_cases k
    · show ssArm3ToK .u2 (ssLocX .u3 2 0) = _
      rw [ssArm3ToK_u2]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u2 (ssLocX .u3 2 1 * ssLocX .u3 2 2) = _
      rw [map_mul, ssArm3ToK_u2, ssArm3ToK_u2]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u2 (ssLocInv .u3 2) = _
      rw [hinv .u2 ssK2_isUnit]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u2 (-(ssLocX .u3 2 2 * ssLocX .u3 2 3)) = _
      rw [map_neg, map_mul, ssArm3ToK_u2, ssArm3ToK_u2]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u2 (ssLocX .u3 2 4) = _
      rw [ssArm3ToK_u2]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
  · fin_cases k <;> simp [ssPhi, ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
  · change ssArmToK .u4 (ssX k) = _
    rw [ssArmToK_apply, bZeroSSArmToU3_X]
    fin_cases k
    · show ssArm3ToK .u4 (ssLocX .u3 3 0) = _
      rw [ssArm3ToK_u4]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u4 (ssLocX .u3 3 3 * ssLocX .u3 3 1) = _
      rw [map_mul, ssArm3ToK_u4, ssArm3ToK_u4]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
      ring
    · show ssArm3ToK .u4 (ssLocInv .u3 3) = _
      rw [hinv .u4 ssK3_isUnit]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u4 (-(ssLocX .u3 3 2 * ssLocX .u3 3 3)) = _
      rw [map_neg, map_mul, ssArm3ToK_u4, ssArm3ToK_u4]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]
    · show ssArm3ToK .u4 (ssLocX .u3 3 4) = _
      rw [ssArm3ToK_u4]
      simp [ssVals, ssChi, ssDual, ssU, ssEps, ssU3, Fin.prod_univ_three]

theorem ssPhi_mk (c : BZeroSSChart) (p : HypAmbient) :
    ssPhi c (Ideal.Quotient.mk _ p) = aeval (ssVals c) p := by
  have : (ssPhi c).comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {bZeroSSRelation c})) =
      aeval (ssVals c) := by
    apply MvPolynomial.algHom_ext; intro k
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X]
    exact ssPhi_X c k
  exact congrArg (fun f => f p) this

/-- **Compatibility with the actual chart maps from `S`**: `φ_c ∘ (S → U_c)` is independent of
`c` (it is `S → U3 → K`). -/
theorem ssPhi_comp_fromSubst (c : BZeroSSChart) :
    (ssPhi c).toRingHom.comp (bZeroSSFromSubst c).toRingHom =
      (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing).comp
        (bZeroSSFromSubst .u3).toRingHom := by
  have harm : ∀ e : BZeroSSArm, (ssArmToK e).comp (bZeroSSFromSubst e.chart).toRingHom =
      (algebraMap (BZeroSSChartRing .u3) BZeroSSTorusRing).comp
        (bZeroSSFromSubst .u3).toRingHom := by
    intro e
    refine RingHom.ext fun x => ?_
    simp only [ssArmToK, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have h := congrArg (fun f => f x) (bZeroSSArm_compat e)
    simp only [RingHom.comp_apply] at h
    rw [h]
    change ssArm3ToK e (bZeroSSArmOverlapEquiv e (bZeroSSU3ToArm e (bZeroSSFromSubst .u3 x))) =
      algebraMap _ _ (bZeroSSFromSubst .u3 x)
    rw [← bZeroSSArmOverlapEquiv_symm_algebraMap, RingEquiv.apply_symm_apply,
      ssArm3ToK_algebraMap]
  cases c
  · exact harm .u1
  · exact harm .u2
  · rfl
  · exact harm .u4

/-! ## Images of principal localizations: the subalgebras `Λ(T)` -/

/-- The subalgebra of `K` generated by `x0`, `h` and the characters non-negative on the rays
`T`. -/
def ssLam (T : Finset BZeroSSComponent) : Subalgebra ℂ BZeroSSTorusRing :=
  Algebra.adjoin ℂ (insert (ssK 0) (insert (ssK 4)
    {z | ∃ m : Fin 3 → ℤ, (∀ r ∈ T, 0 ≤ ssPair m (ssRayVec r)) ∧
      z = (ssChi .u3 m : BZeroSSTorusRing)}))

theorem ssChi_mem_lam (c : BZeroSSChart) (T : Finset BZeroSSComponent) (m : Fin 3 → ℤ)
    (hm : ∀ r ∈ T, 0 ≤ ssPair m (ssRayVec r)) : (ssChi c m : BZeroSSTorusRing) ∈ ssLam T := by
  rw [ssChi_sign]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩)))

/-- The saturation as a subalgebra. -/
def ssSatSub {A : Type} [CommRing A] [Algebra ℂ A] (φ : A →ₐ[ℂ] BZeroSSTorusRing) (h : A) :
    Subalgebra ℂ BZeroSSTorusRing where
  carrier := kSat φ.toRingHom h
  mul_mem' := by
    rintro z w ⟨n, a, ha⟩ ⟨m, b, hb⟩
    exact ⟨n + m, a * b, by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul] at ha hb ⊢
      rw [ha, hb]; ring⟩
  add_mem' := by
    rintro z w ⟨n, a, ha⟩ ⟨m, b, hb⟩
    exact ⟨n + m, a * h ^ m + b * h ^ n, by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_pow] at ha hb ⊢
      rw [ha, hb]; ring⟩
  algebraMap_mem' r := ⟨0, algebraMap ℂ A r, by simp⟩

/-- The monomial `y₁^{e₀} y₂^{e₁} y₃^{e₂}`. -/
def ssMon (e : Fin 3 → ℕ) : HypAmbient := ∏ l : Fin 3, X (ssI l) ^ e l

theorem ssPhi_mon (c : BZeroSSChart) (e : Fin 3 → ℕ) :
    ssPhi c (Ideal.Quotient.mk _ (ssMon e)) =
      (ssChi c (∑ l, (e l : ℤ) • ssDual c l) : BZeroSSTorusRing) := by
  rw [ssPhi_mk, ssMon, map_prod, ssChi_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, aeval_X, ssVals_I, ssChi_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The product of the chart coordinates indexed by `L`. -/
def ssH (c : BZeroSSChart) (L : Finset (Fin 3)) : BZeroSSChartRing c := ∏ l ∈ L, ssX (ssI l)

theorem ssPhi_ssH (c : BZeroSSChart) (L : Finset (Fin 3)) :
    ssPhi c (ssH c L) = (ssChi c (∑ l ∈ L, ssDual c l) : BZeroSSTorusRing) := by
  rw [ssH, map_prod, ssChi_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [ssPhi_X, ssVals_I]

theorem ssPhi_ssH_isUnit (c : BZeroSSChart) (L : Finset (Fin 3)) :
    IsUnit ((ssPhi c).toRingHom (ssH c L)) := by
  change IsUnit (ssPhi c (ssH c L))
  rw [ssPhi_ssH]; exact Units.isUnit _

/-- The rays of `c` not indexed by `L`. -/
def ssRaysOff (c : BZeroSSChart) (L : Finset (Fin 3)) : Finset BZeroSSComponent :=
  (Finset.univ.filter fun l => l ∉ L).image (ssChartRay c)

theorem ssPhi_mem_lam (c : BZeroSSChart) (L : Finset (Fin 3)) (a : BZeroSSChartRing c) :
    ssPhi c a ∈ ssLam (ssRaysOff c L) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ssPhi_mk]
  have hp : aeval (ssVals c) p ∈ Algebra.adjoin ℂ (Set.range (ssVals c)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  refine Algebra.adjoin_le ?_ hp
  rintro _ ⟨k, rfl⟩
  have hchi : ∀ l : Fin 3,
      (ssChi c (ssDual c l) : BZeroSSTorusRing) ∈ ssLam (ssRaysOff c L) := by
    intro l
    refine ssChi_mem_lam c _ _ ?_
    intro r hr
    simp only [ssRaysOff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨l', -, rfl⟩ := hr
    rw [ssDual_pairing]; split_ifs <;> norm_num
  fin_cases k
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · exact hchi 0
  · exact hchi 1
  · exact hchi 2
  · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem ssChi_mem_sat (c : BZeroSSChart) (L : Finset (Fin 3)) (m : Fin 3 → ℤ)
    (hm : ∀ l, l ∉ L → 0 ≤ ssPair m (ssRayVec (ssChartRay c l))) :
    (ssChi c m : BZeroSSTorusRing) ∈ ssSatSub (ssPhi c) (ssH c L) := by
  set cl : Fin 3 → ℤ := fun l => ssPair m (ssRayVec (ssChartRay c l))
  set n : ℕ := ∑ l, (cl l).natAbs
  have hn : ∀ l, -cl l ≤ n := by
    intro l
    have h1 : ((cl l).natAbs : ℤ) ≤ n := by
      exact_mod_cast Finset.single_le_sum (f := fun l => (cl l).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : -cl l ≤ ((cl l).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs _
    exact h2.trans h1
  set e : Fin 3 → ℤ := fun l => cl l + if l ∈ L then (n : ℤ) else 0
  have he : ∀ l, 0 ≤ e l := by
    intro l
    by_cases hl : l ∈ L
    · simp only [e, if_pos hl]; linarith [hn l]
    · simp only [e, if_neg hl, add_zero]
      exact hm l hl
  refine ⟨n, Ideal.Quotient.mk _ (ssMon fun l => (e l).toNat), ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [ssPhi_mon, ssPhi_ssH, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast, ← ssChi_zsmul, ← ssChi_add]
  congr 2
  simp_rw [Int.toNat_of_nonneg (he _)]
  conv_rhs => rw [← ssDual_expansion c m]
  have hL : ∑ x ∈ L, (n : ℤ) • ssDual c x =
      ∑ x, (if x ∈ L then (n : ℤ) else 0) • ssDual c x := by
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.smul_sum, hL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [e, cl, add_smul]
  rw [add_comm]

/-- **The image of `U_c[1/∏_{l∈L} y_{l+1}]` in `K` is `Λ(rays of c not indexed by L)`.** -/
theorem ssSat_eq_lam (c : BZeroSSChart) (L : Finset (Fin 3)) :
    kSat (ssPhi c).toRingHom (ssH c L) = (ssLam (ssRaysOff c L) : Set BZeroSSTorusRing) := by
  apply Set.Subset.antisymm
  · rintro z ⟨n, a, ha⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at ha
    rw [ssPhi_ssH] at ha
    have hz : z = ssPhi c a *
        (ssChi c (-(n : ℤ) • ∑ l ∈ L, ssDual c l) : BZeroSSTorusRing) := by
      rw [ha, ssChi_zsmul, mul_comm, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one, one_mul]
    rw [hz]
    refine Subalgebra.mul_mem _ (ssPhi_mem_lam c L a) (ssChi_mem_lam _ _ _ ?_)
    intro r hr
    simp only [ssRaysOff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨l', hl', rfl⟩ := hr
    rw [ssPair_smul, ssPair_sum]
    have : ∑ i ∈ L, ssPair (ssDual c i) (ssRayVec (ssChartRay c l')) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ssDual_pairing, if_neg (fun h : i = l' => hl' (h ▸ hi))]
    rw [this, mul_zero]
  · intro z hz
    have hle : ssLam (ssRaysOff c L) ≤ ssSatSub (ssPhi c) (ssH c L) := by
      refine Algebra.adjoin_le ?_
      rintro z (rfl | rfl | ⟨m, hm, rfl⟩)
      · exact ⟨0, ssX 0, by simp [ssPhi_X, ssVals]⟩
      · exact ⟨0, ssX 4, by simp [ssPhi_X, ssVals]⟩
      · have hmc : ∀ l, l ∉ L → 0 ≤ ssPair m (ssRayVec (ssChartRay c l)) := by
          intro l hl
          exact hm _ (Finset.mem_image.mpr ⟨l, by simp [hl], rfl⟩)
        have h1 := ssChi_mem_sat c L m hmc
        have h2 : (ssChi .u3 m : BZeroSSTorusRing) =
            algebraMap ℂ BZeroSSTorusRing ((ssSign c m)⁻¹ : ℂˣ) * ssChi c m := by
          rw [ssChi_sign c m, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            map_one, one_mul]
        change (ssChi .u3 m : BZeroSSTorusRing) ∈ ssSatSub (ssPhi c) (ssH c L)
        rw [h2]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h1
    exact hle hz

end
end E11Paper1.Chart4

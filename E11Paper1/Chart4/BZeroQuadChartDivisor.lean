module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Quadratic
public import E11Paper1.Chart4.SparseToricHypersurfaceSNC
public import E11Paper1.QuadraticRootDivisor

@[expose] public section

/-!
# The literal root divisor `s = 0` on the actual quadratic charts `S, P, R`

For the three charts `c = sparse, secondSlope, thirdSlope` of `BZeroChart1QuadraticFamily` the raw
chart ring `A_c = ℂ[x0,…,x5] ⧸ (r₁, m + x4)` is identified (by eliminating the ORIGINAL parameter
`t = x4 = -m`) with an actual hypersurface `ℂ[y0,…,y4] ⧸ (F_c)`, `F_c` the literal first relation
(exact polynomial `B`, all spectator variables and signs).  Using explicit non-degeneracy
certificates we prove, on the WHOLE unlocalized charts:

* `t` is a non-zero-divisor of `A_c` and `(t)` is radical (the literal `t = 0` fibre is reduced);
* hence in the actual quadratic chart ring `A_c[s]/(s² - t)` the root `s` is a non-zero-divisor
  and `(s)` is radical.

No `B = 0` equation, no inversion of `B`, no domain or normality hypothesis is used.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-! ## Generic elimination of the original parameter `x4` -/

/-- The coordinates `0,1,2,3,5` of `ℂ[x0,…,x5]` (all but the ORIGINAL parameter `t = x4`). -/
abbrev elimIdx : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]

/-- The values of `x0,…,x5` on the hypersurface `ℂ[y] ⧸ (F)`: `t = x4 ↦ -M`. -/
def elimVals (F M : HypAmbient) : Fin 6 → HypChartRing F :=
  ![hypX 0, hypX 1, hypX 2, hypX 3, -Ideal.Quotient.mk _ M, hypX 4]

theorem elimVals_comp (F M : HypAmbient) : elimVals F M ∘ elimIdx = fun j => hypX j := by
  funext j; fin_cases j <;> rfl

theorem hyp_aeval_hypX (F p : HypAmbient) :
    aeval (fun j => (hypX j : HypChartRing F)) p = Ideal.Quotient.mk _ p := by
  change aeval (fun j => Ideal.Quotient.mkₐ ℂ (Ideal.span {F}) (X j)) p = _
  rw [← MvPolynomial.comp_aeval_apply, aeval_X_left_apply]
  rfl

theorem chart_aeval_chartX (rels : Fin 2 → BZeroIncidenceAmbient) (p : BZeroIncidenceAmbient) :
    aeval (fun k => (chartX k : BZeroRawChartRing rels)) p = Ideal.Quotient.mk _ p := by
  change aeval (fun k => Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range rels)) (X k)) p = _
  rw [← MvPolynomial.comp_aeval_apply, aeval_X_left_apply]
  rfl

section elim
variable (rels : Fin 2 → BZeroIncidenceAmbient) (F M : HypAmbient)

/-- `A_c → ℂ[y] ⧸ (F)`. -/
def elimForward (h0 : rels 0 = rename elimIdx F) (h1 : rels 1 = rename elimIdx M + X 4) :
    BZeroRawChartRing rels →ₐ[ℂ] HypChartRing F :=
  chartQuotLift rels (elimVals F M) (by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [h0, aeval_rename, elimVals_comp, hyp_aeval_hypX, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · simp only [Fin.mk_one, Fin.isValue]
      rw [h1, map_add, aeval_rename, elimVals_comp, hyp_aeval_hypX, aeval_X]
      simp [elimVals])

/-- `ℂ[y] ⧸ (F) → A_c`. -/
def elimBackward (h0 : rels 0 = rename elimIdx F) : HypChartRing F →ₐ[ℂ] BZeroRawChartRing rels :=
  Ideal.Quotient.liftₐ _ (aeval (fun j => (chartX (elimIdx j) : BZeroRawChartRing rels))) (by
    intro a ha
    have hle : Ideal.span {F} ≤ RingHom.ker (aeval (fun j => (chartX (elimIdx j) :
        BZeroRawChartRing rels))).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change aeval (fun j => (chartX (elimIdx j) : BZeroRawChartRing rels)) F = 0
      have := chart_aeval_chartX rels (rename elimIdx F)
      rw [aeval_rename] at this
      rw [show (fun j => (chartX (elimIdx j) : BZeroRawChartRing rels)) =
        (fun k => (chartX k : BZeroRawChartRing rels)) ∘ elimIdx from rfl, this, ← h0,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨0, rfl⟩
    exact hle ha)

theorem elimBackward_hypX (h0 : rels 0 = rename elimIdx F) (j : Fin 5) :
    elimBackward rels F h0 (hypX j) = chartX (elimIdx j) := by
  change aeval (fun j => (chartX (elimIdx j) : BZeroRawChartRing rels)) (X j) = _
  exact aeval_X _ _

theorem elimBackward_mk (h0 : rels 0 = rename elimIdx F) (p : HypAmbient) :
    elimBackward rels F h0 (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (rename elimIdx p) := by
  change aeval (fun j => (chartX (elimIdx j) : BZeroRawChartRing rels)) p = _
  rw [← chart_aeval_chartX rels (rename elimIdx p), aeval_rename]
  rfl

theorem elimForward_chartX (h0 : rels 0 = rename elimIdx F)
    (h1 : rels 1 = rename elimIdx M + X 4) (k : Fin 6) :
    elimForward rels F M h0 h1 (chartX k) = elimVals F M k := by
  change aeval (elimVals F M) (X k) = _
  exact aeval_X _ _

/-- **The elimination isomorphism** `A_c ≃ ℂ[y] ⧸ (F)` (the ORIGINAL `t` becomes `-M`). -/
def elimEquiv (h0 : rels 0 = rename elimIdx F) (h1 : rels 1 = rename elimIdx M + X 4) :
    BZeroRawChartRing rels ≃ₐ[ℂ] HypChartRing F :=
  AlgEquiv.ofAlgHom (elimForward rels F M h0 h1) (elimBackward rels F h0)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_id,
        id_eq]
      rw [elimBackward_hypX rels F h0]
      change elimForward rels F M h0 h1 (chartX (elimIdx j)) = hypX j
      rw [elimForward_chartX rels F M h0 h1]
      exact congrFun (elimVals_comp F M) j)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_id,
        id_eq]
      change elimBackward rels F h0 (elimForward rels F M h0 h1 (chartX k)) = chartX k
      rw [elimForward_chartX rels F M h0 h1]
      fin_cases k
      · exact elimBackward_hypX rels F h0 0
      · exact elimBackward_hypX rels F h0 1
      · exact elimBackward_hypX rels F h0 2
      · exact elimBackward_hypX rels F h0 3
      · simp only [elimVals, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, map_neg]
        rw [elimBackward_mk rels F h0, eq_comm, ← sub_eq_zero, sub_neg_eq_add, ← map_add, add_comm,
          ← h1, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨1, rfl⟩
      · exact elimBackward_hypX rels F h0 4)

theorem elimEquiv_t (h0 : rels 0 = rename elimIdx F) (h1 : rels 1 = rename elimIdx M + X 4) :
    elimEquiv rels F M h0 h1 (chartX 4) = -Ideal.Quotient.mk _ M := by
  change elimForward rels F M h0 h1 (chartX 4) = _
  rw [elimForward_chartX rels F M h0 h1]; rfl

end elim

end
end E11Paper1.Chart4

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

/-- The literal sparse polynomial `B` in explicit form, in the ambient `ℂ[x0,…,x5]`. -/
theorem bZeroIncidenceAmbientSparse_explicit' :
    bZeroIncidenceAmbientSparse = X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 +
      X 0 ^ 4 * X 3 ^ 4 := by
  rw [bZeroIncidenceAmbientSparse, bZeroIncidenceSparse_explicit]
  simp [bZeroIncidenceAmbientCoordinates]

/-- `F_S = y0 - B(y0,y1,y2,y3) y4` (the sparse chart, `y4 = k = x5`). -/
def quadFS : HypAmbient :=
  X 0 - (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + X 2 ^ 4 + X 0 ^ 4 * X 3 ^ 4) * X 4
def quadMS : HypAmbient := X 4 * X 1 * X 2 * X 3

theorem quadFS_rel0 : bZeroChart1ChartRels .sparse 0 = rename elimIdx quadFS := by
  simp [bZeroChart1ChartRels, bZeroIncidenceRelations, bZeroIncidenceAmbientSparse_explicit', quadFS]

theorem quadFS_rel1 : bZeroChart1ChartRels .sparse 1 = rename elimIdx quadMS + X 4 := by
  simp [bZeroChart1ChartRels, bZeroIncidenceRelations, quadMS]

def quadFP : HypAmbient :=
  (X 3 ^ 2 + X 0 ^ 4 * (X 4 * X 1) ^ 4 + (X 4 * X 1) ^ 4 + 1 + X 2 ^ 4 +
    X 0 ^ 4 * X 3 ^ 4) - X 0 * X 4
def quadMP : HypAmbient := X 1 * X 2 * X 3

theorem quadFP_rel0 : bZeroChart1ChartRels .secondSlope 0 = rename elimIdx quadFP := by
  simp [bZeroChart1ChartRels, bZeroSecondRelations, bZeroIncidenceAmbientSparse_explicit', quadFP,
    BZeroSaturationTask.substVar, Function.update]

theorem quadFP_rel1 : bZeroChart1ChartRels .secondSlope 1 = rename elimIdx quadMP + X 4 := by
  simp [bZeroChart1ChartRels, bZeroSecondRelations, quadMP]

def quadFR : HypAmbient :=
  (X 3 ^ 2 + X 0 ^ 4 * X 1 ^ 4 + X 1 ^ 4 + 1 + (X 4 * X 2) ^ 4 +
    X 0 ^ 4 * X 3 ^ 4) - X 0 * X 1 * X 4
def quadMR : HypAmbient := X 2 * X 3

theorem quadFR_rel0 : bZeroChart1ChartRels .thirdSlope 0 = rename elimIdx quadFR := by
  simp [bZeroChart1ChartRels, bZeroThirdRelations, bZeroIncidenceAmbientSparse_explicit', quadFR,
    BZeroSaturationTask.substVar, Function.update]

theorem quadFR_rel1 : bZeroChart1ChartRels .thirdSlope 1 = rename elimIdx quadMR + X 4 := by
  simp [bZeroChart1ChartRels, bZeroThirdRelations, quadMR]

/-! ## Non-degeneracy certificates for the three literal first relations -/

/-- A weighted Euler identity `8 = 8F + Σ cᵢ yᵢ∂ᵢF` implies logarithmic non-degeneracy. -/
theorem hypLogNondeg_of_weights (F : HypAmbient) (c0 c1 c2 c3 c4 : ℤ)
    (h : (8 : HypAmbient) = 8 * F + (c0 : HypAmbient) * (X 0 * pderiv 0 F) +
      (c1 : HypAmbient) * (X 1 * pderiv 1 F) + (c2 : HypAmbient) * (X 2 * pderiv 2 F) +
      (c3 : HypAmbient) * (X 3 * pderiv 3 F) + (c4 : HypAmbient) * (X 4 * pderiv 4 F)) :
    HypLogNondeg F := by
  intro D _ _ _ u hF h0 h4 hj
  have e := congrArg (aeval u) h
  simp only [map_add, map_mul, map_ofNat, map_intCast, aeval_X] at e
  have h1 := hj 1 (by decide) (by decide)
  have h2 := hj 2 (by decide) (by decide)
  have h3 := hj 3 (by decide) (by decide)
  exact domain_eight_ne_zero (D := D) (by
    linear_combination e + 8 * hF + (c0 : D) * u 0 * h0 + (c1 : D) * h1 + (c2 : D) * h2 +
      (c3 : D) * h3 + (c4 : D) * u 4 * h4)

theorem quadFS_certificate :
    (1 : HypAmbient) = 1 * pderiv 0 quadFS + 0 * (X 1 * pderiv 1 quadFS) +
      0 * (X 2 * pderiv 2 quadFS) + 0 * (X 3 * pderiv 3 quadFS) +
      (-(4 * X 0 ^ 2 * (X 1 ^ 4 + X 3 ^ 4) * X 4)) * (X 4 * pderiv 4 quadFS) +
      (4 * X 0 ^ 2 * (X 1 ^ 4 + X 3 ^ 4) * X 4) * quadFS := by
  simp only [quadFS, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFS_logNondeg : SpLogNondeg quadFS :=
  spLogNondeg_of_certificate _ _ _ _ _ _ _ quadFS_certificate

theorem quadFS_pderiv0_constantCoeff : constantCoeff (pderiv 0 quadFS) = 1 := by
  simp only [quadFS, map_add, map_sub, map_mul, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp

theorem quadFP_identity :
    (8 : HypAmbient) + 8 * X 0 ^ 4 * (X 4 * X 1) ^ 4 = 8 * quadFP + ((8 : ℤ) : HypAmbient) * (X 1 * pderiv 1 quadFP) +
      ((-2 : ℤ) : HypAmbient) * (X 2 * pderiv 2 quadFP) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 quadFP) +
      2 * (X 0 * pderiv 0 quadFP) - 10 * (X 4 * pderiv 4 quadFP) := by
  simp only [quadFP, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFP_identity' :
    (8 : HypAmbient) - 8 * (X 4 * X 1) ^ 4 = 8 * quadFP + ((6 : ℤ) : HypAmbient) * (X 1 * pderiv 1 quadFP) +
      ((-2 : ℤ) : HypAmbient) * (X 2 * pderiv 2 quadFP) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 quadFP) +
      2 * (X 0 * pderiv 0 quadFP) - 10 * (X 4 * pderiv 4 quadFP) := by
  simp only [quadFP, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFP_d4 : pderiv 4 quadFP = 4 * (X 0 ^ 4 + 1) * (X 4 ^ 3 * X 1 ^ 4) - X 0 := by
  simp only [quadFP, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFP_logNondeg : HypLogNondeg quadFP :=
  hypLogNondeg_of_two_identities _ _ _ _ _ _ _ _ _ quadFP_identity quadFP_identity' quadFP_d4

theorem quadFP_constantCoeff : constantCoeff quadFP = 1 := by
  simp [quadFP]

theorem quadFR_identity :
    (8 : HypAmbient) + 8 * (X 0 ^ 4 * X 1 ^ 4) = 8 * quadFR + ((2 : ℤ) : HypAmbient) * (X 0 * pderiv 0 quadFR) +
      ((-2 : ℤ) : HypAmbient) * (X 1 * pderiv 1 quadFR) +
      ((6 : ℤ) : HypAmbient) * (X 2 * pderiv 2 quadFR) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 quadFR) +
      ((-8 : ℤ) : HypAmbient) * (X 4 * pderiv 4 quadFR) := by
  simp only [quadFR, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFR_identity' :
    (8 : HypAmbient) - 8 * X 1 ^ 4 = 8 * quadFR + ((2 : ℤ) : HypAmbient) * (X 0 * pderiv 0 quadFR) +
      ((-4 : ℤ) : HypAmbient) * (X 1 * pderiv 1 quadFR) +
      ((4 : ℤ) : HypAmbient) * (X 2 * pderiv 2 quadFR) +
      ((-4 : ℤ) : HypAmbient) * (X 3 * pderiv 3 quadFR) +
      ((-6 : ℤ) : HypAmbient) * (X 4 * pderiv 4 quadFR) := by
  simp only [quadFR, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFR_d2 : X 2 * pderiv 2 quadFR = 4 * (X 4 ^ 4 * X 2 ^ 4) := by
  simp only [quadFR, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

theorem quadFR_d4 : pderiv 4 quadFR = 4 * (X 4 ^ 3 * X 2 ^ 4) - X 0 * X 1 := by
  simp only [quadFR, map_add, map_sub, Derivation.leibniz,
    Derivation.leibniz_pow, pderiv_X, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
    Pi.single_apply]
  simp
  ring

/-- Log non-degeneracy of the chart-4 third-slope relation (two Euler identities plus the
`y2`- and `y4`-derivatives; the chart-4 `B` is not weighted-homogeneous). -/
theorem quadFR_logNondeg : HypLogNondeg quadFR := by
  intro D _ _ _ u hF h0 h4 hj
  have e := congrArg (aeval u) quadFR_identity
  have e' := congrArg (aeval u) quadFR_identity'
  have e2 := congrArg (aeval u) quadFR_d2
  have e4 := congrArg (aeval u) quadFR_d4
  simp only [map_add, map_sub, map_mul, map_ofNat, map_intCast, aeval_X, map_pow] at e e' e2 e4
  have h1 := hj 1 (by decide) (by decide)
  have h2 := hj 2 (by decide) (by decide)
  have h3 := hj 3 (by decide) (by decide)
  have hA : (8 : D) * (1 + u 0 ^ 4 * u 1 ^ 4) = 0 := by
    linear_combination e + 8 * hF + (2 : D) * u 0 * h0 + (-2 : D) * h1 + (6 : D) * h2 +
      (-4 : D) * h3 + (-8 : D) * u 4 * h4
  have hA' : 1 + u 0 ^ 4 * u 1 ^ 4 = 0 := (mul_eq_zero.mp hA).resolve_left domain_eight_ne_zero
  have hC : (4 : D) * (u 4 * u 2) ^ 4 = 0 := by linear_combination -e2 + h2
  have hC' : u 4 * u 2 = 0 :=
    pow_eq_zero_iff (n := 4) (by norm_num) |>.mp
      ((mul_eq_zero.mp hC).resolve_left (by
        have : (8 : D) ≠ 0 := domain_eight_ne_zero
        intro h4z; apply this; linear_combination 2 * h4z))
  have hD : u 0 * u 1 = 0 := by
    linear_combination -h4 + e4 + 4 * (u 4 * u 2) ^ 2 * u 2 * hC'
  have : (1 : D) = 0 := by
    linear_combination hA' - (u 0 * u 1) ^ 3 * hD
  exact one_ne_zero this

theorem quadFR_constantCoeff : constantCoeff quadFR = 1 := by
  simp [quadFR]

/-! ## Transport along ring isomorphisms -/

theorem isRegular_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) {a : A}
    (h : IsRegular (e a)) : IsRegular a := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  simp only at hxy
  apply e.injective
  exact h.left (by simp only [← map_mul, hxy])

theorem span_isRadical_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) {a : A}
    (h : (Ideal.span {e a}).IsRadical) : (Ideal.span {a}).IsRadical := by
  intro x ⟨n, hn⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
  have hx : e x ∈ Ideal.span {e a} := h ⟨n, Ideal.mem_span_singleton'.mpr
    ⟨e c, by rw [← map_mul, hc, map_pow]⟩⟩
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hx
  refine Ideal.mem_span_singleton'.mpr ⟨e.symm d, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, hd]

theorem hyp_isRegular_hypX (F : HypAmbient) (h1 : constantCoeff F = 1) (a : Fin 5) :
    IsRegular (hypX a : HypChartRing F) := by
  apply isLeftRegular_iff_isRegular.mp
  intro y z hyz
  have h := hyp_nzd_quot F h1 a ∅ (by simp) (y - z) (by
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Submodule.mem_bot]
    rw [mul_sub]; exact sub_eq_zero.mpr hyz)
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

/-! ## The literal `t = 0` fibre of the three raw charts -/

set_option backward.isDefEq.respectTransparency false in
/-- The three charts carrying a literal toric parameter `t = ± monomial`. -/
inductive BZeroQuadDivChart
  | sparse
  | secondSlope
  | thirdSlope
  deriving DecidableEq, Fintype

/-- The corresponding actual chart of `BZeroChart1QuadraticFamily`. -/
def BZeroQuadDivChart.chart : BZeroQuadDivChart → BZeroChart1Chart
  | .sparse => .sparse
  | .secondSlope => .secondSlope
  | .thirdSlope => .thirdSlope

/-- The literal first relation after eliminating `t`. -/
def quadDivF : BZeroQuadDivChart → HypAmbient
  | .sparse => quadFS
  | .secondSlope => quadFP
  | .thirdSlope => quadFR

/-- The literal monomial `-t`. -/
def quadDivM : BZeroQuadDivChart → HypAmbient
  | .sparse => quadMS
  | .secondSlope => quadMP
  | .thirdSlope => quadMR

theorem quadDiv_rel0 (c : BZeroQuadDivChart) :
    bZeroChart1ChartRels c.chart 0 = rename elimIdx (quadDivF c) := by
  cases c
  · exact quadFS_rel0
  · exact quadFP_rel0
  · exact quadFR_rel0

theorem quadDiv_rel1 (c : BZeroQuadDivChart) :
    bZeroChart1ChartRels c.chart 1 = rename elimIdx (quadDivM c) + X 4 := by
  cases c
  · exact quadFS_rel1
  · exact quadFP_rel1
  · exact quadFR_rel1

/-- **The elimination isomorphism of the actual raw chart** `A_c ≃ ℂ[y] ⧸ (F_c)`. -/
def quadDivElimEquiv (c : BZeroQuadDivChart) :
    BZeroRawChartRing (bZeroChart1ChartRels c.chart) ≃ₐ[ℂ] HypChartRing (quadDivF c) :=
  elimEquiv _ _ _ (quadDiv_rel0 c) (quadDiv_rel1 c)

theorem quadDivElimEquiv_t (c : BZeroQuadDivChart) :
    quadDivElimEquiv c (chartX 4) = -Ideal.Quotient.mk _ (quadDivM c) :=
  elimEquiv_t _ _ _ (quadDiv_rel0 c) (quadDiv_rel1 c)

theorem quadMS_mk : (Ideal.Quotient.mk (Ideal.span {quadFS}) quadMS) =
    hypX 1 * hypX 2 * hypX 3 * hypX 4 := by
  simp only [quadMS, map_mul]; ring

theorem quadMP_mk : (Ideal.Quotient.mk (Ideal.span {quadFP}) quadMP) = hypX 1 * hypX 2 * hypX 3 := by
  simp only [quadMP, map_mul]

theorem quadMR_mk : (Ideal.Quotient.mk (Ideal.span {quadFR}) quadMR) = hypX 2 * hypX 3 := by
  simp only [quadMR, map_mul]

theorem quadDivM_isRegular (c : BZeroQuadDivChart) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {quadDivF c}) (quadDivM c)) := by
  cases c
  · rw [quadDivF, quadDivM, quadMS_mk]
    have h := quadFS_pderiv0_constantCoeff
    exact (((sp_isRegular_hypX _ h 1 (by decide)).mul (sp_isRegular_hypX _ h 2 (by decide))).mul
      (sp_isRegular_hypX _ h 3 (by decide))).mul (sp_isRegular_hypX _ h 4 (by decide))
  · rw [quadDivF, quadDivM, quadMP_mk]
    have h := quadFP_constantCoeff
    exact ((hyp_isRegular_hypX _ h 1).mul (hyp_isRegular_hypX _ h 2)).mul (hyp_isRegular_hypX _ h 3)
  · rw [quadDivF, quadDivM, quadMR_mk]
    have h := quadFR_constantCoeff
    exact (hyp_isRegular_hypX _ h 2).mul (hyp_isRegular_hypX _ h 3)

theorem quadDivM_isRadical (c : BZeroQuadDivChart) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {quadDivF c}) (quadDivM c)}).IsRadical := by
  cases c
  · rw [quadDivF, quadDivM, quadMS_mk]
    exact (Ideal.isRadical_iff_quotient_reduced _).mpr
      (sp_fiber_isReduced _ quadFS_pderiv0_constantCoeff quadFS_logNondeg)
  · rw [quadDivF, quadDivM, quadMP_mk]
    exact (Ideal.isRadical_iff_quotient_reduced _).mpr
      (hyp_fiber_isReduced _ quadFP_constantCoeff quadFP_logNondeg 1 2 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · rw [quadDivF, quadDivM, quadMR_mk,
      ← span_inf_span_of_nzd _ _ (hyp_nzd_single _ quadFR_constantCoeff 2 3 (by decide))]
    exact (hyp_component_isRadical _ quadFR_logNondeg 2 (by decide) (by decide)).inf
      (hyp_component_isRadical _ quadFR_logNondeg 3 (by decide) (by decide))

/-- **The ORIGINAL parameter `t` is a non-zero-divisor of the whole raw chart `A_c`.** -/
theorem quadDiv_t_isRegular (c : BZeroQuadDivChart) :
    IsRegular (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels c.chart)) := by
  apply isRegular_of_ringEquiv (quadDivElimEquiv c).toRingEquiv
  change IsRegular (quadDivElimEquiv c (chartX 4))
  rw [quadDivElimEquiv_t]
  simpa only [neg_one_mul] using (isUnit_one.neg.isRegular).mul (quadDivM_isRegular c)

/-- **The literal `t = 0` fibre of the whole raw chart `A_c` is reduced.** -/
theorem quadDiv_t_isRadical (c : BZeroQuadDivChart) :
    (Ideal.span {(chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels c.chart))}).IsRadical := by
  apply span_isRadical_of_ringEquiv (quadDivElimEquiv c).toRingEquiv
  change (Ideal.span {quadDivElimEquiv c (chartX 4)}).IsRadical
  rw [quadDivElimEquiv_t, Ideal.span_singleton_neg]
  exact quadDivM_isRadical c

/-! ## The root divisor `s = 0` on the actual quadratic charts -/

/-- The actual quadratic chart ring `A_c[s]/(s² - t)` of a divisor chart. -/
abbrev QuadDivRing (c : BZeroQuadDivChart) := BZeroChart1QuadChartRing c.chart

/-- The literal new parameter `s` (the adjoined root). -/
abbrev quadDivS (c : BZeroQuadDivChart) : QuadDivRing c := AdjoinRoot.root _

/-- **`s` is a non-zero-divisor of the whole actual quadratic chart.** -/
theorem quadDivS_isRegular (c : BZeroQuadDivChart) : IsRegular (quadDivS c) :=
  quadraticEquation_root_isRegular (quadDiv_t_isRegular c)

/-- **The root divisor `(s)` of the whole actual quadratic chart is radical.** -/
theorem quadDivS_isRadical (c : BZeroQuadDivChart) : (Ideal.span {quadDivS c}).IsRadical :=
  quadraticEquation_root_isRadical (quadDiv_t_isRadical c)

/-! ## The toric denominator `τ_c` dividing `s²` -/

/-- The toric product `τ_c` (`k x1 x2` on `S`, `v x2` on `P`, `w` on `R`). -/
def quadDivTau : (c : BZeroQuadDivChart) → QuadDivRing c
  | .sparse => AdjoinRoot.of _ (chartX 5 * chartX 1 * chartX 2)
  | .secondSlope => AdjoinRoot.of _ (chartX 1 * chartX 2)
  | .thirdSlope => AdjoinRoot.of _ (chartX 2)

theorem quadDiv_raw_t_eq (c : BZeroQuadDivChart) :
    (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels c.chart)) =
      -(Ideal.Quotient.mk _ (rename elimIdx (quadDivM c))) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, ← quadDiv_rel1, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨1, rfl⟩

/-- **`s² = -τ_c x3`** in the actual quadratic chart. -/
theorem quadDivS_sq (c : BZeroQuadDivChart) :
    quadDivS c ^ 2 = -(quadDivTau c * AdjoinRoot.of _ (chartX 3)) := by
  rw [quadDivS, quadraticEquation_root_sq]
  have ht := congrArg (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C
    (chartX 4 : BZeroRawChartRing (bZeroChart1ChartRels c.chart)))) (quadDiv_raw_t_eq c)
  rw [ht]
  cases c <;> simp [quadDivTau, quadDivM, quadMS, quadMP, quadMR, chartX]

theorem quadDivTau_dvd (c : BZeroQuadDivChart) : quadDivTau c ∣ quadDivS c ^ 2 :=
  ⟨-AdjoinRoot.of _ (chartX 3), by rw [quadDivS_sq]; ring⟩

/-- **`τ_c` is a non-zero-divisor of the whole actual quadratic chart.** -/
theorem quadDivTau_isRegular (c : BZeroQuadDivChart) : IsRegular (quadDivTau c) := by
  obtain ⟨u, hu⟩ := quadDivTau_dvd c
  have h : IsRegular (quadDivTau c * u) := hu ▸ (quadDivS_isRegular c).pow 2
  exact (isRegular_mul_iff.mp h).1

end
end E11Paper1.Chart4

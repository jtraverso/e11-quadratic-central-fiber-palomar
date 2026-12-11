module

public import E11Paper1.Chart4.OriginalPencilBZeroChart1Overlaps
public import E11Paper1.QuadraticParameterBaseChange

@[expose] public section

/-!
# Quadratic chart algebras versus substituted raw quotients

For a raw incidence-chart quotient `A = ℂ[x0,…,x5] ⧸ (rels)` whose coordinate 4 is the full
ORIGINAL parameter `t`, the quadratic base-change algebra `A[s]/(s² - t)`
(`QuadraticEquationAlgebra (chartX 4)`, i.e. `AdjoinRoot (X² - C t)`) is identified with the
raw quotient `ℂ[x0,…,x5] ⧸ (rels with x4 ↦ x4²)`, where the new coordinate 4 is `s`.
The identification sends `x_i ↦ x_i` for `i ≠ 4`, the adjoined root `s ↦ x4` and `t ↦ x4²`.
-/

namespace E11Paper1.Chart4
noncomputable section
open MvPolynomial

/-- The relations after the literal substitution `t = s²` of coordinate 4. -/
def bZeroQuadSubstRelations (rels : Fin 2 → BZeroIncidenceAmbient) : Fin 2 → BZeroIncidenceAmbient :=
  fun j => BZeroSaturationTask.substVar 4 (X 4 ^ 2) (rels j)

/-- The raw substituted quotient `ℂ[x0,…,x5] ⧸ (rels with x4 ↦ x4²)`. -/
abbrev BZeroQuadSubstRing (rels : Fin 2 → BZeroIncidenceAmbient) :=
  BZeroIncidenceAmbient ⧸ Ideal.span (Set.range (bZeroQuadSubstRelations rels))

/-- The raw chart quotient `ℂ[x0,…,x5] ⧸ (rels)`. -/
abbrev BZeroRawChartRing (rels : Fin 2 → BZeroIncidenceAmbient) :=
  BZeroIncidenceAmbient ⧸ Ideal.span (Set.range rels)

/-- The actual quadratic base-change algebra `A[s]/(s² - t)` of a raw chart. -/
abbrev BZeroRawQuadRing (rels : Fin 2 → BZeroIncidenceAmbient) :=
  QuadraticEquationAlgebra (chartX 4 : BZeroRawChartRing rels)

/-- The substitution `x4 ↦ x4²` descends to the raw chart quotients. -/
def bZeroQuadSubstChartHom (rels : Fin 2 → BZeroIncidenceAmbient) :
    BZeroRawChartRing rels →ₐ[ℂ] BZeroQuadSubstRing rels :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (BZeroSaturationTask.substVar 4 (X 4 ^ 2)))
    (by
      intro a ha
      have : Ideal.span (Set.range rels) ≤ RingHom.ker
          ((Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range (bZeroQuadSubstRelations rels)))).comp
            (BZeroSaturationTask.substVar 4 (X 4 ^ 2))).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨j, rfl⟩
      exact this ha)

/-- Forward map `A[s]/(s² - t) → ℂ[x] ⧸ (rels with x4 ↦ x4²)`: `s ↦ x4`. -/
def bZeroQuadToSubst (rels : Fin 2 → BZeroIncidenceAmbient) :
    BZeroRawQuadRing rels →ₐ[ℂ] BZeroQuadSubstRing rels :=
  AdjoinRoot.liftAlgHom _ (bZeroQuadSubstChartHom rels) (Ideal.Quotient.mk _ (X 4)) (by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    rw [sub_eq_zero]
    change _ = (Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (X 4 ^ 2) (X 4)))
    rw [BZeroSaturationTask.substVar, aeval_X, Function.update_self, map_pow])

/-- The coordinate values of the backward map: `x_i ↦ x_i` (`i ≠ 4`), `x4 ↦ s`. -/
def bZeroSubstToQuadVals (rels : Fin 2 → BZeroIncidenceAmbient) : Fin 6 → BZeroRawQuadRing rels :=
  Function.update (fun k => AdjoinRoot.of _ (chartX k)) 4 (AdjoinRoot.root _)

theorem bZeroSubstToQuad_aeval_subst (rels : Fin 2 → BZeroIncidenceAmbient)
    (p : BZeroIncidenceAmbient) :
    aeval (bZeroSubstToQuadVals rels) (BZeroSaturationTask.substVar 4 (X 4 ^ 2) p) =
      AdjoinRoot.of _ (Ideal.Quotient.mk _ p) := by
  have key : (aeval (bZeroSubstToQuadVals rels)).comp (BZeroSaturationTask.substVar 4 (X 4 ^ 2)) =
      (IsScalarTower.toAlgHom ℂ (BZeroRawChartRing rels) (BZeroRawQuadRing rels)).comp
        (Ideal.Quotient.mkₐ ℂ _) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, BZeroSaturationTask.substVar, aeval_X,
      Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom', AdjoinRoot.algebraMap_eq]
    by_cases hk : k = 4
    · subst hk
      simp only [Function.update_self, map_pow, aeval_X, bZeroSubstToQuadVals]
      exact quadraticEquation_root_sq _
    · simp [Function.update_of_ne hk, bZeroSubstToQuadVals]
  have := congrArg (fun φ => φ p) key
  simpa [AdjoinRoot.algebraMap_eq] using this

/-- Backward map `ℂ[x] ⧸ (rels with x4 ↦ x4²) → A[s]/(s² - t)`: `x4 ↦ s`. -/
def bZeroSubstToQuad (rels : Fin 2 → BZeroIncidenceAmbient) :
    BZeroQuadSubstRing rels →ₐ[ℂ] BZeroRawQuadRing rels :=
  Ideal.Quotient.liftₐ _ (aeval (bZeroSubstToQuadVals rels)) (by
    intro a ha
    have : Ideal.span (Set.range (bZeroQuadSubstRelations rels)) ≤
        RingHom.ker (aeval (bZeroSubstToQuadVals rels)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        bZeroQuadSubstRelations, bZeroSubstToQuad_aeval_subst]
      rw [show Ideal.Quotient.mk (Ideal.span (Set.range rels)) (rels j) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩), map_zero]
    exact this ha)

theorem bZeroQuadToSubst_of (rels : Fin 2 → BZeroIncidenceAmbient) (p : BZeroIncidenceAmbient) :
    bZeroQuadToSubst rels (AdjoinRoot.of _ (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (X 4 ^ 2) p) := by
  simp [bZeroQuadToSubst, bZeroQuadSubstChartHom] <;> rfl

theorem bZeroQuadToSubst_root (rels : Fin 2 → BZeroIncidenceAmbient) :
    bZeroQuadToSubst rels (AdjoinRoot.root _) = Ideal.Quotient.mk _ (X 4) := by
  simp [bZeroQuadToSubst]

theorem bZeroSubstToQuad_mk (rels : Fin 2 → BZeroIncidenceAmbient) (p : BZeroIncidenceAmbient) :
    bZeroSubstToQuad rels (Ideal.Quotient.mk _ p) = aeval (bZeroSubstToQuadVals rels) p := by
  simp [bZeroSubstToQuad] <;> rfl

/-- **Explicit quotient-algebra identification** of the actual quadratic base-change algebra
`A[s]/(s² - t)` of a raw chart `A = ℂ[x] ⧸ (rels)` with the raw quotient
`ℂ[x] ⧸ (rels with x4 ↦ x4²)`. -/
def bZeroQuadSubstEquiv (rels : Fin 2 → BZeroIncidenceAmbient) :
    BZeroRawQuadRing rels ≃ₐ[ℂ] BZeroQuadSubstRing rels :=
  AlgEquiv.ofAlgHom (bZeroQuadToSubst rels) (bZeroSubstToQuad rels)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, bZeroSubstToQuad_mk, aeval_X,
        AlgHom.id_apply]
      by_cases hk : k = 4
      · subst hk
        simp only [bZeroSubstToQuadVals, Function.update_self, bZeroQuadToSubst_root]
      · simp only [bZeroSubstToQuadVals, Function.update_of_ne hk, bZeroQuadToSubst_of]
        simp [BZeroSaturationTask.substVar, Function.update_of_ne hk])
    (by
      apply AlgHom.coe_ringHom_injective
      apply AdjoinRoot.ringHom_ext
      · apply Ideal.Quotient.ringHom_ext
        apply MvPolynomial.ringHom_ext
        · intro r
          have hr : (AdjoinRoot.of _ (Ideal.Quotient.mk _ (MvPolynomial.C r)) :
              BZeroRawQuadRing rels) = algebraMap ℂ _ r := rfl
          simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hr, AlgHom.commutes]
        · intro k
          simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply,
            bZeroQuadToSubst_of, bZeroSubstToQuad_mk, bZeroSubstToQuad_aeval_subst,
            AlgHom.id_apply]
      · simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, bZeroQuadToSubst_root,
          bZeroSubstToQuad_mk, aeval_X, bZeroSubstToQuadVals, Function.update_self,
          AlgHom.id_apply])

theorem bZeroQuadSubstEquiv_root (rels : Fin 2 → BZeroIncidenceAmbient) :
    bZeroQuadSubstEquiv rels (AdjoinRoot.root _) = Ideal.Quotient.mk _ (X 4) :=
  bZeroQuadToSubst_root rels

theorem bZeroQuadSubstEquiv_of (rels : Fin 2 → BZeroIncidenceAmbient) (p : BZeroIncidenceAmbient) :
    bZeroQuadSubstEquiv rels (AdjoinRoot.of _ (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (BZeroSaturationTask.substVar 4 (X 4 ^ 2) p) :=
  bZeroQuadToSubst_of rels p

end
end E11Paper1.Chart4

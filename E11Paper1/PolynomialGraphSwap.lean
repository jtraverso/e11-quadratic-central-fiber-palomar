module

public import E11Paper1.OriginalSectorFinalCharts

@[expose] public section

/-! Changing the free coordinate in a graph chart. This proves, without
inverting k, R[x]/(x-Pk) ≃ R[B]/(B-P(Bk)). It retains the entire k=0 locus. -/

namespace E11Paper1
noncomputable section
open MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PolynomialGraphSwap

def subst (u : HypAmbient) : HypAmbient →ₐ[ℂ] HypAmbient := aeval (Function.update X 0 u)

@[simp] theorem subst_zero (u : HypAmbient) : subst u (X 0) = u := by simp [subst]
@[simp] theorem subst_ne (u : HypAmbient) (l : Fin 5) (h : l ≠ 0) : subst u (X l) = X l := by
  simp [subst, Function.update, h]

variable (P k : HypAmbient) (hk : ∀ u, subst u k = k)

def oldEquation : HypAmbient := X 0 - P*k
def newEquation : HypAmbient := X 0 - subst (X 0*k) P
abbrev Old := HypChartRing (oldEquation P k)
abbrev New := HypChartRing (newEquation P k)

theorem old_zero : Ideal.Quotient.mk (Ideal.span {oldEquation P k}) (X 0) =
    Ideal.Quotient.mk _ P * Ideal.Quotient.mk _ k := by
  have h : Ideal.Quotient.mk (Ideal.span {oldEquation P k}) (oldEquation P k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply sub_eq_zero.mp
  rw [← map_mul (Ideal.Quotient.mk (Ideal.span {oldEquation P k})),
    ← map_sub (Ideal.Quotient.mk (Ideal.span {oldEquation P k}))]
  exact h

theorem new_zero : Ideal.Quotient.mk (Ideal.span {newEquation P k}) (X 0) =
    Ideal.Quotient.mk _ (subst (X 0*k) P) := by
  have h : Ideal.Quotient.mk (Ideal.span {newEquation P k}) (newEquation P k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply sub_eq_zero.mp
  rw [← map_sub (Ideal.Quotient.mk (Ideal.span {newEquation P k}))]
  exact h

include hk in
theorem compose_old :
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {oldEquation P k})).comp (subst P)).comp (subst (X 0*k)) =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {oldEquation P k}) := by
  apply MvPolynomial.algHom_ext
  intro l
  by_cases hl : l = 0
  · subst l
    simp only [AlgHom.comp_apply, subst_zero, map_mul, hk]
    exact (old_zero P k).symm
  · simp only [AlgHom.comp_apply, subst_ne _ _ hl]

theorem compose_new :
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span {newEquation P k})).comp (subst (X 0*k))).comp (subst P) =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {newEquation P k}) := by
  apply MvPolynomial.algHom_ext
  intro l
  by_cases hl : l = 0
  · subst l
    simp only [AlgHom.comp_apply, subst_zero]
    exact (new_zero P k).symm
  · simp only [AlgHom.comp_apply, subst_ne _ _ hl]

include hk in
def forward : Old P k →ₐ[ℂ] New P k :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (subst (X 0*k))) (by
    change Ideal.span {oldEquation P k} ≤ RingHom.ker
      (((Ideal.Quotient.mkₐ ℂ (Ideal.span {newEquation P k})).comp (subst (X 0*k))).toRingHom)
    rw [Ideal.span_le]
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change Ideal.Quotient.mk (Ideal.span {newEquation P k})
      (subst (X 0*k) (oldEquation P k)) = 0
    have he : subst (X 0*k) (oldEquation P k) = newEquation P k * k := by
      simp only [oldEquation, newEquation, map_sub, map_mul, subst_zero, hk]
      ring
    rw [he, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)), zero_mul])

include hk in
def backward : New P k →ₐ[ℂ] Old P k :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (subst P)) (by
    change Ideal.span {newEquation P k} ≤ RingHom.ker
      (((Ideal.Quotient.mkₐ ℂ (Ideal.span {oldEquation P k})).comp (subst P)).toRingHom)
    rw [Ideal.span_le]
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    change Ideal.Quotient.mk (Ideal.span {oldEquation P k})
      (subst P (newEquation P k)) = 0
    simp only [newEquation, map_sub, subst_zero]
    have he : Ideal.Quotient.mk (Ideal.span {oldEquation P k})
        (subst P (subst (X 0*k) P)) = Ideal.Quotient.mk _ P :=
      AlgHom.congr_fun (compose_old P k hk) P
    rw [he, sub_self])

@[simp] theorem forward_mk (f : HypAmbient) :
    forward P k hk (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (subst (X 0*k) f) := rfl
@[simp] theorem backward_mk (f : HypAmbient) :
    backward P k hk (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (subst P f) := rfl

def equiv : Old P k ≃ₐ[ℂ] New P k :=
  AlgEquiv.ofAlgHom (forward P k hk) (backward P k hk)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro l
      change forward P k hk (backward P k hk (Ideal.Quotient.mk _ (X l))) = Ideal.Quotient.mk _ (X l)
      rw [backward_mk, forward_mk]
      exact AlgHom.congr_fun (compose_new P k) (X l))
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro l
      change backward P k hk (forward P k hk (Ideal.Quotient.mk _ (X l))) = Ideal.Quotient.mk _ (X l)
      rw [forward_mk, backward_mk]
      exact AlgHom.congr_fun (compose_old P k hk) (X l))

theorem equiv_mk (f : HypAmbient) : equiv P k hk (Ideal.Quotient.mk _ f) =
    Ideal.Quotient.mk _ (subst (X 0*k) f) := rfl
theorem equiv_symm_mk (f : HypAmbient) : (equiv P k hk).symm (Ideal.Quotient.mk _ f) =
    Ideal.Quotient.mk _ (subst P f) := rfl

end PolynomialGraphSwap
end
end E11Paper1

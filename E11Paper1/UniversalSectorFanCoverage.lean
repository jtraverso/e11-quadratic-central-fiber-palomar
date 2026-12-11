module

public import E11Paper1.UniversalSectorPolynomialCharts

@[expose] public section

/-! Integral monomial right inverses on the strata of the universal binomial.
Each row specifies an actual chart, its vanishing coordinates and the exponents
of lifts of its invertible coordinates. The identities are checked in Lean. -/

namespace E11Paper1.UniversalSectorFan
noncomputable section
open scoped BigOperators
open MvPolynomial

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def chartNumber (n : Fin 64) : Fin 15 :=
  (![0, 8, 0, 12, 0, 8, 0, 12, 0, 9, 0, 14, 0, 9, 0, 0, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 8, 8, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) n

private def zeroMask (n : Fin 64) : Fin 32 :=
  (![29, 18, 25, 12, 21, 20, 17, 24, 13, 18, 9, 24, 5, 20, 3, 0, 23, 22, 21, 20, 19, 18, 17, 16, 7, 6, 5, 4, 17, 16, 1, 0, 28, 24, 24, 16, 20, 16, 16, 2, 12, 8, 8, 2, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) n

private def unitExponents (n : Fin 64) : List (Fin 5 × Fin 6 × ℤ) :=
  (![
    [], [(0, 0, 1)], [(2, 1, 1)],
    [(0, 0, 1), (1, 1, 1)], [(3, 2, 1)], [(0, 0, 1), (1, 2, 1)],
    [(2, 1, 1), (3, 2, 1)], [(0, 0, 1), (1, 1, 1), (2, 2, 1)], [(4, 3, 1)],
    [(0, 0, 1), (3, 3, 1)], [(2, 1, 1), (4, 3, 1)], [(0, 0, 1), (1, 1, 1), (2, 3, 1)],
    [(3, 2, 1), (4, 3, 1)], [(0, 0, 1), (1, 2, 1), (3, 3, 1)], [(2, 1, 1), (3, 2, 1), (4, 3, 1)],
    [], [(3, 4, 1)], [(0, 0, 1), (3, 4, 1)],
    [(1, 1, 1), (3, 4, 1)], [(0, 0, 1), (1, 1, 1), (3, 4, 1)], [(2, 2, 1), (3, 4, 1)],
    [(0, 0, 1), (2, 2, 1), (3, 4, 1)], [(1, 1, 1), (2, 2, 1), (3, 4, 1)], [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 4, 1)],
    [(3, 4, 1), (4, 3, 1), (4, 4, -2)], [(0, 0, 1), (3, 4, 1), (4, 3, 1), (4, 4, -2)], [(1, 1, 1), (3, 4, 1), (4, 3, 1), (4, 4, -2)],
    [(0, 0, 1), (1, 1, 1), (3, 4, 1), (4, 3, 1), (4, 4, -2)], [(1, 2, 1), (2, 2, -1), (2, 3, -1), (2, 4, 2), (3, 3, 1), (3, 4, -1)], [(0, 0, 1), (1, 2, 1), (2, 2, -1), (2, 3, -1), (2, 4, 2), (3, 3, 1), (3, 4, -1)],
    [(1, 1, -1), (1, 2, -1), (1, 3, -1), (1, 4, 1), (2, 1, 1), (3, 2, 1), (4, 3, 1)], [], [(0, 5, 1)],
    [(0, 5, 1), (2, 0, 1), (2, 5, -1)], [(0, 5, 1), (2, 1, 1)], [(0, 5, 1), (2, 0, 1), (2, 5, -1), (3, 1, 1)],
    [(0, 5, 1), (3, 2, 1)], [(0, 5, 1), (2, 0, 1), (2, 5, -1), (3, 2, 1)], [(0, 5, 1), (2, 1, 1), (3, 2, 1)],
    [(0, 5, 1), (2, 0, 1), (2, 5, -1), (3, 1, 1), (4, 2, 1)], [(0, 5, 1), (4, 3, 1)], [(0, 5, 1), (2, 0, 1), (2, 5, -1), (4, 3, 1)],
    [(0, 5, 1), (2, 1, 1), (4, 3, 1)], [(0, 5, 1), (2, 0, 1), (2, 5, -1), (3, 1, 1), (4, 3, 1)], [(0, 5, 1), (3, 2, 1), (4, 3, 1)],
    [(0, 5, 1), (2, 0, 1), (2, 5, -1), (3, 2, 1), (4, 3, 1)], [(0, 5, 1), (2, 1, 1), (3, 2, 1), (4, 3, 1)], [],
    [], [], [],
    [], [], [],
    [], [], [],
    [], [], [],
    [], [], [],
    [(0, 5, 1), (1, 0, 1), (1, 4, -1), (1, 5, -1), (2, 1, 1), (3, 2, 1), (4, 0, -1), (4, 1, -1), (4, 2, -1), (4, 4, 2), (4, 5, 1)]]) n

private def maskNumber (b : Fin 6 → Bool) : Fin 64 :=
  Fin.ofNat _ (∑ j : Fin 6, if b j then 2 ^ j.val else 0)

private def admissible (b : Fin 6 → Bool) : Prop :=
  (b 0 && b 1 && b 2 && b 3) = (b 4 && b 5)


private def zeroVariable (n : Fin 64) (l : Fin 5) : Bool :=
  ((zeroMask n).val / 2 ^ l.val) % 2 == 1

private def power (c : Fin 15) (j : Fin 6) (l : Fin 5) : ℕ :=
  (pair (ray c l) (character j)).toNat

private def exponent (n : Fin 64) (l : Fin 5) (j : Fin 6) : ℤ :=
  (((unitExponents n).filter (fun a => a.1 == l && a.2.1 == j)).map (fun a => a.2.2)).sum

private def isTorus (b : Fin 6 → Bool) : Bool :=
  b 0 && b 1 && b 2 && b 3 && b 4 && b 5

private def chart_support (b : Fin 6 → Bool) : Prop :=
  ∀ j, b j = decide (∀ l : Fin 5, zeroVariable (maskNumber b) l = true →
    power (chartNumber (maskNumber b)) j l = 0)


private def chart_recovery (b : Fin 6 → Bool) : Prop :=
  ∀ (j k : Fin 6), b j = true → (j ≠ 3 ∨ isTorus b = false) →
    (∑ l : Fin 5, exponent (maskNumber b) l k * (power (chartNumber (maskNumber b)) j l : ℤ)) =
      if j = k then 1 else 0


private instance (b : Fin 6 → Bool) : Decidable (admissible b) := by
  unfold admissible
  infer_instance

private instance (b : Fin 6 → Bool) : Decidable (chart_support b) := by
  unfold chart_support
  infer_instance

private instance (b : Fin 6 → Bool) : Decidable (chart_recovery b) := by
  unfold chart_recovery
  infer_instance

private theorem certificates (b : Fin 6 → Bool) (hb : admissible b) :
    chart_support b ∧ chart_recovery b := by
  exact (by decide +kernel : ∀ b : Fin 6 → Bool, admissible b → chart_support b ∧ chart_recovery b) b hb

private def unitValue {F : Type*} [Field F] (a : F) : Fˣ := by
  classical
  exact if h : a = 0 then 1 else Units.mk0 a h

/-- Lift binomial coordinates over the same field to one of the actual
polynomial charts of the refinement. -/
theorem lift_binomial {F : Type*} [Field F] [Algebra ℂ F] (a : Fin 6 → F)
    (h : a 0 * a 1 * a 2 * a 3 = a 4 ^ 2 * a 5) :
    ∃ c : Fin 15, ∃ f : A c →ₐ[ℂ] F, ∀ j, f (charMonomial c j) = a j := by
  classical
  let b : Fin 6 → Bool := fun j => decide (a j ≠ 0)
  have hb : admissible b := by
    unfold admissible
    apply Bool.eq_iff_iff.mpr
    have hh : a 0 * a 1 * a 2 * a 3 ≠ 0 ↔ a 4 ^ 2 * a 5 ≠ 0 := by rw [h]
    simpa only [Bool.and_eq_true, b, decide_eq_true_eq, mul_ne_zero_iff,
      pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hh
  obtain ⟨hs, hr⟩ := certificates b hb
  let n := maskNumber b
  let c := chartNumber n
  let u (l : Fin 5) : Fˣ := ∏ k : Fin 6, unitValue (a k) ^ exponent n l k
  let w (l : Fin 5) : F := if zeroVariable n l then 0 else (u l : F)
  let f : A c →ₐ[ℂ] F := (MvPolynomial.aeval w).comp (positiveCoefficientEquiv c).toAlgHom
  have hf (j : Fin 6) : f (charMonomial c j) = ∏ l : Fin 5, w l ^ power c j l := by
    change MvPolynomial.aeval w (positiveCoefficientEquiv c (charMonomial c j)) = _
    simp [positiveCoefficientEquiv_character, polyMonomial, power]
  have good (j : Fin 6) (hj : b j = true) (hj' : j ≠ 3 ∨ isTorus b = false) :
      f (charMonomial c j) = a j := by
    have hzero : ∀ l, zeroVariable n l = true → power c j l = 0 :=
      of_decide_eq_true ((hs j).symm.trans hj)
    have hu : (∏ l : Fin 5, u l ^ (power c j l : ℤ)) = unitValue (a j) := by
      simp only [u, ← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      have sum_powers (k : Fin 6) (S : Finset (Fin 5)) :
          (∏ l ∈ S, unitValue (a k) ^ (exponent n l k * (power c j l : ℤ))) =
            unitValue (a k) ^ (∑ l ∈ S, exponent n l k * (power c j l : ℤ)) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert l S hl ih => simp [hl, ih, zpow_add]
      simp_rw [sum_powers]
      simp_rw [show ∀ k, (∑ l : Fin 5, exponent n l k * (power c j l : ℤ)) =
        if j = k then 1 else 0 from fun k => hr j k hj hj']
      simp
    rw [hf, ← show (unitValue (a j) : F) = a j by
      have hn : a j ≠ 0 := of_decide_eq_true hj
      simp [unitValue, hn], ← hu, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro l _
    by_cases hl : zeroVariable n l = true
    · simp [hzero l hl]
    · simp [w, hl, zpow_natCast]
  refine ⟨c, f, fun j => ?_⟩
  by_cases hj : b j = true
  · by_cases ht : isTorus b = false
    · exact good j hj (Or.inr ht)
    · by_cases h3 : j = 3
      · subst j
        have hall : b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
            b 4 = true ∧ b 5 = true := by
          have ht' : isTorus b = true := Bool.eq_true_of_not_eq_false ht
          simpa only [isTorus, Bool.and_eq_true, and_assoc] using ht'
        have hh := congrArg f (toric_identity c)
        simp only [map_mul, map_pow] at hh
        rw [good 0 hall.1 (Or.inl (by decide)),
          good 1 hall.2.1 (Or.inl (by decide)), good 2 hall.2.2.1 (Or.inl (by decide)),
          good 4 hall.2.2.2.2.1 (Or.inl (by decide)),
          good 5 hall.2.2.2.2.2 (Or.inl (by decide)), ← h] at hh
        exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
          (of_decide_eq_true hall.1) (of_decide_eq_true hall.2.1))
          (of_decide_eq_true hall.2.2.1)) hh
      · exact good j hj (Or.inl h3)
  · have hzero : ¬ ∀ l, zeroVariable n l = true → power c j l = 0 := fun e =>
      hj ((hs j).trans (decide_eq_true e))
    simp only [not_forall] at hzero
    obtain ⟨l, hl, hp⟩ := hzero
    have ha : a j = 0 := by
      by_contra e
      exact hj (decide_eq_true e)
    rw [hf, ha]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [w, hl, zero_pow hp])


end
end E11Paper1.UniversalSectorFan

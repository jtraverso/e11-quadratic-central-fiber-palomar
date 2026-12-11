module

public import E11Paper1.PinnedVariableElimination

@[expose] public section

/-! The ACTUAL smooth coefficient-specialized charts are four-variable toric
quotients. The free x0 pin is eliminated by an isomorphism with both inverses. -/
namespace E11Paper1
noncomputable section
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace OriginalSmoothFourVariable
open OriginalSmoothActualFacePresentation OriginalSmoothActualCoefficientBase
  OriginalSmoothFaceNormalization OriginalSmoothPinnedFaceIdeal

def mon (k f : Fin 4) (v : Fin 5) : MvPolynomial (Fin 4) (D k) :=
  ∏ l : Fin 4, MvPolynomial.X l ^ spToricExp (OriginalExceptionalFaceLattice.sparseChart f) (character v) l

theorem rename_mon (k f : Fin 4) (v : Fin 5) :
    MvPolynomial.rename Fin.succ (mon k f v) =
      MvPolynomial.map (algebraMap ℂ (D k)) (spMon (spToricExp (OriginalExceptionalFaceLattice.sparseChart f) (character v))) := by
  simp only [mon, spMon, map_prod, map_pow, MvPolynomial.rename_X, MvPolynomial.map_X]

def relations (k f : Fin 4) : Fin 4 → MvPolynomial (Fin 4) (D k) :=
  ![MvPolynomial.C (polynomialHom k (MvPolynomial.X 0)) - MvPolynomial.C (bUnit k : D k) * mon k f 0,
    mon k f 1 - MvPolynomial.C (polynomialHom k (MvPolynomial.X 1)),
    mon k f 2 - MvPolynomial.C (polynomialHom k (MvPolynomial.X 2)),
    -mon k f 3 - MvPolynomial.C (polynomialHom k (MvPolynomial.X 3))]

abbrev Ideal (k f : Fin 4) := PinnedVariableElimination.targetIdeal (relations k f)
abbrev Ring (k f : Fin 4) := MvPolynomial (Fin 4) (D k) ⧸ Ideal k f

theorem rename_first (k f : Fin 4) : MvPolynomial.rename Fin.succ (relations k f 0) = linearEquation k f := by
  simp only [relations, Matrix.cons_val_zero, map_sub, map_mul, MvPolynomial.rename_C, rename_mon]
  rfl

theorem rename_other (k f : Fin 4) (j : Fin 3) :
    MvPolynomial.rename Fin.succ (relations k f j.succ) = pin k f j.succ := by
  fin_cases j <;>
    simp [relations, pin, coordinates, OriginalSectorCharts.coordinates, bZeroSpSubst,
      character, rename_mon]

theorem pin_zero (k f : Fin 4) : pin k f 0 =
    MvPolynomial.X 0 - MvPolynomial.C (polynomialHom k (MvPolynomial.X 0)) := by
  simp [pin, coordinates, OriginalSectorCharts.coordinates]

theorem elimination_ideal (k f : Fin 4) : normalizedIdeal k f =
    PinnedVariableElimination.sourceIdeal (polynomialHom k (MvPolynomial.X 0)) (relations k f) := by
  have hn : linearEquation k f ∈ normalizedIdeal k f := Ideal.subset_span (Set.mem_insert _ _)
  have hp : ∀ j, pin k f j ∈ normalizedIdeal k f :=
    fun j => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
  have he : MvPolynomial.X 0 - MvPolynomial.C (polynomialHom k (MvPolynomial.X 0)) ∈
      PinnedVariableElimination.sourceIdeal (polynomialHom k (MvPolynomial.X 0)) (relations k f) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hr : ∀ j, MvPolynomial.rename Fin.succ (relations k f j) ∈
      PinnedVariableElimination.sourceIdeal (polynomialHom k (MvPolynomial.X 0)) (relations k f) :=
    fun j => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with h | ⟨j,h⟩
    · rw [h, ← rename_first]
      exact hr 0
    · rw [← h]
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [pin_zero]; exact he
      · rw [← rename_other]; exact hr l.succ
  · apply Ideal.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with h | ⟨j,h⟩
    · rw [h, ← pin_zero]; exact hp 0
    · rw [← h]
      change MvPolynomial.rename Fin.succ (relations k f j) ∈ normalizedIdeal k f
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [rename_first]; exact hn
      · rw [rename_other]; exact hp l.succ

/-- An isomorphism of the SAME specialized original chart, not a new model. -/
def actualIso (k f : Fin 4) : Presentation k f ≃ₐ[D k] Ring k f :=
  (quotientIso k f).trans ((Ideal.quotientEquivAlgOfEq (D k) (elimination_ideal k f)).trans
    (PinnedVariableElimination.quotientIso (polynomialHom k (MvPolynomial.X 0)) (relations k f)))

theorem actualIso_mk (k f : Fin 4) (q : MvPolynomial (Fin 5) (D k)) :
    actualIso k f (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _
      (PinnedVariableElimination.eliminate (polynomialHom k (MvPolynomial.X 0)) q) := by
  rw [actualIso, AlgEquiv.trans_apply, quotientIso_mk, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, PinnedVariableElimination.quotientIso_mk]

theorem literal_s (k f : Fin 4) : actualIso k f (s k f) = Ideal.Quotient.mk _ (mon k f 4) := by
  change actualIso k f (RelativePolynomialBaseChange.fromSource (F k f) (coordinates f) _
    (Ideal.Quotient.mk _ (OriginalSectorCharts.root (selectedChart f)))) = _
  rw [RelativePolynomialBaseChange.fromSource_mk, actualIso_mk]
  change Ideal.Quotient.mk _ (PinnedVariableElimination.eliminate _
    (MvPolynomial.map (algebraMap ℂ (D k)) (spMon (spToricExp _ spCharS)))) = _
  simp only [PinnedVariableElimination.eliminate, spMon, map_prod, map_pow,
    MvPolynomial.map_X, MvPolynomial.aeval_X, Fin.cases_succ]
  rfl

end OriginalSmoothFourVariable
end
end E11Paper1

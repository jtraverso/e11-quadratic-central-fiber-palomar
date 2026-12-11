module

public import E11Paper1.QuadraticDeterminantMatrices

@[expose] public section

namespace E11Paper1

/-!
# Finite phase groups for the quadratic charts

The phase sets used by the character-table computations are promoted here
to actual additive subgroups.  This verifies identity, product and inverse
closure independently of the later invariant-ring criteria.
-/

def smoothDetOnePhaseGroupOne : AddSubgroup (Fin 1 → Fin 2) where
  carrier := {q | q ∈ smoothDetOnePhases 1}
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

def smoothDetOnePhaseGroupTwo : AddSubgroup (Fin 2 → Fin 2) where
  carrier := {q | q ∈ smoothDetOnePhases 2}
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

def smoothDetOnePhaseGroupThree : AddSubgroup (Fin 3 → Fin 2) where
  carrier := {q | q ∈ smoothDetOnePhases 3}
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

def smoothDetOnePhaseGroupFour : AddSubgroup (Fin 4 → Fin 2) where
  carrier := {q | q ∈ smoothDetOnePhases 4}
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def e11DiagonalPhaseGroup : AddSubgroup (Fin 4 → Fin 4) where
  carrier := {q | q ∈ e11DiagonalPhases}
  zero_mem' := by decide
  add_mem' := by decide
  neg_mem' := by decide

theorem mem_smoothDetOnePhaseGroupOne_iff (q : Fin 1 → Fin 2) :
    q ∈ smoothDetOnePhaseGroupOne ↔ q ∈ smoothDetOnePhases 1 := by rfl

theorem mem_smoothDetOnePhaseGroupTwo_iff (q : Fin 2 → Fin 2) :
    q ∈ smoothDetOnePhaseGroupTwo ↔ q ∈ smoothDetOnePhases 2 := by rfl

theorem mem_smoothDetOnePhaseGroupThree_iff (q : Fin 3 → Fin 2) :
    q ∈ smoothDetOnePhaseGroupThree ↔ q ∈ smoothDetOnePhases 3 := by rfl

theorem mem_smoothDetOnePhaseGroupFour_iff (q : Fin 4 → Fin 2) :
    q ∈ smoothDetOnePhaseGroupFour ↔ q ∈ smoothDetOnePhases 4 := by rfl

theorem mem_e11DiagonalPhaseGroup_iff (q : Fin 4 → Fin 4) :
    q ∈ e11DiagonalPhaseGroup ↔ q ∈ e11DiagonalPhases := by rfl

theorem smoothDetOnePhaseGroupOne_card :
    Nat.card smoothDetOnePhaseGroupOne = 1 := by
  apply (Nat.subtype_card (smoothDetOnePhases 1) (fun _ => Iff.rfl)).trans
  exact smoothDetOnePhases_card_one

theorem smoothDetOnePhaseGroupTwo_card :
    Nat.card smoothDetOnePhaseGroupTwo = 2 := by
  apply (Nat.subtype_card (smoothDetOnePhases 2) (fun _ => Iff.rfl)).trans
  exact smoothDetOnePhases_card_two

theorem smoothDetOnePhaseGroupThree_card :
    Nat.card smoothDetOnePhaseGroupThree = 4 := by
  apply (Nat.subtype_card (smoothDetOnePhases 3) (fun _ => Iff.rfl)).trans
  exact smoothDetOnePhases_card_three

theorem smoothDetOnePhaseGroupFour_card :
    Nat.card smoothDetOnePhaseGroupFour = 8 := by
  apply (Nat.subtype_card (smoothDetOnePhases 4) (fun _ => Iff.rfl)).trans
  exact smoothDetOnePhases_card_four

set_option maxRecDepth 100000 in
theorem e11DiagonalPhaseGroup_card :
    Nat.card e11DiagonalPhaseGroup = 16 := by
  apply (Nat.subtype_card e11DiagonalPhases (fun _ => Iff.rfl)).trans
  exact e11DiagonalPhases_card

/-- The certified smooth phase groups act through their corresponding
special linear groups. -/
def smoothPhaseGroupOneSL (q : smoothDetOnePhaseGroupOne) :
    Matrix.SpecialLinearGroup (Fin 1) ℤ :=
  smoothDetOnePhaseSL q q.prop

def smoothPhaseGroupTwoSL (q : smoothDetOnePhaseGroupTwo) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  smoothDetOnePhaseSL q q.prop

def smoothPhaseGroupThreeSL (q : smoothDetOnePhaseGroupThree) :
    Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  smoothDetOnePhaseSL q q.prop

def smoothPhaseGroupFourSL (q : smoothDetOnePhaseGroupFour) :
    Matrix.SpecialLinearGroup (Fin 4) ℤ :=
  smoothDetOnePhaseSL q q.prop

/-- The certified sixteen-element E11 phase group acts through
`SL₄(ℂ)`. -/
def e11PhaseGroupSL (q : e11DiagonalPhaseGroup) :
    Matrix.SpecialLinearGroup (Fin 4) ℂ :=
  e11PhaseSL q q.prop

end E11Paper1

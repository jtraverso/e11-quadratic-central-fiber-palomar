module

public import E11Paper1.SmoothCharts

@[expose] public section

namespace E11Paper1

/-!
# Local toric model certificates

This module strengthens the determinant-only subdivision checks with the two
remaining finite facts used by the standard local toric model: every maximal
cell has four distinct rays and every one of those rays lies on the
height-one hyperplane.  It still makes no scheme-theoretic smoothness or SNC
claim; that interpretation remains in the geometric bridge.
-/

/-- Finite local-model data for one maximal cell in the E11 chart. -/
def E11LocalModelCellCertificate (c : Cell) : Prop :=
  IsRelativelyUnimodular c ∧
    (Finset.univ.image c).card = 4 ∧
    ∀ j, c j ∈ heightOneRays

instance (c : Cell) : Decidable (E11LocalModelCellCertificate c) := by
  unfold E11LocalModelCellCertificate
  infer_instance

/-- Every one of the sixteen E11 cells is a distinct-ray, height-one,
relatively unimodular simplex. -/
theorem localCells_localModelCertificate :
    localCells.Forall E11LocalModelCellCertificate := by
  decide

/-- In the smooth charts, scaled height one means coordinate sum two. -/
def IsSmoothHeightOneRay (r : SmoothRay) : Prop :=
  ∑ i, smoothScaledCoord r i = 2

instance (r : SmoothRay) : Decidable (IsSmoothHeightOneRay r) := by
  unfold IsSmoothHeightOneRay
  infer_instance

/-- All ten rays available in a smooth chart lie on its height-one
hyperplane. -/
theorem all_smoothRays_heightOne : ∀ r, IsSmoothHeightOneRay r := by
  decide

/-- Finite local-model data for one maximal cell in a smooth chart. -/
def SmoothLocalModelCellCertificate (c : SmoothCell) : Prop :=
  IsSmoothUnimodular c ∧
    (Finset.univ.image c).card = 4 ∧
    ∀ j, IsSmoothHeightOneRay (c j)

instance (c : SmoothCell) : Decidable (SmoothLocalModelCellCertificate c) := by
  unfold SmoothLocalModelCellCertificate
  infer_instance

theorem smoothPatternA_localModelCertificate :
    smoothPatternA.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternB_localModelCertificate :
    smoothPatternB.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternC_localModelCertificate :
    smoothPatternC.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternD_localModelCertificate :
    smoothPatternD.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternE_localModelCertificate :
    smoothPatternE.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternF_localModelCertificate :
    smoothPatternF.Forall SmoothLocalModelCellCertificate := by decide

theorem smoothPatternG_localModelCertificate :
    smoothPatternG.Forall SmoothLocalModelCellCertificate := by decide

end E11Paper1

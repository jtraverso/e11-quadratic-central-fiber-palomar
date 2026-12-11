module

public import Mathlib.Tactic

@[expose] public section

namespace E11Paper1

/-!
# The finite E11 local triangulation certificate

Coordinates are multiplied by four.  Thus the four vertices have one
coordinate equal to `4`, the six edge midpoints have two coordinates equal to
`2`, and the barycentre is `(1,1,1,1)`.  In these scaled coordinates a
tetrahedron is relatively unimodular in the E11 lattice exactly when the
absolute value of its determinant is `16`.

This is the finite certificate described in Sections 14--15 of the Paper 1
manuscript.  It deliberately separates the checkable arithmetic certificate
from the geometric theorem identifying the lower hull of the stated height
function.
-/

inductive Ray where
  | v0 | v1 | v2 | v3
  | m01 | m02 | m03 | m12 | m13 | m23
  | b
  deriving DecidableEq, Repr

/-- The complete list of the eleven height-one rays in the E11 chart. -/
def heightOneRays : List Ray :=
  [.v0, .v1, .v2, .v3, .m01, .m02, .m03, .m12, .m13, .m23, .b]

/-- Coordinates in `4 · Δ_E`, avoiding rational arithmetic. -/
def scaledCoord : Ray → Fin 4 → ℤ
  | .v0  => ![4, 0, 0, 0]
  | .v1  => ![0, 4, 0, 0]
  | .v2  => ![0, 0, 4, 0]
  | .v3  => ![0, 0, 0, 4]
  | .m01 => ![2, 2, 0, 0]
  | .m02 => ![2, 0, 2, 0]
  | .m03 => ![2, 0, 0, 2]
  | .m12 => ![0, 2, 2, 0]
  | .m13 => ![0, 2, 0, 2]
  | .m23 => ![0, 0, 2, 2]
  | .b   => ![1, 1, 1, 1]

theorem heightOneRays_length : heightOneRays.length = 11 := by decide

theorem heightOneRays_nodup : heightOneRays.Nodup := by decide

/-- Every listed point lies on the scaled height-one simplex. -/
theorem heightOneRays_coordinate_sum :
    ∀ r ∈ heightOneRays, ∑ i, scaledCoord r i = 4 := by
  decide

/-- Every listed point satisfies the parity condition defining the E11 lattice. -/
theorem heightOneRays_same_parity :
    ∀ r ∈ heightOneRays, ∀ i j, scaledCoord r i % 2 = scaledCoord r j % 2 := by
  decide

/-- Exhaustive arithmetic classification behind the eleven-ray statement.
The four natural coordinates sum to four and have a common parity, so the
point is a vertex, an edge midpoint, or the barycentre. -/
theorem classify_height_one_coordinates
    (a₀ a₁ a₂ a₃ : ℕ)
    (hsum : a₀ + a₁ + a₂ + a₃ = 4)
    (hparity : a₀ % 2 = a₁ % 2 ∧ a₀ % 2 = a₂ % 2 ∧
      a₀ % 2 = a₃ % 2) :
    (a₀ = 4 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨
    (a₀ = 0 ∧ a₁ = 4 ∧ a₂ = 0 ∧ a₃ = 0) ∨
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 4 ∧ a₃ = 0) ∨
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 4) ∨
    (a₀ = 2 ∧ a₁ = 2 ∧ a₂ = 0 ∧ a₃ = 0) ∨
    (a₀ = 2 ∧ a₁ = 0 ∧ a₂ = 2 ∧ a₃ = 0) ∨
    (a₀ = 2 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 2) ∨
    (a₀ = 0 ∧ a₁ = 2 ∧ a₂ = 2 ∧ a₃ = 0) ∨
    (a₀ = 0 ∧ a₁ = 2 ∧ a₂ = 0 ∧ a₃ = 2) ∨
    (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 2 ∧ a₃ = 2) ∨
    (a₀ = 1 ∧ a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1) := by
  obtain ⟨h01, h02, h03⟩ := hparity
  have b0 : a₀ ≤ 4 := by omega
  have b1 : a₁ ≤ 4 := by omega
  have b2 : a₂ ≤ 4 := by omega
  have b3 : a₃ ≤ 4 := by omega
  interval_cases a₀ <;> interval_cases a₁ <;> interval_cases a₂ <;> interval_cases a₃ <;>
    revert hsum h01 h02 h03 <;> decide

abbrev Cell := Fin 4 → Ray

/- The twelve vertex cells `Tᵛ_{i;jk}`. -/
def tV0_12 : Cell := ![.v0, .m01, .m02, .b]
def tV0_13 : Cell := ![.v0, .m01, .m03, .b]
def tV0_23 : Cell := ![.v0, .m02, .m03, .b]
def tV1_02 : Cell := ![.v1, .m01, .m12, .b]
def tV1_03 : Cell := ![.v1, .m01, .m13, .b]
def tV1_23 : Cell := ![.v1, .m12, .m13, .b]
def tV2_01 : Cell := ![.v2, .m02, .m12, .b]
def tV2_03 : Cell := ![.v2, .m02, .m23, .b]
def tV2_13 : Cell := ![.v2, .m12, .m23, .b]
def tV3_01 : Cell := ![.v3, .m03, .m13, .b]
def tV3_02 : Cell := ![.v3, .m03, .m23, .b]
def tV3_12 : Cell := ![.v3, .m13, .m23, .b]

/- The four face cells `Tᶠ_{ijk}`. -/
def tF012 : Cell := ![.m01, .m02, .m12, .b]
def tF013 : Cell := ![.m01, .m03, .m13, .b]
def tF023 : Cell := ![.m02, .m03, .m23, .b]
def tF123 : Cell := ![.m12, .m13, .m23, .b]

/-- The full sixteen-cell local E11 triangulation certificate. -/
def localCells : List Cell :=
  [tV0_12, tV0_13, tV0_23, tV1_02, tV1_03, tV1_23,
   tV2_01, tV2_03, tV2_13, tV3_01, tV3_02, tV3_12,
   tF012, tF013, tF023, tF123]

theorem localCells_length : localCells.length = 16 := by decide

theorem localCells_nodup : localCells.Nodup := by decide

/-- Matrix whose columns are the four scaled ray coordinates of a cell. -/
def scaledCellMatrix (c : Cell) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => scaledCoord (c j) i

/-- Relative unimodularity expressed in scaled coordinates. -/
def IsRelativelyUnimodular (c : Cell) : Prop :=
  |(scaledCellMatrix c).det| = 16

instance (c : Cell) : Decidable (IsRelativelyUnimodular c) := by
  unfold IsRelativelyUnimodular
  infer_instance

/-- Computable certificate containing all sixteen determinant checks. -/
theorem localCells_unimodularity_certificate :
    localCells.Forall IsRelativelyUnimodular := by
  decide

/-- Every cell in the stated triangulation is relatively unimodular. -/
theorem all_localCells_relatively_unimodular :
    ∀ c ∈ localCells, IsRelativelyUnimodular c :=
  List.forall_iff_forall_mem.mp localCells_unimodularity_certificate

/-- The representative vertex-cell determinant from the manuscript. -/
theorem vertex_type_determinant : (scaledCellMatrix tV0_12).det = 16 := by
  decide

/-- The representative face-cell determinant from the manuscript. -/
theorem face_type_determinant : (scaledCellMatrix tF012).det = -16 := by
  decide

/-! ## Exact lower-hull certificate -/

/-- The integral height function stated in Section 15. -/
def rayHeight : Ray → ℤ
  | .v0 | .v1 | .v2 | .v3 => 0
  | .m01 => -19
  | .m02 => -16
  | .m03 => -18
  | .m12 => -17
  | .m13 => -9
  | .m23 => -10
  | .b => -30

abbrev Support := Fin 4 → ℤ

/-- Twice the rational supporting functionals, in the order of `localCells`. -/
def lowerSupports : List Support :=
  [![0, -19, -16, -25],
   ![0, -19, -23, -18],
   ![0, -26, -16, -18],
   ![-19, 0, -17, -24],
   ![-19, 0, -32, -9],
   ![-34, 0, -17, -9],
   ![-16, -17, 0, -27],
   ![-16, -34, 0, -10],
   ![-33, -17, 0, -10],
   ![-18, -9, -33, 0],
   ![-18, -32, -10, 0],
   ![-41, -9, -10, 0],
   ![-9, -10, -7, -34],
   ![-14, -5, -37, -4],
   ![-12, -38, -4, -6],
   ![-42, -8, -9, -1]]

def supportValue (s : Support) (r : Ray) : ℤ :=
  ∑ i, s i * scaledCoord r i

/-- `s / 2` supports the lifted configuration precisely along `c`. -/
def SupportsExactly (s : Support) (c : Cell) : Prop :=
  (∀ j, supportValue s (c j) = 2 * rayHeight (c j)) ∧
  (∀ r ∈ heightOneRays, supportValue s r ≤ 2 * rayHeight r) ∧
  (∀ r ∈ heightOneRays,
    supportValue s r = 2 * rayHeight r → ∃ j, c j = r)

instance (s : Support) (c : Cell) : Decidable (SupportsExactly s c) := by
  unfold SupportsExactly
  infer_instance

/-- Exact support means strict inequality at every certified ray outside the
supported cell. -/
theorem SupportsExactly.strict_of_not_vertex
    {s : Support} {c : Cell} {r : Ray}
    (h : SupportsExactly s c) (hr : r ∈ heightOneRays)
    (hnot : ¬ ∃ j, c j = r) :
    supportValue s r < 2 * rayHeight r := by
  exact lt_of_le_of_ne (h.2.1 r hr) fun heq =>
    hnot (h.2.2 r hr heq)

/-- Since all support values are integral, strict separation from a cell has
an explicit gap of at least one. -/
theorem SupportsExactly.unit_gap_of_not_vertex
    {s : Support} {c : Cell} {r : Ray}
    (h : SupportsExactly s c) (hr : r ∈ heightOneRays)
    (hnot : ¬ ∃ j, c j = r) :
    supportValue s r ≤ 2 * rayHeight r - 1 := by
  have hstrict := h.strict_of_not_vertex hr hnot
  omega

theorem lowerSupports_length : lowerSupports.length = localCells.length := by
  decide

/-- Kernel-checked proof that all sixteen cells are exact lower facets. -/
theorem lowerHull_certificate :
    (localCells.zip lowerSupports).Forall fun cs => SupportsExactly cs.2 cs.1 := by
  decide

end E11Paper1

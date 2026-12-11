module

public import E11Paper1.E11ToricOverlapCombinatorics
public import E11Paper1.E11ToricGlobalCoordinates

@[expose] public section

namespace E11Paper1

/-!
# Intrinsic dual semigroups of E11 overlap faces

After putting every refined ray in one global lattice, the affine toric open
attached to a face is controlled intrinsically by the characters pairing
nonnegatively with the rays of that face.  This module proves that the two
chartwise descriptions of every overlap give literally the same additive
submonoid of the global character lattice.
-/

/-- Pairing of a global character with a refined ray. -/
def refinedRayCharacterPairing
    (m : Fin 4 → ℤ) (r : RefinedRay) : ℤ :=
  ∑ a, refinedRayGlobalLatticeCoord r a * m a

/-- Integral characters nonnegative on every ray of an intrinsic face. -/
def refinedFaceDualSemigroup (rays : Finset RefinedRay) :
    AddSubmonoid (Fin 4 → ℤ) where
  carrier := {m | ∀ r ∈ rays, 0 ≤ refinedRayCharacterPairing m r}
  zero_mem' := by simp [refinedRayCharacterPairing]
  add_mem' := by
    intro x y hx hy r hr
    rw [show refinedRayCharacterPairing (x + y) r =
        refinedRayCharacterPairing x r + refinedRayCharacterPairing y r by
      simp [refinedRayCharacterPairing, mul_add, Finset.sum_add_distrib]]
    exact add_nonneg (hx r hr) (hy r hr)

/-- Intrinsic dual semigroup selected by a coordinate face of one chart. -/
def e11AffineChartFaceDualSemigroup
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) :
    AddSubmonoid (Fin 4 → ℤ) :=
  refinedFaceDualSemigroup
    (face.image (e11AffineChartGlobalCell i))

/-- Membership in the intrinsic face semigroup is exactly nonnegativity of
the corresponding entries of the global cell matrix pairing. -/
theorem mem_e11AffineChartFaceDualSemigroup_iff
    (i : E11AffineChartIndex) (face : Finset (Fin 4))
    (m : Fin 4 → ℤ) :
    m ∈ e11AffineChartFaceDualSemigroup i face ↔
      ∀ k ∈ face,
        0 ≤ Matrix.mulVec
          (globalRefinedCellLatticeMatrix
            (e11AffineChartGlobalCell i)).transpose m k := by
  constructor
  · intro hm k hk
    exact hm _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · intro hm r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact hm k hk

/-- The same membership criterion stated with the actual matrix used by the
affine chart coordinate ring. -/
theorem mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix
    (i : E11AffineChartIndex) (face : Finset (Fin 4))
    (m : Fin 4 → ℤ) :
    m ∈ e11AffineChartFaceDualSemigroup i face ↔
      ∀ k ∈ face,
        0 ≤ Matrix.mulVec (e11AffineChartMatrix i).transpose m k := by
  rw [e11AffineChartMatrix_eq_globalCellMatrix]
  exact mem_e11AffineChartFaceDualSemigroup_iff i face m

/-- The two coordinate faces of every chart overlap define the same
intrinsic dual semigroup in the global character lattice. -/
theorem e11AffineChartOverlapDualSemigroup_eq
    (i j : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) =
      e11AffineChartFaceDualSemigroup j
        (e11AffineChartOverlapFace j i) := by
  unfold e11AffineChartFaceDualSemigroup
  rw [e11AffineChartOverlapFace_images_agree]

/-- The two overlap semigroups are explicitly equivalent by keeping the
underlying global character unchanged.  This avoids opaque transports along
the equality of submonoids and is the form needed for transition maps. -/
def e11AffineChartOverlapDualSemigroupEquiv
    (i j : E11AffineChartIndex) :
    e11AffineChartFaceDualSemigroup i (e11AffineChartOverlapFace i j) ≃+
      e11AffineChartFaceDualSemigroup j
        (e11AffineChartOverlapFace j i) where
  toFun m := ⟨m.1, by
    rw [← e11AffineChartOverlapDualSemigroup_eq i j]
    exact m.2⟩
  invFun m := ⟨m.1, by
    rw [e11AffineChartOverlapDualSemigroup_eq i j]
    exact m.2⟩
  left_inv m := by rfl
  right_inv m := by rfl
  map_add' _ _ := by rfl

/-- Reversing an overlap transition is its inverse, since both maps keep the
underlying global character fixed. -/
theorem e11AffineChartOverlapDualSemigroupEquiv_trans_swap
    (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapDualSemigroupEquiv i j).trans
        (e11AffineChartOverlapDualSemigroupEquiv j i) =
      AddEquiv.refl
        (e11AffineChartFaceDualSemigroup i
          (e11AffineChartOverlapFace i j)) := by
  ext m
  rfl

/-- Intrinsic global ray set of a triple chart intersection. -/
def e11AffineChartTripleOverlapRays
    (i j k : E11AffineChartIndex) : Finset RefinedRay :=
  globalRefinedCellVertices (e11AffineChartGlobalCell i) ∩
    globalRefinedCellVertices (e11AffineChartGlobalCell j) ∩
      globalRefinedCellVertices (e11AffineChartGlobalCell k)

/-- Intrinsic character semigroup of a triple chart intersection. -/
def e11AffineChartTripleOverlapDualSemigroup
    (i j k : E11AffineChartIndex) : AddSubmonoid (Fin 4 → ℤ) :=
  refinedFaceDualSemigroup (e11AffineChartTripleOverlapRays i j k)

/-- Cyclically permuting the three charts keeps the underlying global
character literally unchanged. -/
def e11AffineChartTripleOverlapDualSemigroupCyclicEquiv
    (i j k : E11AffineChartIndex) :
    e11AffineChartTripleOverlapDualSemigroup i j k ≃+
      e11AffineChartTripleOverlapDualSemigroup j k i where
  toFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    simpa [e11AffineChartTripleOverlapRays, and_assoc, and_left_comm,
      and_comm] using hr⟩
  invFun m := ⟨m.1, by
    intro r hr
    apply m.2 r
    simpa [e11AffineChartTripleOverlapRays, and_assoc, and_left_comm,
      and_comm] using hr⟩
  left_inv m := by rfl
  right_inv m := by rfl
  map_add' _ _ := by rfl

theorem e11AffineChartTripleOverlapDualSemigroupCyclicEquiv_cocycle
    (i j k : E11AffineChartIndex) :
    (e11AffineChartTripleOverlapDualSemigroupCyclicEquiv i j k).trans
        ((e11AffineChartTripleOverlapDualSemigroupCyclicEquiv j k i).trans
          (e11AffineChartTripleOverlapDualSemigroupCyclicEquiv k i j)) =
      AddEquiv.refl
        (e11AffineChartTripleOverlapDualSemigroup i j k) := by
  ext m
  rfl

end E11Paper1

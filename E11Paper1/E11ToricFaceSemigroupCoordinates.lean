module

public import E11Paper1.E11ToricOverlapSemigroup

@[expose] public section

namespace E11Paper1

noncomputable section

/-!
# Coordinate normal form of a toric face semigroup

For a unimodular chart, pairing with its four primitive rays is an integral
lattice equivalence.  Under this equivalence, the intrinsic dual semigroup of
a coordinate face becomes the partial orthant: coordinates on the face are
nonnegative and complementary coordinates are unrestricted integers.
-/

/-- The partial integral orthant determined by a coordinate face. -/
def faceIntegralOrthant (face : Finset (Fin 4)) :
    AddSubmonoid (Fin 4 → ℤ) where
  carrier := {z | ∀ k ∈ face, 0 ≤ z k}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k hk
    exact add_nonneg (hx k hk) (hy k hk)

/-- Pairing with the primitive rays of a chart, as an integral lattice
equivalence. -/
def e11AffineChartPairingEquiv (i : E11AffineChartIndex) :
    (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) :=
  unimodularLatticeAddEquiv (e11AffineChartMatrix i).transpose
    (Matrix.isUnit_det_transpose _ (e11AffineChartMatrix_det_isUnit i))

theorem e11AffineChartPairingEquiv_apply
    (i : E11AffineChartIndex) (m : Fin 4 → ℤ) :
    e11AffineChartPairingEquiv i m =
      Matrix.mulVec (e11AffineChartMatrix i).transpose m := by
  exact unimodularLatticeAddEquiv_apply _ _ _

/-- In chart coordinates, the intrinsic dual semigroup of a face is exactly
the corresponding partial orthant. -/
def e11AffineChartFaceDualSemigroupEquiv
    (i : E11AffineChartIndex) (face : Finset (Fin 4)) :
    e11AffineChartFaceDualSemigroup i face ≃+
      faceIntegralOrthant face where
  toFun m := ⟨e11AffineChartPairingEquiv i m.1, by
    rw [e11AffineChartPairingEquiv_apply]
    exact (mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix
      i face m.1).mp m.2⟩
  invFun z := ⟨(e11AffineChartPairingEquiv i).symm z.1, by
    rw [mem_e11AffineChartFaceDualSemigroup_iff_chartMatrix]
    intro k hk
    rw [← e11AffineChartPairingEquiv_apply]
    simpa using z.2 k hk⟩
  left_inv m := by
    apply Subtype.ext
    exact (e11AffineChartPairingEquiv i).symm_apply_apply m.1
  right_inv z := by
    apply Subtype.ext
    exact (e11AffineChartPairingEquiv i).apply_symm_apply z.1
  map_add' x y := by
    apply Subtype.ext
    exact map_add (e11AffineChartPairingEquiv i) x.1 y.1

end

end E11Paper1

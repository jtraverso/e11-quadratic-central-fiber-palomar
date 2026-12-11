module

public import E11Paper1.E11ToricFaceOpen

@[expose] public section

namespace E11Paper1

/-!
# Coordinate faces of all pairwise E11 chart intersections

The matrix and global-cell lists use the same occurrence order.  We can
therefore select, inside each four-ray chart, precisely those coordinate rays
which also occur in a second chart.  This file proves that the selected rays
are the set-theoretic intersection of the two certified global cells.  Thus
the two coordinate-face localizations used for an overlap have one common,
intrinsic ray set.
-/

/-- The coordinate positions in chart `i` whose global rays also occur in
chart `j`. -/
def e11AffineChartOverlapFace
    (i j : E11AffineChartIndex) : Finset (Fin 4) :=
  Finset.univ.filter fun k =>
    e11AffineChartGlobalCell i k ∈
      globalRefinedCellVertices (e11AffineChartGlobalCell j)

/-- The rays selected by the coordinate overlap face on the `i` side are
exactly the intersection of the two global maximal cells. -/
theorem e11AffineChartOverlapFace_image
    (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapFace i j).image
        (e11AffineChartGlobalCell i) =
      globalRefinedCellVertices (e11AffineChartGlobalCell i) ∩
        globalRefinedCellVertices (e11AffineChartGlobalCell j) := by
  ext r
  constructor
  · intro hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
      (Finset.mem_filter.mp hk).2⟩
  · intro hr
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hr
    rw [globalRefinedCellVertices, Finset.mem_image] at hi
    obtain ⟨k, _hk, rfl⟩ := hi
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

/-- Both coordinate descriptions of an overlap select the same intrinsic set
of global rays. -/
theorem e11AffineChartOverlapFace_images_agree
    (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapFace i j).image
        (e11AffineChartGlobalCell i) =
      (e11AffineChartOverlapFace j i).image
        (e11AffineChartGlobalCell j) := by
  rw [e11AffineChartOverlapFace_image, e11AffineChartOverlapFace_image,
    Finset.inter_comm]

/-- A chart intersects itself in its full coordinate face. -/
theorem e11AffineChartOverlapFace_self
    (i : E11AffineChartIndex) :
    e11AffineChartOverlapFace i i = Finset.univ := by
  ext k
  simp [e11AffineChartOverlapFace, globalRefinedCellVertices]

/-- Every selected overlap face is, tautologically, a face of the first
global maximal cell. -/
theorem e11AffineChartOverlapRays_subset_left
    (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapFace i j).image
        (e11AffineChartGlobalCell i) ⊆
      globalRefinedCellVertices (e11AffineChartGlobalCell i) := by
  rw [e11AffineChartOverlapFace_image]
  exact Finset.inter_subset_left

/-- The same selected overlap rays lie in the second global maximal cell. -/
theorem e11AffineChartOverlapRays_subset_right
    (i j : E11AffineChartIndex) :
    (e11AffineChartOverlapFace i j).image
        (e11AffineChartGlobalCell i) ⊆
      globalRefinedCellVertices (e11AffineChartGlobalCell j) := by
  rw [e11AffineChartOverlapFace_image]
  exact Finset.inter_subset_right

end E11Paper1

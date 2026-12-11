module

public import E11Paper1.UnimodularConeSemigroup
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

namespace E11Paper1

/-!
# The affine toric chart attached to a unimodular cone

This file upgrades the dual-semigroup algebra constructed in
`UnimodularConeSemigroup` to an affine scheme.  It proves that the resulting
`Spec` is an affine space in the coordinates supplied by the unimodular cell,
and that its structure morphism is smooth.

The definition is deliberately internal: identifying these affine schemes
with the geometric charts of the manuscript, and gluing them along the fan,
remain separate geometric steps.
-/

open CategoryTheory Opposite AlgebraicGeometry

universe u

noncomputable section

/-- Coordinate ring of the affine toric chart associated with a unimodular
ray matrix.  The semigroup is the integral dual-cone semigroup constructed
from the inverse-transpose matrix. -/
abbrev UnimodularAffineToricCoordinateRing
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :=
  AddMonoidAlgebra R (unimodularDualConeSemigroup A hA)

/-- The affine toric chart as the spectrum of its dual-cone semigroup
algebra. -/
abbrev UnimodularAffineToricChart
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) : Scheme :=
  Scheme.Spec.obj
    (op (CommRingCat.of (UnimodularAffineToricCoordinateRing R A hA)))

/-- Unimodular dual coordinates identify the toric coordinate ring with a
polynomial ring. -/
noncomputable def unimodularAffineToricCoordinateRingEquiv
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricCoordinateRing R A hA ≃ₐ[R]
      MvPolynomial (Fin n) R :=
  regularConeMonoidAlgebraEquiv R
    (unimodularHeightOneLocalModel (unimodularDualMatrix A)
      (unimodularDualMatrix_det_isUnit A hA)).toRegularConeSemigroupModel

/-- Scheme-level form of the unimodular chart theorem: the affine toric
chart is isomorphic to the spectrum of a polynomial ring. -/
noncomputable def unimodularAffineToricChartSpecIso
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricChart R A hA ≅
      Scheme.Spec.obj (op (CommRingCat.of (MvPolynomial (Fin n) R))) :=
  (Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (unimodularAffineToricCoordinateRingEquiv R A hA).toRingEquiv).op).symm

/-- Literal geometric form: the unimodular affine toric chart is affine
`n`-space over `Spec R`. -/
noncomputable def unimodularAffineToricChartIsoAffineSpace
    (R : Type u) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricChart R A hA ≅
      AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n))
        (AlgebraicGeometry.Spec (CommRingCat.of R)) :=
  let rename : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (ULift.{u} (Fin n)) R :=
    MvPolynomial.renameEquiv R Equiv.ulift.symm
  unimodularAffineToricChartSpecIso R A hA ≪≫
    (Scheme.Spec.mapIso rename.toRingEquiv.toCommRingCatIso.op).symm ≪≫
    (AlgebraicGeometry.AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of R)).symm

/-- The structure morphism of the affine toric chart to the spectrum of the
coefficient ring. -/
noncomputable def unimodularAffineToricChartStructureMap
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricChart R A hA ⟶
      Scheme.Spec.obj (op (CommRingCat.of R)) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom
    (algebraMap R (UnimodularAffineToricCoordinateRing R A hA)))

/-- The affine toric chart of a unimodular cone is smooth over the
coefficient ring.  This is a statement about morphisms of schemes, not only
about their coordinate rings. -/
theorem unimodularAffineToricChart_structureMap_smooth
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    AlgebraicGeometry.Smooth
      (unimodularAffineToricChartStructureMap R A hA) := by
  unfold unimodularAffineToricChartStructureMap
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)]
  exact RingHom.smooth_algebraMap.mpr
    (unimodularDualHeightOneCone_localGeometry R A hA).1

/-- The distinguished toric boundary parameter in the coordinate ring of
the dual affine chart. -/
noncomputable def unimodularAffineToricBoundaryElement
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricCoordinateRing R A hA :=
  regularHeightOneBoundaryElement R
    (unimodularHeightOneLocalModel (unimodularDualMatrix A)
      (unimodularDualMatrix_det_isUnit A hA))

/-- Principal ideal cutting out the distinguished toric boundary inside the
affine chart. -/
noncomputable def unimodularAffineToricBoundaryIdeal
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    Ideal (UnimodularAffineToricCoordinateRing R A hA) :=
  Ideal.span {unimodularAffineToricBoundaryElement R A hA}

/-- The distinguished boundary as an actual affine closed subscheme, not
only as an equation in the coordinate ring. -/
abbrev UnimodularAffineToricBoundaryScheme
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) : Scheme :=
  AlgebraicGeometry.Spec <| CommRingCat.of <|
    UnimodularAffineToricCoordinateRing R A hA ⧸
      unimodularAffineToricBoundaryIdeal R A hA

/-- Canonical inclusion of the principal boundary into its affine toric
chart. -/
noncomputable def unimodularAffineToricBoundaryι
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    UnimodularAffineToricBoundaryScheme R A hA ⟶
      UnimodularAffineToricChart R A hA :=
  AlgebraicGeometry.Spec.map <| CommRingCat.ofHom <|
    Ideal.Quotient.mk (unimodularAffineToricBoundaryIdeal R A hA)

/-- The distinguished boundary is a closed subscheme of the smooth affine
chart. -/
theorem unimodularAffineToricBoundary_isClosedImmersion
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    AlgebraicGeometry.IsClosedImmersion
      (unimodularAffineToricBoundaryι R A hA) := by
  unfold unimodularAffineToricBoundaryι
  exact AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _
    Ideal.Quotient.mk_surjective

/-- Combined scheme/algebra local model: the chart is smooth over the base,
and its distinguished boundary parameter is a squarefree product in the
same polynomial coordinates that identify the chart with affine space. -/
theorem unimodularAffineToricChart_localGeometry
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    AlgebraicGeometry.Smooth
        (unimodularAffineToricChartStructureMap R A hA) ∧
      CoordinateNormalCrossingsEquation R
        ((unimodularAffineToricCoordinateRingEquiv R A hA)
          (unimodularAffineToricBoundaryElement R A hA)) := by
  refine ⟨unimodularAffineToricChart_structureMap_smooth R A hA, ?_⟩
  exact (unimodularDualHeightOneCone_localGeometry R A hA).2

/-- A matrix-level package containing exactly the local scheme facts used by
the smooth/SNC atlas: affine-space coordinates, a smooth structure morphism,
and the squarefree coordinate equation for the boundary. -/
def HasSmoothCoordinateBoundaryAffineToricChart
    (R : Type u) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ hA : IsUnit A.det,
    Nonempty
      (UnimodularAffineToricChart R A hA ≅
        AlgebraicGeometry.AffineSpace (ULift.{u} (Fin n))
          (AlgebraicGeometry.Spec (CommRingCat.of R))) ∧
    AlgebraicGeometry.Smooth
      (unimodularAffineToricChartStructureMap R A hA) ∧
    AlgebraicGeometry.IsClosedImmersion
      (unimodularAffineToricBoundaryι R A hA) ∧
    CoordinateNormalCrossingsEquation R
      ((unimodularAffineToricCoordinateRingEquiv R A hA)
        (unimodularAffineToricBoundaryElement R A hA))

theorem unimodularMatrix_hasSmoothCoordinateBoundaryAffineToricChart
    (R : Type*) [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsUnit A.det) :
    HasSmoothCoordinateBoundaryAffineToricChart R A := by
  refine ⟨hA, ⟨unimodularAffineToricChartIsoAffineSpace R A hA⟩, ?_⟩
  exact ⟨unimodularAffineToricChart_structureMap_smooth R A hA,
    unimodularAffineToricBoundary_isClosedImmersion R A hA,
    (unimodularAffineToricChart_localGeometry R A hA).2⟩

/-- All sixteen exceptional E11 cells carry the complete local affine-chart
package. -/
theorem allE11Cells_haveSmoothCoordinateBoundaryAffineToricChart
    (R : Type*) [CommRing R] :
    ∀ c ∈ localCells,
      HasSmoothCoordinateBoundaryAffineToricChart R
        (e11RelativeCellMatrix c) := by
  intro c hc
  apply unimodularMatrix_hasSmoothCoordinateBoundaryAffineToricChart
  exact e11RelativeCellMatrix_det_isUnit
    (List.forall_iff_forall_mem.mp
      localCells_relative_unimodularity_certificate c hc)

/-- All 56 distinct cells in the smooth-chart patterns carry the same local
affine-chart package. -/
theorem allSmoothPatternCells_haveSmoothCoordinateBoundaryAffineToricChart
    (R : Type*) [CommRing R] :
    ∀ c ∈ smoothDistinctPatternCells,
      HasSmoothCoordinateBoundaryAffineToricChart R
        (smoothRelativeCellMatrix c) := by
  intro c hc
  apply unimodularMatrix_hasSmoothCoordinateBoundaryAffineToricChart
  exact smoothRelativeCellMatrix_det_isUnit
    (List.forall_iff_forall_mem.mp
      smoothDistinctPatternCells_relative_unimodularity_certificate c hc)

/-- Every certified E11 cell determines an affine chart isomorphic to
affine four-space and smooth over the coefficient ring. -/
theorem allE11Cells_haveSmoothAffineToricChart
    (R : Type*) [CommRing R] :
    ∀ c ∈ localCells, ∃ hA : IsUnit (e11RelativeCellMatrix c).det,
      Nonempty
        (UnimodularAffineToricChart R (e11RelativeCellMatrix c) hA ≅
          Scheme.Spec.obj
            (op (CommRingCat.of (MvPolynomial (Fin 4) R)))) ∧
      AlgebraicGeometry.Smooth
        (unimodularAffineToricChartStructureMap R
          (e11RelativeCellMatrix c) hA) := by
  intro c hc
  let hA := e11RelativeCellMatrix_det_isUnit
    (List.forall_iff_forall_mem.mp
      localCells_relative_unimodularity_certificate c hc)
  exact ⟨hA, ⟨unimodularAffineToricChartSpecIso R _ hA⟩,
    unimodularAffineToricChart_structureMap_smooth R _ hA⟩

/-- The same scheme-level conclusion for all 56 distinct smooth-pattern
cells. -/
theorem allSmoothPatternCells_haveSmoothAffineToricChart
    (R : Type*) [CommRing R] :
    ∀ c ∈ smoothDistinctPatternCells,
      ∃ hA : IsUnit (smoothRelativeCellMatrix c).det,
        Nonempty
          (UnimodularAffineToricChart R (smoothRelativeCellMatrix c) hA ≅
            Scheme.Spec.obj
              (op (CommRingCat.of (MvPolynomial (Fin 4) R)))) ∧
        AlgebraicGeometry.Smooth
          (unimodularAffineToricChartStructureMap R
            (smoothRelativeCellMatrix c) hA) := by
  intro c hc
  let hA := smoothRelativeCellMatrix_det_isUnit
    (List.forall_iff_forall_mem.mp
      smoothDistinctPatternCells_relative_unimodularity_certificate c hc)
  exact ⟨hA, ⟨unimodularAffineToricChartSpecIso R _ hA⟩,
    unimodularAffineToricChart_structureMap_smooth R _ hA⟩

end

end E11Paper1

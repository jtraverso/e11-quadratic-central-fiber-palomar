module

public import E11Paper1.E11CoveredCoordinateStratumSmoothness
public import E11Paper1.E11ToricBoundaryTransition

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K]

theorem e11AffineChartBoundaryElement_eq_coordinateProduct (i : E11AffineChartIndex) :
    unimodularAffineToricBoundaryElement K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) = ∏ k : Fin 4, e11AffineChartCoordinate K i k := by
  apply (unimodularAffineToricCoordinateRingEquiv K (e11AffineChartMatrix i)
    (e11AffineChartMatrix_det_isUnit i)).injective
  rw [e11AffineChartBoundaryElement_equiv, map_prod]
  simp [coordinateBoundaryEquation, e11AffineChartCoordinate]

theorem e11AffineChartCoordinateStratum_contains_boundary
    (i : E11AffineChartIndex) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    unimodularAffineToricBoundaryIdeal K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) ≤ e11AffineChartCoordinateStratumIdeal K i T := by
  obtain ⟨k, hk⟩ := hT
  apply Ideal.span_le.mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  rw [e11AffineChartBoundaryElement_eq_coordinateProduct]
  have hle : e11AffineChartCoordinateComponentIdeal K i k ≤
      e11AffineChartCoordinateStratumIdeal K i T :=
    le_iSup_of_le k (le_iSup_of_le hk le_rfl)
  exact Ideal.prod_mem _ (Finset.mem_univ k) (hle (Ideal.subset_span (by simp)))

/-- The nonempty coordinate intersection lies in the scheme-theoretic product
boundary. The empty intersection is deliberately excluded. -/
def e11AffineChartCoordinateStratumBoundaryMap
    (i : E11AffineChartIndex) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    Spec (CommRingCat.of (UnimodularAffineToricCoordinateRing K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i) ⧸ e11AffineChartCoordinateStratumIdeal K i T)) ⟶
        UnimodularAffineToricBoundaryScheme K (e11AffineChartMatrix i)
          (e11AffineChartMatrix_det_isUnit i) :=
  Spec.map (CommRingCat.ofHom (idealQuotientBaseChangeHom (RingHom.id _)
    (unimodularAffineToricBoundaryIdeal K (e11AffineChartMatrix i)
      (e11AffineChartMatrix_det_isUnit i)) (e11AffineChartCoordinateStratumIdeal K i T)
    (e11AffineChartCoordinateStratum_contains_boundary K i T hT)))

@[reassoc (attr := simp)]
theorem e11AffineChartCoordinateStratumBoundaryMap_inclusion
    (i : E11AffineChartIndex) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    e11AffineChartCoordinateStratumBoundaryMap K i T hT ≫ e11AffineChartBoundaryι K i =
      e11AffineChartCoordinateStratumι K i T := by
  unfold e11AffineChartCoordinateStratumBoundaryMap e11AffineChartBoundaryι
    unimodularAffineToricBoundaryι e11AffineChartCoordinateStratumι
  rw [← Spec.map_comp]
  congr 1

variable {B : Type} [CommRing B] (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

def e11UnitCoveredExceptionalCoordinateStratumBoundaryMap
    (i : Fin 16) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    Spec (CommRingCat.of (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
    pullback (e11UnitCoveredExceptionalChartToricMap K u φ i)
      (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i)) :=
  pullback.lift (e11UnitCoveredExceptionalCoordinateStratumι K u φ i T)
    (e11UnitCoveredExceptionalCoordinateStratumToricMap K u φ i T ≫
      e11AffineChartCoordinateStratumBoundaryMap K (e11ExceptionalChartIndex i) T hT)
    (by simpa using (e11UnitCoveredExceptionalCoordinateStratumToric_isPullback K u φ i T).w)

/-- Factorization into the actual global zero fibre of s, obtained using the
already verified unit-scaled comparison, not replacing s by sigma by fiat. -/
def e11UnitCoveredExceptionalCoordinateStratumCentralFiberMap
    (i : Fin 16) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    Spec (CommRingCat.of (Γ(e11UnitTwistedExceptionalChart u K φ i, ⊤) ⧸
      e11UnitCoveredExceptionalCoordinateStratumIdeal K u φ i T)) ⟶
        e11UnitCoveredExceptionalCentralFiber K u φ :=
  e11UnitCoveredExceptionalCoordinateStratumBoundaryMap K u φ i T hT ≫
    (e11UnitCoveredExceptionalCentralFiberChartBoundaryIso K u φ i).inv ≫
      pullback.snd (e11UnitTwistedExceptionalChartInclusion u K φ i)
        (e11UnitCoveredExceptionalCentralFiberι K u φ)

@[reassoc (attr := simp)]
theorem e11UnitCoveredExceptionalCoordinateStratumCentralFiberMap_inclusion
    (i : Fin 16) (T : Finset (Fin 4)) (hT : T.Nonempty) :
    e11UnitCoveredExceptionalCoordinateStratumCentralFiberMap K u φ i T hT ≫
      e11UnitCoveredExceptionalCentralFiberι K u φ =
    e11UnitCoveredExceptionalCoordinateStratumι K u φ i T ≫
      e11UnitTwistedExceptionalChartInclusion u K φ i := by
  have hi : (e11UnitCoveredExceptionalCentralFiberChartBoundaryIso K u φ i).inv ≫
      pullback.fst (e11UnitTwistedExceptionalChartInclusion u K φ i)
        (e11UnitCoveredExceptionalCentralFiberι K u φ) =
      pullback.fst (e11UnitCoveredExceptionalChartToricMap K u φ i)
        (e11AffineChartBoundaryι K (e11ExceptionalChartIndex i)) := by
    rw [Iso.inv_comp_eq]
    exact (e11UnitCoveredExceptionalCentralFiberChartBoundaryIso_hom_fst K u φ i).symm
  unfold e11UnitCoveredExceptionalCoordinateStratumCentralFiberMap
  rw [Category.assoc, Category.assoc, ← pullback.condition]
  simp only [reassoc_of% hi]
  simp [e11UnitCoveredExceptionalCoordinateStratumBoundaryMap]

end
end E11Paper1

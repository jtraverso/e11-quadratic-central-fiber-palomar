module

public import E11Paper1.E11DescendedGlobalRayComponentIdeals

@[expose] public section

namespace E11Paper1

open CategoryTheory AlgebraicGeometry

noncomputable section

theorem specIdealSheafOfIdeal_bot (A : Type) [CommRing A] :
    specIdealSheafOfIdeal (⊥ : Ideal A) = ⊥ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]

theorem specIdealSheafOfIdeal_sup {A : Type} [CommRing A] (I J : Ideal A) :
    specIdealSheafOfIdeal (I ⊔ J) = specIdealSheafOfIdeal I ⊔ specIdealSheafOfIdeal J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [specIdealSheafOfIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_sup]

theorem specIdealSheafOfIdeal_finset_sup {A α : Type} [CommRing A]
    (S : Finset α) (I : α → Ideal A) :
    specIdealSheafOfIdeal (S.sup I) = S.sup (fun r => specIdealSheafOfIdeal (I r)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [specIdealSheafOfIdeal_bot]
  | @insert r S hr ih => simp only [Finset.sup_insert, specIdealSheafOfIdeal_sup, ih]

theorem idealSheaf_comap_finset_sup {X Y : Scheme} {α : Type}
    (f : X ⟶ Y) (S : Finset α) (I : α → Y.IdealSheafData) :
    (S.sup I).comap f = S.sup (fun r => (I r).comap f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih => simp only [Finset.sup_insert, Scheme.IdealSheafData.comap_sup, ih]

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

/-- Sum of component ideals, hence a scheme-theoretic intersection of the
globally ray-labelled closed subschemes on the actual descended model. -/
def e11UnitDescendedGlobalRayStratumIdealSheaf [Invertible (2 : B)]
    (S : Finset RefinedRay) : (e11UnitDescendedExceptionalModel K u φ).IdealSheafData :=
  S.sup (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ)

def e11UnitCoveredGlobalRayStratumIdealSheaf (S : Finset RefinedRay) :
    (e11UnitTwistedExceptionalModel K φ u).IdealSheafData :=
  S.sup (e11UnitCoveredGlobalRayComponentIdealSheaf K u φ)

def e11UnitDescendedChartRayStratumIdeal (i : Fin 16) (S : Finset RefinedRay) :
    Ideal (quadraticFixedSubring
      (quadraticSchemeSectionAction (e11UnitTwistedExceptionalChartDeckIso u K φ i))) :=
  S.sup (e11UnitDescendedChartRayComponentIdeal K u φ i)

variable [Invertible (2 : B)]

theorem e11UnitDescendedGlobalRayStratumIdealSheaf_chart (S : Finset RefinedRay) (i : Fin 16) :
    (e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).comap
      ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) =
    specIdealSheafOfIdeal (e11UnitDescendedChartRayStratumIdeal K u φ i S) := by
  simp only [e11UnitDescendedGlobalRayStratumIdealSheaf,
    e11UnitDescendedChartRayStratumIdeal, specIdealSheafOfIdeal_finset_sup]
  exact (idealSheaf_comap_finset_sup ((e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i)
    S (e11UnitDescendedGlobalRayComponentIdealSheaf K u φ)).trans
    (congrArg (fun I => S.sup I)
      (funext (fun r => e11UnitDescendedGlobalRayComponentIdealSheaf_chart K u φ r i)))

theorem e11UnitDescendedGlobalRayStratumIdealSheaf_cover (S : Finset RefinedRay) :
    (e11UnitDescendedGlobalRayStratumIdealSheaf K u φ S).comap
      (e11UnitExceptionalGlobalDescentMap K u φ) =
    e11UnitCoveredGlobalRayStratumIdealSheaf K u φ S := by
  simp only [e11UnitDescendedGlobalRayStratumIdealSheaf, idealSheaf_comap_finset_sup,
    e11UnitDescendedGlobalRayComponentIdealSheaf_cover,
    e11UnitCoveredGlobalRayStratumIdealSheaf]

omit [Invertible (2 : B)] in
theorem e11UnitDescendedChartRayStratumIdeal_absent (i : Fin 16)
    (S : Finset RefinedRay) (r : RefinedRay) (hrS : r ∈ S)
    (hr : r ∉ globalRefinedCellVertices (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    e11UnitDescendedChartRayStratumIdeal K u φ i S = ⊤ := by
  apply top_le_iff.mp
  calc
    ⊤ = e11UnitDescendedChartRayComponentIdeal K u φ i r :=
      (e11UnitDescendedChartRayComponentIdeal_absent K u φ i r hr).symm
    _ ≤ S.sup (e11UnitDescendedChartRayComponentIdeal K u φ i) := Finset.le_sup hrS

theorem e11UnitDescendedChartRayStratumIdeal_image (i : Fin 16) (T : Finset (Fin 4)) :
    e11UnitDescendedChartRayStratumIdeal K u φ i
      (T.image (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) =
    e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i T := by
  unfold e11UnitDescendedChartRayStratumIdeal
  rw [Finset.sup_image, e11UnitDescendedExceptionalCoordinateStratumIdeal_eq_sum,
    Finset.sup_eq_iSup]
  simp only [Function.comp_def, e11UnitDescendedChartRayComponentIdeal_present]

def e11ChartRayStratumCoordinateLabels (i : Fin 16) (S : Finset RefinedRay) : Finset (Fin 4) :=
  Finset.univ.filter (fun k => e11AffineChartGlobalCell (e11ExceptionalChartIndex i) k ∈ S)

theorem e11ChartRayStratumCoordinateLabels_image (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    (e11ChartRayStratumCoordinateLabels i S).image
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i)) = S := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hk).2
  · intro hr
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hS r hr)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [hk] using hr⟩, hk⟩

theorem e11UnitDescendedChartRayStratumIdeal_present (i : Fin 16) (S : Finset RefinedRay)
    (hS : ∀ r ∈ S, r ∈ globalRefinedCellVertices
      (e11AffineChartGlobalCell (e11ExceptionalChartIndex i))) :
    e11UnitDescendedChartRayStratumIdeal K u φ i S =
    e11UnitDescendedExceptionalCoordinateStratumIdeal K u φ i
      (e11ChartRayStratumCoordinateLabels i S) := by
  have h := e11UnitDescendedChartRayStratumIdeal_image K u φ i
    (e11ChartRayStratumCoordinateLabels i S)
  rw [e11ChartRayStratumCoordinateLabels_image i S hS] at h
  exact h

end
end E11Paper1

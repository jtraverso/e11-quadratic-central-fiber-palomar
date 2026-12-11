module

public import E11Paper1.E11SpecializedOverlapIntersections
public import E11Paper1.QuadraticDescentPullbackComparison

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) (i j k : Fin 16)

def e11UnitTwistedExceptionalTriple : Scheme :=
  pullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
    (e11UnitTwistedExceptionalOverlapInclusion K u φ i k)

instance e11UnitTwistedExceptionalTriple_isAffine :
    IsAffine (e11UnitTwistedExceptionalTriple K u φ i j k) := by
  unfold e11UnitTwistedExceptionalTriple
  infer_instance

def e11UnitTwistedExceptionalTripleDeck :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ e11UnitTwistedExceptionalTriple K u φ i j k :=
  pullback.map _ _ _ _ (e11UnitTwistedExceptionalOverlapDeck K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck K u φ i k) (e11UnitTwistedExceptionalChartDeck u K φ i)
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i j).symm
    (e11UnitTwistedExceptionalOverlapDeck_inclusion K u φ i k).symm

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleDeck_fst :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapDeck K u φ i j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleDeck_snd :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ e11UnitTwistedExceptionalOverlapDeck K u φ i k :=
  pullback.lift_snd _ _ _

theorem e11UnitTwistedExceptionalTripleDeck_sq :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫
      e11UnitTwistedExceptionalTripleDeck K u φ i j k = 𝟙 _ := by
  apply pullback.hom_ext
  · erw [Category.assoc, e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k,
      ← Category.assoc, e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k, Category.assoc,
      e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j, Category.comp_id]
  · erw [Category.assoc, e11UnitTwistedExceptionalTripleDeck_snd K u φ i j k,
      ← Category.assoc, e11UnitTwistedExceptionalTripleDeck_snd K u φ i j k, Category.assoc,
      e11UnitTwistedExceptionalOverlapDeck_sq K u φ i k, Category.comp_id]

def e11UnitTwistedExceptionalTripleDeckIso :
    e11UnitTwistedExceptionalTriple K u φ i j k ≅ e11UnitTwistedExceptionalTriple K u φ i j k where
  hom := e11UnitTwistedExceptionalTripleDeck K u φ i j k
  inv := e11UnitTwistedExceptionalTripleDeck K u φ i j k
  hom_inv_id := e11UnitTwistedExceptionalTripleDeck_sq K u φ i j k
  inv_hom_id := e11UnitTwistedExceptionalTripleDeck_sq K u φ i j k

def e11UnitTwistedExceptionalTripleCoverProjection :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ Spec (CommRingCat.of (QuadraticUnitCover u)) :=
  pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j

theorem e11UnitTwistedExceptionalTripleDeck_over_cover :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫
        e11UnitTwistedExceptionalTripleCoverProjection K u φ i j k =
      e11UnitTwistedExceptionalTripleCoverProjection K u φ i j k ≫ (quadraticUnitDeckIso u).hom := by
  unfold e11UnitTwistedExceptionalTripleCoverProjection
  erw [← Category.assoc, e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k, Category.assoc,
    e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j, Category.assoc]
  exact (Category.assoc
    (pullback.fst (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapInclusion K u φ i k))
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (quadraticUnitDeckIso u).hom).symm

def e11UnitDescendedExceptionalTriple : Scheme :=
  Spec (CommRingCat.of (quadraticFixedSubring
    (quadraticSchemeSectionAction (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k))))

def e11UnitExceptionalTripleDescentMap :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ e11UnitDescendedExceptionalTriple K u φ i j k :=
  quadraticAffineSchemeDescentMap (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)

instance e11UnitExceptionalTripleDescentMap_epi [Invertible (2 : B)] :
    Epi (e11UnitExceptionalTripleDescentMap K u φ i j k) :=
  quadraticAffineSchemeDescentMap_epi u (e11UnitTwistedExceptionalTripleCoverProjection K u φ i j k)
    (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalTripleDeck_sq K u φ i j k)
    (e11UnitTwistedExceptionalTripleDeck_over_cover K u φ i j k)

def e11UnitDescendedExceptionalTripleFirst :
    e11UnitDescendedExceptionalTriple K u φ i j k ⟶ e11UnitDescendedExceptionalOverlap K u φ i j :=
  quadraticEquivariantSchemeDescendedMap (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j) (pullback.fst _ _)
    (e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k)

def e11UnitDescendedExceptionalTripleSecond :
    e11UnitDescendedExceptionalTriple K u φ i j k ⟶ e11UnitDescendedExceptionalOverlap K u φ i k :=
  quadraticEquivariantSchemeDescendedMap (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i k) (pullback.snd _ _)
    (e11UnitTwistedExceptionalTripleDeck_snd K u φ i j k)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleFirst_factor :
    e11UnitExceptionalTripleDescentMap K u φ i j k ≫ e11UnitDescendedExceptionalTripleFirst K u φ i j k =
      pullback.fst _ _ ≫ e11UnitExceptionalOverlapDescentMap K u φ i j :=
  quadraticEquivariantSchemeDescendedMap_factor (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j) (pullback.fst _ _)
    (e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleSecond_factor :
    e11UnitExceptionalTripleDescentMap K u φ i j k ≫ e11UnitDescendedExceptionalTripleSecond K u φ i j k =
      pullback.snd _ _ ≫ e11UnitExceptionalOverlapDescentMap K u φ i k :=
  quadraticEquivariantSchemeDescendedMap_factor (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i k) (pullback.snd _ _)
    (e11UnitTwistedExceptionalTripleDeck_snd K u φ i j k)

theorem e11UnitDescendedExceptionalTriple_condition [Invertible (2 : B)] :
    e11UnitDescendedExceptionalTripleFirst K u φ i j k ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ i j =
      e11UnitDescendedExceptionalTripleSecond K u φ i j k ≫
        e11UnitDescendedExceptionalOverlapInclusion K u φ i k := by
  apply (cancel_epi (e11UnitExceptionalTripleDescentMap K u φ i j k)).mp
  simp only [e11UnitDescendedExceptionalTripleFirst_factor_assoc,
    e11UnitDescendedExceptionalTripleSecond_factor_assoc,
    e11UnitDescendedExceptionalOverlapInclusion_factor]
  erw [Category.assoc, e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i j,
    Category.assoc (pullback.snd (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (e11UnitTwistedExceptionalOverlapInclusion K u φ i k)),
    e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i k]
  simpa only [Category.assoc] using! congrArg
    (fun f => f ≫ e11UnitExceptionalChartDescentMap u K φ i)
    (pullback.condition (f := e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
      (g := e11UnitTwistedExceptionalOverlapInclusion K u φ i k))

def e11UnitDescendedExceptionalTripleComparison [Invertible (2 : B)] :
    e11UnitDescendedExceptionalTriple K u φ i j k ⟶
      pullback (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
        (e11UnitDescendedExceptionalOverlapInclusion K u φ i k) :=
  pullback.lift (e11UnitDescendedExceptionalTripleFirst K u φ i j k)
    (e11UnitDescendedExceptionalTripleSecond K u φ i j k)
    (e11UnitDescendedExceptionalTriple_condition K u φ i j k)

def e11UnitCoveredExceptionalTripleComparison :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶
      pullback (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
        (e11UnitDescendedExceptionalOverlapInclusion K u φ i k) :=
  pullback.map _ _ _ _ (e11UnitExceptionalOverlapDescentMap K u φ i j)
    (e11UnitExceptionalOverlapDescentMap K u φ i k) (e11UnitExceptionalChartDescentMap u K φ i)
    (e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i j).symm
    (e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i k).symm

theorem e11UnitCoveredExceptionalTripleComparison_isPullback [Invertible (2 : B)] :
    IsPullback (e11UnitCoveredExceptionalTripleComparison K u φ i j k)
      (pullback.fst _ _) (pullback.fst _ _) (e11UnitExceptionalOverlapDescentMap K u φ i j) :=
  pullbackMap_isPullback_fst _ _ _ _ _ _ _
    (e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i j).symm
    (e11UnitDescendedExceptionalOverlapInclusion_factor K u φ i k).symm
    (e11UnitDescendedExceptionalOverlapInclusion_isPullback K u φ i k)

theorem e11UnitDescendedExceptionalTripleComparison_factor [Invertible (2 : B)] :
    e11UnitExceptionalTripleDescentMap K u φ i j k ≫
        e11UnitDescendedExceptionalTripleComparison K u φ i j k =
      e11UnitCoveredExceptionalTripleComparison K u φ i j k := by
  apply pullback.hom_ext <;>
    simp [e11UnitDescendedExceptionalTripleComparison,
      e11UnitCoveredExceptionalTripleComparison, pullback.map]
  · exact (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _).symm

instance e11UnitDescendedExceptionalTripleComparison_isIso [Invertible (2 : B)] :
    IsIso (e11UnitDescendedExceptionalTripleComparison K u φ i j k) := by
  have firstPB := quadraticEquivariantSchemeDescendedMap_isPullback u
    (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j) (pullback.fst _ _)
    (e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k)
    (e11UnitTwistedExceptionalTripleCoverProjection K u φ i j k)
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j) rfl
    (e11UnitTwistedExceptionalTripleDeck_over_cover K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
    (e11UnitTwistedExceptionalTripleDeck_sq K u φ i j k)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
  have hq := quadraticAffineSchemeDescentMap_fpqc u
    (e11UnitTwistedExceptionalOverlapCoverProjection K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeckIso K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_sq K u φ i j)
    (e11UnitTwistedExceptionalOverlapDeck_over_cover K u φ i j)
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (e11UnitCoveredExceptionalTripleComparison K u φ i j k) := by
    have h := (e11UnitCoveredExceptionalTripleComparison_isPullback K u φ i j k).flip
    exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hq.1.1,
      MorphismProperty.of_isPullback (P := @Flat) h hq.1.2⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) h hq.2⟩
  exact isIso_of_fpqc_cartesian_comparison _ _ _ _ _ _ _
    (pullback.lift_fst _ _ _)
    (e11UnitDescendedExceptionalTripleComparison_factor K u φ i j k) firstPB
    (e11UnitCoveredExceptionalTripleComparison_isPullback K u φ i j k).flip hp

/-- The fixed-section model of a triple is the actual intersection of the
two descended overlaps, including its literal projection maps. -/
theorem e11UnitDescendedExceptionalTriple_isPullback [Invertible (2 : B)] :
    IsPullback (e11UnitDescendedExceptionalTripleFirst K u φ i j k)
      (e11UnitDescendedExceptionalTripleSecond K u φ i j k)
      (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
      (e11UnitDescendedExceptionalOverlapInclusion K u φ i k) := by
  apply (IsPullback.of_hasPullback
    (e11UnitDescendedExceptionalOverlapInclusion K u φ i j)
    (e11UnitDescendedExceptionalOverlapInclusion K u φ i k)).of_iso'
    (asIso (e11UnitDescendedExceptionalTripleComparison K u φ i j k))
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [e11UnitDescendedExceptionalTripleComparison]
  · simp [e11UnitDescendedExceptionalTripleComparison]
  · simp
  · simp

end
end E11Paper1

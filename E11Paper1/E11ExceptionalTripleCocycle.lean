module

public import E11Paper1.E11DescendedTripleIntersections

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B)

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalOverlapOtherChart_global (i j : Fin 16) :
    e11UnitTwistedExceptionalOverlapOtherChart K u φ i j ≫
        e11UnitTwistedExceptionalChartInclusion u K φ j =
      e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j := by
  simpa only [e11UnitTwistedExceptionalOverlapGlobalInclusion, Category.assoc,
    e11UnitTwistedExceptionalOverlapSwap_inclusion_assoc] using
      e11UnitTwistedExceptionalOverlapSwap_global K u φ i j

def e11UnitTwistedExceptionalTripleGlobalInclusion (i j k : Fin 16) :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ e11UnitTwistedExceptionalModel K φ u :=
  pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapGlobalInclusion K u φ i j

instance e11UnitTwistedExceptionalTripleGlobalInclusion_isOpenImmersion (i j k : Fin 16) :
    IsOpenImmersion (e11UnitTwistedExceptionalTripleGlobalInclusion K u φ i j k) := by
  exact MorphismProperty.comp_mem (@IsOpenImmersion) _ _
    (MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback (e11UnitTwistedExceptionalOverlapInclusion K u φ i j)
        (e11UnitTwistedExceptionalOverlapInclusion K u φ i k)).flip
      (e11UnitTwistedExceptionalOverlapInclusion_isOpenImmersion K u φ i k))
    (e11UnitTwistedExceptionalOverlapGlobalInclusion_isOpenImmersion K u φ i j)

def e11UnitTwistedExceptionalTripleOtherPair (i j k : Fin 16) :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ e11UnitTwistedExceptionalOverlap K u φ j k :=
  (e11UnitTwistedExceptionalOverlap_isPullback K u φ j k).lift
    (pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapOtherChart K u φ i j)
    (pullback.snd _ _ ≫ e11UnitTwistedExceptionalOverlapOtherChart K u φ i k) (by
      erw [Category.assoc, Category.assoc,
        e11UnitTwistedExceptionalOverlapOtherChart_global K u φ i j,
        e11UnitTwistedExceptionalOverlapOtherChart_global K u φ i k]
      unfold e11UnitTwistedExceptionalOverlapGlobalInclusion
      erw [← Category.assoc, ← Category.assoc, pullback.condition]
      rfl)

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleOtherPair_first (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleOtherPair K u φ i j k ≫
        e11UnitTwistedExceptionalOverlapInclusion K u φ j k =
      pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapOtherChart K u φ i j :=
  (e11UnitTwistedExceptionalOverlap_isPullback K u φ j k).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleOtherPair_second (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleOtherPair K u φ i j k ≫
        e11UnitTwistedExceptionalOverlapOtherChart K u φ j k =
      pullback.snd _ _ ≫ e11UnitTwistedExceptionalOverlapOtherChart K u φ i k :=
  (e11UnitTwistedExceptionalOverlap_isPullback K u φ j k).lift_snd _ _ _

def e11UnitTwistedExceptionalTripleRotation (i j k : Fin 16) :
    e11UnitTwistedExceptionalTriple K u φ i j k ⟶ e11UnitTwistedExceptionalTriple K u φ j k i :=
  pullback.lift (e11UnitTwistedExceptionalTripleOtherPair K u φ i j k)
    (pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapSwap K u φ i j) (by
      erw [e11UnitTwistedExceptionalTripleOtherPair_first K u φ i j k, Category.assoc,
        e11UnitTwistedExceptionalOverlapSwap_inclusion K u φ i j]
      rfl)

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleRotation_fst (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫ pullback.fst _ _ =
      e11UnitTwistedExceptionalTripleOtherPair K u φ i j k :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleRotation_snd (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ e11UnitTwistedExceptionalOverlapSwap K u φ i j :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleRotation_global (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫
        e11UnitTwistedExceptionalTripleGlobalInclusion K u φ j k i =
      e11UnitTwistedExceptionalTripleGlobalInclusion K u φ i j k := by
  unfold e11UnitTwistedExceptionalTripleGlobalInclusion
  erw [← Category.assoc, e11UnitTwistedExceptionalTripleRotation_fst K u φ i j k]
  unfold e11UnitTwistedExceptionalOverlapGlobalInclusion
  erw [← Category.assoc, e11UnitTwistedExceptionalTripleOtherPair_first K u φ i j k,
    Category.assoc, e11UnitTwistedExceptionalOverlapOtherChart_global K u φ i j]
  rfl

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleRotation_cocycle (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫
      e11UnitTwistedExceptionalTripleRotation K u φ j k i ≫
        e11UnitTwistedExceptionalTripleRotation K u φ k i j = 𝟙 _ := by
  apply (cancel_mono (e11UnitTwistedExceptionalTripleGlobalInclusion K u φ i j k)).mp
  simp only [Category.assoc, e11UnitTwistedExceptionalTripleRotation_global, Category.id_comp]

@[reassoc (attr := simp)]
theorem e11UnitTwistedExceptionalTripleDeck_global (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫
        e11UnitTwistedExceptionalTripleGlobalInclusion K u φ i j k =
      e11UnitTwistedExceptionalTripleGlobalInclusion K u φ i j k ≫
        e11UnitTwistedExceptionalDeck u K φ := by
  unfold e11UnitTwistedExceptionalTripleGlobalInclusion
  erw [← Category.assoc, e11UnitTwistedExceptionalTripleDeck_fst K u φ i j k, Category.assoc,
    e11UnitTwistedExceptionalOverlapDeck_global K u φ i j]
  exact (Category.assoc _ _ _).symm

theorem e11UnitTwistedExceptionalTripleRotation_deck (i j k : Fin 16) :
    e11UnitTwistedExceptionalTripleDeck K u φ i j k ≫
        e11UnitTwistedExceptionalTripleRotation K u φ i j k =
      e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫
        e11UnitTwistedExceptionalTripleDeck K u φ j k i := by
  apply (cancel_mono (e11UnitTwistedExceptionalTripleGlobalInclusion K u φ j k i)).mp
  simp only [Category.assoc, e11UnitTwistedExceptionalTripleRotation_global,
    e11UnitTwistedExceptionalTripleDeck_global,
    e11UnitTwistedExceptionalTripleRotation_global_assoc]

def e11UnitTwistedExceptionalTripleRotationIso (i j k : Fin 16) :
    e11UnitTwistedExceptionalTriple K u φ i j k ≅ e11UnitTwistedExceptionalTriple K u φ j k i where
  hom := e11UnitTwistedExceptionalTripleRotation K u φ i j k
  inv := e11UnitTwistedExceptionalTripleRotation K u φ j k i ≫
    e11UnitTwistedExceptionalTripleRotation K u φ k i j
  hom_inv_id := e11UnitTwistedExceptionalTripleRotation_cocycle K u φ i j k
  inv_hom_id := by simpa only [Category.assoc] using
    e11UnitTwistedExceptionalTripleRotation_cocycle K u φ j k i

def e11UnitDescendedExceptionalTripleRotationIso (i j k : Fin 16) :
    e11UnitDescendedExceptionalTriple K u φ i j k ≅ e11UnitDescendedExceptionalTriple K u φ j k i :=
  quadraticEquivariantSchemeDescendedIso (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalTripleDeckIso K u φ j k i)
    (e11UnitTwistedExceptionalTripleRotationIso K u φ i j k)
    (e11UnitTwistedExceptionalTripleRotation_deck K u φ i j k)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleRotation_factor (i j k : Fin 16) :
    e11UnitExceptionalTripleDescentMap K u φ i j k ≫
        (e11UnitDescendedExceptionalTripleRotationIso K u φ i j k).hom =
      e11UnitTwistedExceptionalTripleRotation K u φ i j k ≫
        e11UnitExceptionalTripleDescentMap K u φ j k i :=
  quadraticEquivariantSchemeDescendedMap_factor
    (e11UnitTwistedExceptionalTripleDeckIso K u φ i j k)
    (e11UnitTwistedExceptionalTripleDeckIso K u φ j k i)
    (e11UnitTwistedExceptionalTripleRotation K u φ i j k)
    (e11UnitTwistedExceptionalTripleRotation_deck K u φ i j k)

@[reassoc (attr := simp)]
theorem e11UnitDescendedExceptionalTripleRotation_cocycle
    (i j k : Fin 16) [Invertible (2 : B)] :
    (e11UnitDescendedExceptionalTripleRotationIso K u φ i j k).hom ≫
      (e11UnitDescendedExceptionalTripleRotationIso K u φ j k i).hom ≫
        (e11UnitDescendedExceptionalTripleRotationIso K u φ k i j).hom = 𝟙 _ := by
  apply (cancel_epi (e11UnitExceptionalTripleDescentMap K u φ i j k)).mp
  simp only [e11UnitDescendedExceptionalTripleRotation_factor_assoc,
    e11UnitDescendedExceptionalTripleRotation_factor]
  simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
    congrArg (fun f => f ≫ e11UnitExceptionalTripleDescentMap K u φ i j k)
      (e11UnitTwistedExceptionalTripleRotation_cocycle K u φ i j k)

end
end E11Paper1

module

public import E11Paper1.E11ExceptionalGlobalEffectiveDescent
public import E11Paper1.E11CechDescent

@[expose] public section

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

/-- The fixed-section quotient is invariant under the actual scheme action. -/
@[reassoc (attr := simp)]
theorem quadraticAffineSchemeDescentMap_invariant {X : Scheme} [IsAffine X] (e : X ≅ X) :
    e.hom ≫ quadraticAffineSchemeDescentMap e = quadraticAffineSchemeDescentMap e := by
  unfold quadraticAffineSchemeDescentMap
  rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality, Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact a.property

variable (K : Type) [CommRing K] {B : Type} [CommRing B]
  (u : Bˣ) (φ : E11EvenBaseAlgebra K →+* B) [Invertible (2 : B)]

theorem e11UnitExceptionalGlobalDescentMap_fpqc :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)
      (e11UnitExceptionalGlobalDescentMap K u φ) := by
  have h := (e11UnitExceptionalGlobalDescent_isPullback K u φ).flip
  have hu := quadraticUnitCoverMap_fpqc u
  exact ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) h hu.1.1,
    MorphismProperty.of_isPullback (P := @Flat) h hu.1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) h hu.2⟩

instance e11UnitExceptionalGlobalDescentMap_epi :
    Epi (e11UnitExceptionalGlobalDescentMap K u φ) := by
  have h := e11UnitExceptionalGlobalDescentMap_fpqc K u φ
  letI : Surjective (e11UnitExceptionalGlobalDescentMap K u φ) := h.1.1
  letI : Flat (e11UnitExceptionalGlobalDescentMap K u φ) := h.1.2
  exact Flat.epi_of_flat_of_surjective _

@[reassoc (attr := simp)]
theorem e11UnitExceptionalGlobalDescentMap_invariant :
    e11UnitTwistedExceptionalDeck u K φ ≫ e11UnitExceptionalGlobalDescentMap K u φ =
      e11UnitExceptionalGlobalDescentMap K u φ := by
  apply (e11UnitTwistedExceptionalOpenCover K u φ).hom_ext
  intro i
  change Fin 16 at i
  change e11UnitTwistedExceptionalChartInclusion u K φ i ≫
    (e11UnitTwistedExceptionalDeck u K φ ≫ e11UnitExceptionalGlobalDescentMap K u φ) =
    e11UnitTwistedExceptionalChartInclusion u K φ i ≫ e11UnitExceptionalGlobalDescentMap K u φ
  erw [← Category.assoc, ← e11UnitTwistedExceptionalChartDeck_inclusion u K φ i,
    Category.assoc, e11UnitExceptionalGlobalDescentMap_chart K u φ i]
  change e11UnitTwistedExceptionalChartDeck u K φ i ≫
    (quadraticAffineSchemeDescentMap (e11UnitTwistedExceptionalChartDeckIso u K φ i) ≫
      (e11UnitDescendedExceptionalSchemeGlueData K u φ).ι i) = _
  exact quadraticAffineSchemeDescentMap_invariant_assoc _ _

@[reassoc (attr := simp)]
theorem e11UnitSheetIso_over_descended (b : Bool) :
    (e11UnitSheetIso u K φ b).hom ≫ e11UnitExceptionalGlobalDescentMap K u φ =
      e11UnitExceptionalGlobalDescentMap K u φ := by
  cases b <;> simp [e11UnitSheetIso, e11UnitTwistedExceptionalDeckIso]

@[reassoc (attr := simp)]
theorem e11CechAction_over_descended :
    e11CechAction u K φ ≫ e11UnitExceptionalGlobalDescentMap K u φ =
      pullback.fst _ _ ≫ e11UnitExceptionalGlobalDescentMap K u φ := by
  apply e11CechSource_hom_ext u K φ
  intro b
  simp

/-- Canonical transport defined solely by the proved global cartesian square. -/
def e11UnitExceptionalCanonicalCechAction :
    E11CechSource u K φ ⟶ e11UnitTwistedExceptionalModel K φ u :=
  (e11UnitExceptionalGlobalDescent_isPullback K u φ).lift
    (pullback.fst _ _ ≫ e11UnitExceptionalGlobalDescentMap K u φ)
    (pullback.snd _ _ ≫ pullback.snd (quadraticUnitCoverMap u) (quadraticUnitCoverMap u))
    (by
      rw [Category.assoc, (e11UnitExceptionalGlobalDescent_isPullback K u φ).w,
        ← Category.assoc, pullback.condition, Category.assoc, pullback.condition]
      simp only [Category.assoc])

@[reassoc (attr := simp)]
theorem e11UnitExceptionalCanonicalCechAction_over_descended :
    e11UnitExceptionalCanonicalCechAction K u φ ≫ e11UnitExceptionalGlobalDescentMap K u φ =
      pullback.fst _ _ ≫ e11UnitExceptionalGlobalDescentMap K u φ :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem e11UnitExceptionalCanonicalCechAction_over_cover :
    e11UnitExceptionalCanonicalCechAction K u φ ≫ e11UnitTwistedExceptionalCoverProjection u K φ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
  IsPullback.lift_snd _ _ _ _

/-- The earlier explicit deck-sheet transport is the canonical descended transport. -/
theorem e11UnitExceptionalCanonicalCechAction_eq :
    e11UnitExceptionalCanonicalCechAction K u φ = e11CechAction u K φ := by
  apply (e11UnitExceptionalGlobalDescent_isPullback K u φ).hom_ext
  · simp only [e11UnitExceptionalCanonicalCechAction_over_descended, e11CechAction_over_descended]
  · simp only [e11UnitExceptionalCanonicalCechAction_over_cover, e11CechAction_over_cover]

def e11UnitExceptionalCanonicalCechTransport : E11CechSource u K φ ⟶ E11CechTarget u K φ :=
  pullback.lift (e11UnitExceptionalCanonicalCechAction K u φ) (pullback.snd _ _)
    (e11UnitExceptionalCanonicalCechAction_over_cover K u φ)

theorem e11UnitExceptionalCanonicalCechTransport_eq :
    e11UnitExceptionalCanonicalCechTransport K u φ = (e11CechDescentIso u K φ).hom := by
  apply pullback.hom_ext
  · simp only [e11UnitExceptionalCanonicalCechTransport, pullback.lift_fst,
      e11CechDescentIso_fst, e11UnitExceptionalCanonicalCechAction_eq]
  · simp only [e11UnitExceptionalCanonicalCechTransport, pullback.lift_snd, e11CechDescentIso_snd]

instance e11UnitExceptionalCanonicalCechTransport_isIso :
    IsIso (e11UnitExceptionalCanonicalCechTransport K u φ) := by
  rw [e11UnitExceptionalCanonicalCechTransport_eq]
  infer_instance

def e11UnitExceptionalCanonicalCechIso : E11CechSource u K φ ≅ E11CechTarget u K φ :=
  asIso (e11UnitExceptionalCanonicalCechTransport K u φ)

theorem e11UnitExceptionalCanonicalCechIso_eq :
    e11UnitExceptionalCanonicalCechIso K u φ = e11CechDescentIso u K φ := by
  apply Iso.ext
  exact e11UnitExceptionalCanonicalCechTransport_eq K u φ

end
end E11Paper1
